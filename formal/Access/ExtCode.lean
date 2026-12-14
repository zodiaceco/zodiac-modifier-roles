import MultiSend.Bytes

/-!
# `ExtCode`: condition buffers stored as contract code

Transcription of `ExtCode.write` (`contracts/core/ExtCode.sol`) and of the
reader `Evaluator._extcodecopy` (`contracts/evaluator-next/Evaluator.sol`),
`contracts-v3-next` at `cad7518b`.

`write(buffer)` deploys, through the ERC-2470 singleton factory with salt 0,
a contract whose creation code returns `0x00 ++ buffer` as runtime code, and
returns its address (or the address alone, when code is already there). The
evaluator copies the runtime code from offset 1.

What is modelled, and how:
- **The creation code is run**, not assumed: `run` is an interpreter for the
  six opcodes the creation code and the runtime code use (`STOP`, `PUSH1`,
  `PUSH4`, `DUP1`, `CODECOPY`, `RETURN`), with the Yellow Paper's stack,
  memory and zero-padding rules; any other opcode is outside the model
  (`none`). `runInit_initCode`: it returns exactly `0x00 ++ buffer`.
- **CREATE2**: the address is `keccak256(0xff ++ deployer ++ salt ++
  keccak256(initcode))[12:]` (EIP-1014), with keccak256 a parameter `K`;
  the factory (`deploy(initCode, salt)` is `create2(0, initCode, salt)`,
  returning `address(0)` on failure) installs the returned code at an empty
  address, and fails above the EIP-170 limit (24,576 bytes).
- **Code is never changed once there.** An EVM fact: after creation, code
  changes only through `SELFDESTRUCT` run by the account itself, and since
  EIP-6780 (Cancun) not even then, unless in the creating transaction.
  `pointer_inert` adds that pointer code halts on its first byte (`STOP`),
  whatever calls it, so it never runs anything. In the state machine
  (`Access.State`) no step changes non-empty code (`Access.code_stable`).
- `PtrInv`: code at a pointer address is the runtime code of a buffer with
  that pointer address.
-/

namespace Access
open MultiSend

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]
theorem ite_f {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

/-! ## A six-opcode interpreter -/

/-- Machine state: program counter, stack (top first), memory. -/
structure Mach where
  pc : Nat
  stack : List Nat
  mem : Nat → Byte

inductive Halt where
  | stop
  | ret (out : Bytes)
  deriving DecidableEq, Repr

/-- `n` bytes of `code` from `i`, zero past the end (`PUSHn`, `CODECOPY`). -/
def codeSlice (code : Bytes) (i n : Nat) : Bytes := (List.range n).map fun j => code.getD (i + j) 0

/-- One instruction. `none`: an opcode this model does not cover, or a
    stack underflow. -/
def step1 (code : Bytes) (m : Mach) : Option (Mach ⊕ Halt) :=
  let op := (code.getD m.pc 0).val
  if op = 0x00 then some (.inr .stop)
  else if op = 0x60 then some (.inl { m with pc := m.pc + 2, stack := wordVal (codeSlice code (m.pc + 1) 1) :: m.stack })
  else if op = 0x63 then some (.inl { m with pc := m.pc + 5, stack := wordVal (codeSlice code (m.pc + 1) 4) :: m.stack })
  else if op = 0x80 then
    match m.stack with
    | a :: s => some (.inl { m with pc := m.pc + 1, stack := a :: a :: s })
    | [] => none
  else if op = 0x39 then
    match m.stack with
    | dst :: off :: n :: s =>
      some (.inl { pc := m.pc + 1, stack := s,
                   mem := fun i => if dst ≤ i ∧ i < dst + n then code.getD (off + (i - dst)) 0 else m.mem i })
    | _ => none
  else if op = 0xf3 then
    match m.stack with
    | off :: n :: _ => some (.inr (.ret ((List.range n).map fun j => m.mem (off + j))))
    | _ => none
  else none

/-- Run `code` from a fresh machine for at most `fuel` instructions. -/
def runFrom (code : Bytes) : Nat → Mach → Option Halt
  | 0, _ => none
  | fuel + 1, m =>
    match step1 code m with
    | none => none
    | some (.inr h) => some h
    | some (.inl m') => runFrom code fuel m'

def run (code : Bytes) (fuel : Nat) : Option Halt := runFrom code fuel ⟨0, [], fun _ => 0⟩

/-- What a creation transaction installs: what the init code `RETURN`s. -/
def runInit (init : Bytes) : Option Bytes :=
  match run init 16 with
  | some (.ret out) => some out
  | _ => none

/-! ## `ExtCode` -/

/-- `ExtCode._creationBytecode(data)`:
    `63 <len+1 : 4 bytes> 80 60 0e 60 00 39 60 00 f3 00 <data>`. -/
def initCode (b : Bytes) : Bytes :=
  [0x63] ++ natBE 4 (b.length + 1) ++ [0x80, 0x60, 0x0e, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3, 0x00] ++ b

/-- `ExtCode.SINGLETON_FACTORY` (ERC-2470). -/
def FACTORY : Nat := 0xce0042B868300000d44A59004Da54A005ffdcf9f

/-- `address(uint160(uint256(h)))`. -/
def addrOf (h : Bytes) : Nat := wordVal h % 2 ^ 160

/-- The CREATE2 input `0xff ++ deployer ++ salt ++ keccak256(init)`. -/
def create2Input (K : Bytes → Bytes) (deployer salt : Nat) (init : Bytes) : Bytes :=
  [0xff] ++ natBE 20 deployer ++ word salt ++ K init

/-- EIP-1014, and `ExtCode._calculateAddress` (which hashes
    `abi.encodePacked(bytes1(0xff), SINGLETON_FACTORY, bytes32(0),
    keccak256(creationBytecode))`, the same bytes). -/
def create2Addr (K : Bytes → Bytes) (deployer salt : Nat) (init : Bytes) : Nat :=
  addrOf (K (create2Input K deployer salt init))

/-- The pointer of a buffer. -/
def ptrOf (K : Bytes → Bytes) (b : Bytes) : Nat := create2Addr K FACTORY 0 (initCode b)

/-- EIP-170. -/
def MAX_CODE : Nat := 24576

/-- `ExtCode.write(buffer)` on the code of all accounts: the pointer and the
    code after, `none` when it reverts (`ExtCodeWriteFailed`). -/
def extWrite (K : Bytes → Bytes) (code : Nat → Bytes) (b : Bytes) : Option ((Nat → Bytes) × Nat) :=
  let p := ptrOf K b
  if code p ≠ [] then some (code, p)
  else
    -- `SINGLETON_FACTORY.deploy(bytecode, 0)`: CREATE2 at `p`, which is empty
    match runInit (initCode b) with
    | some rt => if rt.length ≤ MAX_CODE then some (fun a => if a = p then rt else code a, p) else none
    | none => none

/-- `Evaluator._extcodecopy(pointer)`: `extcodecopy(pointer, _, 1, size - 1)`,
    `none` (`PointerWithoutCode`) when there is no code. -/
def readPtr (code : Nat → Bytes) (p : Nat) : Option Bytes :=
  let c := code p
  if c.length = 0 then none else some (codeSlice c 1 (c.length - 1))

/-! ## The creation code returns `0x00 ++ buffer` -/

theorem codeSlice_eq (l : Bytes) (i n : Nat) (h : i + n ≤ l.length) :
    codeSlice l i n = (l.drop i).take n := by
  unfold codeSlice
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    simp only [List.length_map, List.length_range] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

theorem codeSlice_drop (l : Bytes) (i : Nat) (h : i ≤ l.length) : codeSlice l i (l.length - i) = l.drop i := by
  rw [codeSlice_eq l i _ (by omega), List.take_of_length_le (by simp)]

theorem natBE_lt (n : Nat) (h : n < 2 ^ 32) : wordVal (natBE 4 n) = n :=
  wordVal_natBE 4 n (by simpa using h)

/-- The header of `initCode`, before the data. -/
def hdr (x0 x1 x2 x3 : Byte) : Bytes :=
  [0x63, x0, x1, x2, x3, 0x80, 0x60, 0x0e, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3, 0x00]

theorem getD_hdr (x0 x1 x2 x3 : Byte) (b : Bytes) (i : Nat) (h : i < 15) :
    (hdr x0 x1 x2 x3 ++ b).getD i 0 = (hdr x0 x1 x2 x3).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hdr]; omega)]

theorem runFrom_inl {c : Bytes} {f : Nat} {m m' : Mach} (h : step1 c m = some (.inl m')) :
    runFrom c (f + 1) m = runFrom c f m' := by
  simp [runFrom, h]

theorem step_push1 {c : Bytes} {pc : Nat} {st : List Nat} {mem : Nat → Byte} (h : (c.getD pc 0).val = 0x60) :
    step1 c ⟨pc, st, mem⟩ = some (.inl ⟨pc + 2, wordVal (codeSlice c (pc + 1) 1) :: st, mem⟩) := by
  simp only [step1, h]; simp

theorem step_push4 {c : Bytes} {pc : Nat} {st : List Nat} {mem : Nat → Byte} (h : (c.getD pc 0).val = 0x63) :
    step1 c ⟨pc, st, mem⟩ = some (.inl ⟨pc + 5, wordVal (codeSlice c (pc + 1) 4) :: st, mem⟩) := by
  simp only [step1, h]; simp

theorem step_dup1 {c : Bytes} {pc a : Nat} {st : List Nat} {mem : Nat → Byte} (h : (c.getD pc 0).val = 0x80) :
    step1 c ⟨pc, a :: st, mem⟩ = some (.inl ⟨pc + 1, a :: a :: st, mem⟩) := by
  simp only [step1, h]; simp

theorem step_codecopy {c : Bytes} {pc dst off n : Nat} {st : List Nat} {mem : Nat → Byte}
    (h : (c.getD pc 0).val = 0x39) :
    step1 c ⟨pc, dst :: off :: n :: st, mem⟩ = some (.inl ⟨pc + 1, st,
      fun i => if dst ≤ i ∧ i < dst + n then c.getD (off + (i - dst)) 0 else mem i⟩) := by
  simp only [step1, h]; simp

theorem step_return {c : Bytes} {pc off n : Nat} {st : List Nat} {mem : Nat → Byte}
    (h : (c.getD pc 0).val = 0xf3) :
    step1 c ⟨pc, off :: n :: st, mem⟩ = some (.inr (.ret ((List.range n).map fun j => mem (off + j)))) := by
  simp only [step1, h]; simp

/-- **The creation code returns `0x00 ++ buffer`** (for buffers below
    `2^32 - 1` bytes, which `PUSH4` holds; EIP-170 caps code far below). -/
theorem runInit_initCode (b : Bytes) (hb : b.length + 1 < 2 ^ 32) :
    runInit (initCode b) = some (0 :: b) := by
  have hl : (natBE 4 (b.length + 1)).length = 4 := length_natBE 4 _
  obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, natBE 4 (b.length + 1) = [x0, x1, x2, x3] := by
    match natBE 4 (b.length + 1), hl with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  have hv : wordVal [x0, x1, x2, x3] = b.length + 1 := by rw [← hx]; exact natBE_lt _ hb
  have hc : initCode b = hdr x0 x1 x2 x3 ++ b := by
    simp [initCode, hx, hdr]
  rw [hc]
  generalize hcode : hdr x0 x1 x2 x3 ++ b = c
  have g : ∀ i, i < 15 → c.getD i 0 = (hdr x0 x1 x2 x3).getD i 0 := fun i hi => by
    rw [← hcode]; exact getD_hdr x0 x1 x2 x3 b i hi
  have hcl : c.length = 15 + b.length := by rw [← hcode]; simp [hdr]; omega
  have s0 : codeSlice c 1 4 = [x0, x1, x2, x3] := by
    simp only [codeSlice, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append]
    rw [g _ (by decide), g _ (by decide), g _ (by decide), g _ (by decide)]; rfl
  have s1 : ∀ i, i < 15 → codeSlice c i 1 = [(hdr x0 x1 x2 x3).getD i 0] := fun i hi => by
    simp only [codeSlice, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]; rw [g i hi]
  have e : ∀ i, i < 15 → (c.getD i 0).val = ((hdr x0 x1 x2 x3).getD i 0).val := fun i hi => by rw [g i hi]
  unfold runInit run
  rw [runFrom_inl (step_push4 (by rw [e 0 (by decide)]; rfl)), s0, hv,
    runFrom_inl (step_dup1 (by rw [e 5 (by decide)]; rfl)),
    runFrom_inl (step_push1 (by rw [e 6 (by decide)]; rfl)), s1 7 (by decide),
    runFrom_inl (step_push1 (by rw [e 8 (by decide)]; rfl)), s1 9 (by decide),
    runFrom_inl (step_codecopy (by rw [e 10 (by decide)]; rfl)),
    runFrom_inl (step_push1 (by rw [e 11 (by decide)]; rfl)), s1 12 (by decide)]
  simp only [runFrom, step_return (by rw [e 13 (by decide)]; rfl : (c.getD 13 0).val = 0xf3)]
  simp only [hdr, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq]
  have w0 : wordVal [(0 : Byte)] = 0 := rfl
  have w14 : wordVal [(0x0e : Byte)] = 14 := rfl
  simp only [w0, w14]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ← hcode]
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hdr]; omega)]
      simp only [List.getElem_cons_succ, hdr, List.length_cons, List.length_nil]
      rw [show 14 + (0 + (j + 1) - 0) - (14 + 1) = j by omega, List.getElem?_eq_getElem (by omega)]
      rfl

/-- **Pointer code is inert**: run in any context, it halts on its first
    byte (`STOP`). So it never reaches `SELFDESTRUCT`, never calls, never
    writes: nothing can change it (with EIP-6780, not even its creator). -/
theorem pointer_inert (b : Bytes) (fuel : Nat) (hf : 0 < fuel) (m : Mach) (hm : m.pc = 0) :
    runFrom (0 :: b) fuel m = some .stop := by
  cases fuel with
  | zero => omega
  | succ f => simp [runFrom, step1, hm]

/-! ## Write, then read -/

/-- **Write then read**, into empty code: `write` returns `ptrOf b`, puts
    `0x00 ++ b` there and nothing else anywhere; the evaluator then reads
    exactly `b`. (Buffers below `2^32 - 1` bytes: calldata that large is
    beyond any block's gas.) -/
theorem extWrite_fresh {K : Bytes → Bytes} {code code' : Nat → Bytes} {b : Bytes} {p : Nat}
    (hb : b.length + 1 < 2 ^ 32)
    (h : extWrite K code b = some (code', p)) (he : code (ptrOf K b) = []) :
    p = ptrOf K b ∧ code' p = 0 :: b ∧ (∀ a, a ≠ p → code' a = code a) ∧ readPtr code' p = some b := by
  unfold extWrite at h
  simp only [he, ne_eq, not_true_eq_false, ite_false, runInit_initCode b hb] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, by simp, fun a ha => by simp [ha], ?_⟩
    simp only [readPtr, ite_true]
    simp only [List.length_cons, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [show b.length = (0 :: b).length - 1 by simp, codeSlice_drop _ 1 (by simp)]
    rfl
  · simp at h

/-- `write` changes no non-empty code: it only ever fills the empty pointer. -/
theorem extWrite_grows {K : Bytes → Bytes} {code code' : Nat → Bytes} {b : Bytes} {p : Nat}
    (h : extWrite K code b = some (code', p)) : ∀ a, code a ≠ [] → code' a = code a := by
  intro a ha
  unfold extWrite at h
  by_cases hp : code (ptrOf K b) ≠ []
  · rw [ite_t hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]
  · rw [ite_f hp] at h
    cases hr : runInit (initCode b) with
    | none => rw [hr] at h; simp at h
    | some rt =>
      rw [hr] at h
      simp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : a ≠ ptrOf K b := by intro e; subst e; exact hp ha
        simp [this]
      · simp at h

theorem extWrite_ptr {K : Bytes → Bytes} {code code' : Nat → Bytes} {b : Bytes} {p : Nat}
    (h : extWrite K code b = some (code', p)) : p = ptrOf K b := by
  unfold extWrite at h
  simp only at h
  by_cases hp : code (ptrOf K b) ≠ []
  · rw [ite_t hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · rw [ite_f hp] at h
    cases hr : runInit (initCode b) with
    | none => rw [hr] at h; simp at h
    | some rt =>
      rw [hr] at h
      simp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
      · simp at h

/-- Code at a pointer address is the runtime code of a buffer with that
    pointer address. -/
def PtrInv (K : Bytes → Bytes) (code : Nat → Bytes) : Prop :=
  ∀ b, code (ptrOf K b) ≠ [] → ∃ b', ptrOf K b' = ptrOf K b ∧ code (ptrOf K b) = 0 :: b'

theorem extWrite_inv {K : Bytes → Bytes} {code code' : Nat → Bytes} {b : Bytes} {p : Nat}
    (hb : b.length + 1 < 2 ^ 32) (hI : PtrInv K code)
    (h : extWrite K code b = some (code', p)) : PtrInv K code' := by
  intro b₀ h0
  by_cases he : code (ptrOf K b) = []
  · obtain ⟨rfl, hp, hoth, -⟩ := extWrite_fresh hb h he
    by_cases hq : ptrOf K b₀ = ptrOf K b
    · exact ⟨b, hq.symm, by rw [hq, hp]⟩
    · rw [hoth _ hq] at h0 ⊢; exact hI b₀ h0
  · have hg := extWrite_grows h
    by_cases hc : code (ptrOf K b₀) = []
    · -- unchanged: `write` filled nothing
      unfold extWrite at h
      rw [ite_t he] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1] at h0; exact absurd hc h0
    · rw [hg _ hc] at h0 ⊢; exact hI b₀ hc

/-- **What the evaluator reads is what was written.** After `write(b)`
    returned `p` (on code satisfying `PtrInv`), the evaluator reads from `p`
    exactly `b`, or a buffer with the same pointer address. -/
theorem extWrite_read {K : Bytes → Bytes} {code code' : Nat → Bytes} {b : Bytes} {p : Nat}
    (hb : b.length + 1 < 2 ^ 32) (hI : PtrInv K code)
    (h : extWrite K code b = some (code', p)) :
    p = ptrOf K b ∧ code' p ≠ [] ∧ PtrInv K code' ∧
      (readPtr code' p = some b ∨
        ∃ b', b' ≠ b ∧ ptrOf K b' = ptrOf K b ∧ readPtr code' p = some b') := by
  have hp := extWrite_ptr h
  subst hp
  have hI' := extWrite_inv hb hI h
  have hne : code' (ptrOf K b) ≠ [] := by
    by_cases he : code (ptrOf K b) = []
    · rw [(extWrite_fresh hb h he).2.1]; simp
    · rw [extWrite_grows h _ he]; exact he
  refine ⟨rfl, hne, hI', ?_⟩
  obtain ⟨b', hb', hc⟩ := hI' b hne
  have hr : readPtr code' (ptrOf K b) = some b' := by
    simp only [readPtr, hc, List.length_cons, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [show b'.length = (0 :: b').length - 1 by simp, codeSlice_drop _ 1 (by simp)]
    rfl
  by_cases he : b' = b
  · subst he; exact .inl hr
  · exact .inr ⟨b', he, hb', hr⟩

end Access
