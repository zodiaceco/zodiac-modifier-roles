import Typing.Walk

/-!
# The data-dependent `Malformed`s

`Fault op ops Rd`: what can make a node `Integrity` accepted fail as
`Malformed`, as a predicate on what its operands read (`Rd`: the
`Calldata` and `Length` slots, the return data). One disjunct per case of
`specs/integrity.md` §6, and two cases §6 does not list:

| Disjunct           | §6                                                                                     |
| ------------------ | -------------------------------------------------------------------------------------- |
| `Unread`           | not listed: a `Calldata` / `Length` operand reads nothing (a cleared variant branch)   |
| `BadReturnIndex`   | "Return index": a `ReturnData` index at or past the words the `Call` returned          |
| `BadWidth`         | "Word widths": `Uint` / `Int` not 1..32 bytes; the `Raw` allowance key not 32 bytes    |
| `BadAddress`       | "Addresses": a `Call` target or pricing adapter with non-zero upper 12 bytes          |
| `BadSelector`      | "Selector width": the `selector` of a `Call` not 4 bytes                               |
| `BadBitmask`       | "`Bitmask` lengths": `value`, `mask`, `expected` not of one non-zero length            |
| `BadBounds`        | not listed in §6 (§4 mentions the `Uint` top bit): `Slice` bounds outside the length   |

`local_fault`: on a node `Integrity` accepted, a `Malformed` of the node's
own step (`LocalMal`) is one of these. The proof uses of `Integrity` only
the operand counts and interpretations, and the sources of `Some` /
`Every` / `Slice` operands.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Typing
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate

section
variable (E : Env)

/-- Operand positions read as an address: the `Call` target, the pricing
    adapters of `WithinRatio` and `WithinAllowance`. -/
def AddrPos (op : Op) (n k : Nat) : Prop :=
  (op = .call ∧ k = 0) ∨ (op = .withinRatio ∧ (k = 6 ∨ k = 8) ∧ k < n) ∨
  (op = .withinAllowance ∧ k = 4 ∧ k < n)

def Unread (ops : List Operand) (Rd : Reads) : Prop :=
  ∃ o ∈ ops, (o.src = .calldata ∨ o.src = .length) ∧ (Rd.rd o.index = none ∨ Rd.ln o.index = none)

def BadReturnIndex (ops : List Operand) (Rd : Reads) : Prop :=
  ∃ o ∈ ops, o.src = .returnData ∧ Rd.ret.length ≤ o.index

def BadWidth (op : Op) (ops : List Operand) (Rd : Reads) : Prop :=
  (∃ o ∈ ops, o.i ≠ .raw ∧ ∃ bs, asBytes E Rd o = some bs ∧ (bs.length = 0 ∨ 32 < bs.length)) ∨
  (op = .withinAllowance ∧ ∃ bs, (nth (args E Rd ops) 0).2 = some bs ∧ bs.length ≠ 32)

def BadAddress (op : Op) (ops : List Operand) (Rd : Reads) : Prop :=
  ∃ k, AddrPos op ops.length k ∧ ∃ w, (nth (args E Rd ops) k).word = some w ∧ 2 ^ 160 ≤ w

def BadSelector (op : Op) (ops : List Operand) (Rd : Reads) : Prop :=
  op = .call ∧ 3 ≤ ops.length ∧ ∃ bs, (nth (args E Rd ops) 1).2 = some bs ∧ bs.length ≠ 4

def BadBitmask (op : Op) (ops : List Operand) (Rd : Reads) : Prop :=
  op = .bitmask ∧ ∃ a b c, (nth (args E Rd ops) 0).2 = some a ∧ (nth (args E Rd ops) 1).2 = some b ∧
    (nth (args E Rd ops) 2).2 = some c ∧ (a.length = 0 ∨ b.length ≠ a.length ∨ c.length ≠ a.length)

def BadBounds (op : Op) (ops : List Operand) (Rd : Reads) : Prop :=
  op = .slice ∧ ∃ len, Rd.ln (ops.getD 0 default).index = some len ∧
    bounds (nth (args E Rd ops) 1)
      (if ops.length = 3 then some (nth (args E Rd ops) 2) else none) len = none

/-- **The data-dependent `Malformed`s** of a node, on what it reads. -/
def Fault (op : Op) (ops : List Operand) (Rd : Reads) : Prop :=
  Unread ops Rd ∨ BadReturnIndex ops Rd ∨ BadWidth E op ops Rd ∨ BadAddress E op ops Rd ∨
  BadSelector E op ops Rd ∨ BadBitmask E op ops Rd ∨ BadBounds E op ops Rd

end

/-! ## Operand reads -/

section
variable {E : Env} {Rd : Reads} {ops : List Operand}

theorem nth_args {k : Nat} (hk : k < ops.length) :
    nth (args E Rd ops) k = (ops[k], asBytes E Rd ops[k]) := by
  simp [nth, args, List.getD, hk]

theorem asBytes_none {o : Operand} (ho : o ∈ ops) (h : asBytes E Rd o = none) :
    Unread ops Rd ∨ BadReturnIndex ops Rd := by
  unfold asBytes at h
  cases hs : o.src <;> simp only [hs] at h
  · exact .inl ⟨o, ho, .inl hs, .inl h⟩
  · exact .inl ⟨o, ho, .inr hs, .inr (by simpa using h)⟩
  · refine .inr ⟨o, ho, hs, ?_⟩
    simp only [Option.map_eq_none_iff, List.getElem?_eq_none_iff] at h; exact h
  all_goals simp at h

theorem wordOf_none {i : Interp} {bs : Bytes} (h : wordOf i bs = none) :
    (i = .raw ∧ bs.length ≠ 32) ∨ (i ≠ .raw ∧ (bs.length = 0 ∨ 32 < bs.length)) := by
  unfold wordOf at h
  cases i <;> simp only [reduceCtorEq, false_and, false_or, true_and, ne_eq, not_false_eq_true] at h ⊢
  · split at h <;> simp_all
  all_goals
    split at h
    · assumption
    · simp at h

/-- A word read at position `k`, for an operand that is not `Raw`. -/
theorem word_none {op : Op} {k : Nat} (hk : k < ops.length) (hi : ops[k].i ≠ .raw)
    (h : (nth (args E Rd ops) k).word = none) : Fault E op ops Rd := by
  rw [nth_args hk] at h
  unfold Arg.word at h
  cases hb : asBytes E Rd ops[k] with
  | none =>
    rcases asBytes_none (List.getElem_mem hk) hb with h | h
    · exact .inl h
    · exact .inr (.inl h)
  | some bs =>
    rw [hb] at h
    simp only [Option.bind_some] at h
    rcases wordOf_none h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1 hi
    · exact .inr (.inr (.inl (.inl ⟨ops[k], List.getElem_mem hk, hi, bs, hb, h2⟩)))

theorem uint_none {op : Op} {k : Nat} (hk : k < ops.length) (hi : ops[k].i = .uint)
    (h : (nth (args E Rd ops) k).uint = none) : Fault E op ops Rd := by
  apply word_none hk (by rw [hi]; simp)
  rw [nth_args hk] at h ⊢
  unfold Arg.uint uintOf at h
  unfold Arg.word
  cases hb : asBytes E Rd ops[k] with
  | none => rfl
  | some bs =>
    rw [hb] at h
    simp only [Option.bind_some] at h ⊢
    split at h
    · assumption
    · split at h
      · rename_i hh; rw [hi] at hh; simp at hh
      · simp at h

theorem addr_none {op : Op} {k : Nat} (hk : k < ops.length) (hi : ops[k].i ≠ .raw)
    (hpos : AddrPos op ops.length k) (h : (nth (args E Rd ops) k).addr = none) :
    Fault E op ops Rd := by
  cases hw : (nth (args E Rd ops) k).word with
  | none => exact word_none hk hi hw
  | some w =>
    refine .inr (.inr (.inr (.inl ⟨k, hpos, w, hw, ?_⟩)))
    unfold Arg.word at hw
    unfold Arg.addr addrOf at h
    cases hb : (nth (args E Rd ops) k).2 with
    | none => rw [hb] at hw; simp at hw
    | some bs =>
      rw [hb] at hw h
      simp only [Option.bind_some] at hw h
      rw [hw] at h
      simp only at h
      split at h
      · assumption
      · simp at h

theorem read_none {op : Op} {k : Nat} (hk : k < ops.length) (h : (nth (args E Rd ops) k).2 = none) :
    Fault E op ops Rd := by
  rw [nth_args hk] at h
  rcases asBytes_none (List.getElem_mem hk) h with h | h
  · exact .inl h
  · exact .inr (.inl h)

end

/-! ## The operators' `Malformed`s, on their reads -/

section
variable {E : Env}

theorem compare_mal {op : Op} {l r : Arg} (h : Evaluate.compare E op l r = .malformed) :
    (l.1.i = .raw ∧ (l.2 = none ∨ r.2 = none)) ∨ (l.1.i ≠ .raw ∧ (l.word = none ∨ r.word = none)) := by
  unfold Evaluate.compare at h
  cases hi : l.1.i <;> simp only [hi] at h
  · left; refine ⟨rfl, ?_⟩
    cases hl : l.2 <;> cases hr : r.2 <;> simp_all
    split at h <;> simp at h
  all_goals
    right; refine ⟨by simp, ?_⟩
    cases hl : l.word <;> cases hr : r.word <;> simp_all
    repeat (split at h <;> try simp at h)

theorem bitmask_mal {a b c : Arg} (h : bitmask a b c = .malformed) :
    a.2 = none ∨ b.2 = none ∨ c.2 = none ∨
    ∃ x y z, a.2 = some x ∧ b.2 = some y ∧ c.2 = some z ∧
      (x.length = 0 ∨ y.length ≠ x.length ∨ z.length ≠ x.length) := by
  unfold bitmask at h
  cases ha : a.2 <;> cases hb : b.2 <;> cases hc : c.2 <;> simp only [ha, hb, hc] at h <;>
    try (simp; done)
  rename_i x y z
  right; right; right
  refine ⟨x, y, z, rfl, rfl, rfl, ?_⟩
  split at h
  · assumption
  · split at h <;> simp at h

theorem priceOf_mal {ad pa : Arg} (h : priceOf E ad pa = .error .malformed) :
    ad.addr = none ∨ pa.2 = none := by
  unfold priceOf at h
  cases hx : adapterOf E ad pa with
  | none =>
    unfold adapterOf at hx
    cases ha : ad.addr <;> cases hp : pa.2 <;> simp [ha, hp] at hx ⊢
    split at hx <;> simp at hx
  | some x =>
    rw [hx] at h; simp only at h
    cases hq : Allowance.price x with
    | ok p => simp [hq] at h
    | error s => simp [hq] at h; cases s <;> simp [Status.ofAllowance] at h

theorem align_mal {a b : Nat} {us : List Arg} (h : align E a b us = some (.error .malformed)) :
    (us.length ≠ 0 ∧ ((nth us 0).uint = none ∨ (nth us 1).uint = none)) ∨
    (us.length ≠ 0 ∧ us.length ≠ 2 ∧ priceOf E (nth us 2) (nth us 3) = .error .malformed) ∨
    (us.length ≠ 0 ∧ us.length ≠ 2 ∧ us.length ≠ 4 ∧
      priceOf E (nth us 4) (nth us 5) = .error .malformed) := by
  unfold align at h
  split at h
  · simp at h
  rename_i hl0
  cases h0 : (nth us 0).uint with
  | none => exact .inl ⟨hl0, .inl rfl⟩
  | some da =>
    cases h1 : (nth us 1).uint with
    | none => exact .inl ⟨hl0, .inr rfl⟩
    | some db =>
      simp only [h0, h1] at h
      right
      cases hs : Allowance.scaleDecimals a b da db with
      | none => simp [hs] at h
      | some p =>
        obtain ⟨a1, b1⟩ := p
        simp only [hs] at h
        split at h
        · simp at h
        rename_i hl2
        cases hp : priceOf E (nth us 2) (nth us 3) with
        | error s => simp [hp] at h; subst h; exact .inl ⟨hl0, hl2, rfl⟩
        | ok p =>
          simp only [hp] at h
          cases hm : Allowance.mul? a1 p with
          | none => simp [hm] at h
          | some a2 =>
            simp only [hm] at h
            split at h
            · cases hb : Allowance.mul? b1 Allowance.ONE <;> simp [hb] at h
            · rename_i hl4
              cases hq : priceOf E (nth us 4) (nth us 5) with
              | error s => simp [hq] at h; subst h; exact .inr ⟨hl0, hl2, hl4, rfl⟩
              | ok q =>
                simp only [hq] at h
                cases hb : Allowance.mul? b1 q <;> simp [hb] at h
end

section
variable {E : Env}

theorem withinRatio_mal {xs : List Arg} (h : withinRatio E xs = some .malformed) :
    (nth xs 0).uint = none ∨ (nth xs 1).uint = none ∨ (nth xs 2).uint = none ∨
    (nth xs 3).uint = none ∨ ∃ a b, align E a b (xs.drop 4) = some (.error .malformed) := by
  unfold withinRatio at h
  cases h0 : (nth xs 0).uint with
  | none => exact .inl rfl
  | some ref =>
  cases h1 : (nth xs 1).uint with
  | none => exact .inr (.inl rfl)
  | some rel =>
  cases h2 : (nth xs 2).uint with
  | none => exact .inr (.inr (.inl rfl))
  | some mn =>
  cases h3 : (nth xs 3).uint with
  | none => exact .inr (.inr (.inr (.inl rfl)))
  | some mx =>
  simp only [h0, h1, h2, h3] at h
  right; right; right; right
  cases ha : align E ref rel (xs.drop 4) with
  | none => simp [ha] at h
  | some r =>
    cases r with
    | error s => simp [ha] at h; subst h; exact ⟨ref, rel, ha⟩
    | ok p =>
      exfalso
      obtain ⟨a, b⟩ := p
      simp only [ha] at h
      split at h
      · simp at h
      · generalize hbel : (if mn = 0 then some false else
          match Allowance.mul? b BPS, Allowance.mul? a mn with
          | some x, some y => some (decide (x < y))
          | _, _ => none) = below at h
        rcases below with _ | _ | _
        · simp at h
        · simp only at h
          split at h
          · simp at h
          · revert h
            cases Allowance.mul? b BPS <;> cases Allowance.mul? a mx <;> simp
            split <;> simp
        · simp at h

theorem withinAllowance_mal {xs : List Arg} {c c' : List Entry}
    (h : withinAllowance E xs c = some (.malformed, c')) :
    (nth xs 0).word = none ∨ (nth xs 1).uint = none ∨
    ∃ a, align E a 1 (xs.drop 2) = some (.error .malformed) := by
  unfold withinAllowance at h
  cases h0 : (nth xs 0).word with
  | none => exact .inl rfl
  | some key =>
  cases h1 : (nth xs 1).uint with
  | none => exact .inr (.inl rfl)
  | some amount =>
  simp only [h0, h1] at h
  right; right
  cases ha : align E amount 1 (xs.drop 2) with
  | none => simp [ha] at h
  | some r =>
    cases r with
    | error s => simp [ha] at h; rw [← h.1]; exact ⟨amount, ha⟩
    | ok p =>
      exfalso
      obtain ⟨a, d⟩ := p
      simp only [ha] at h
      split at h <;> simp at h
      rename_i s _
      cases s <;> simp [Status.ofAllowance] at h

theorem encodeArgs_none {count : Nat} : ∀ {xs : List Arg} {heads : List Nat} {tail : Bytes},
    encodeArgs count xs heads tail = none →
      ∃ x ∈ xs, (x.1.i = .raw ∧ x.2 = none) ∨ (x.1.i ≠ .raw ∧ x.word = none)
  | [], _, _, h => by simp [encodeArgs] at h
  | x :: xs, heads, tail, h => by
    unfold encodeArgs at h
    split at h
    · rename_i hr
      cases hb : x.2 with
      | none => exact ⟨x, by simp, .inl ⟨hr, hb⟩⟩
      | some b =>
        rw [hb] at h; simp only at h
        obtain ⟨y, hy, h'⟩ := encodeArgs_none h
        exact ⟨y, by simp [hy], h'⟩
    · rename_i hr
      cases hw : x.word with
      | none => exact ⟨x, by simp, .inr ⟨hr, hw⟩⟩
      | some w =>
        rw [hw] at h; simp only at h
        obtain ⟨y, hy, h'⟩ := encodeArgs_none h
        exact ⟨y, by simp [hy], h'⟩

theorem callExec_mal {xs : List Arg} (h : callExec E xs = .error .malformed) :
    (nth xs 0).addr = none ∨ (xs.length = 2 ∧ (nth xs 1).2 = none) ∨
    (xs.length ≠ 2 ∧ ((nth xs 1).bytes4 = none ∨ encodeArgs (xs.length - 2) (xs.drop 2) [] [] = none)) := by
  unfold callExec at h
  cases he : encodeCall xs with
  | some p =>
    exfalso
    obtain ⟨to, data⟩ := p
    simp only [he] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h <;> simp at h
  | none =>
    unfold encodeCall at he
    cases ha : (nth xs 0).addr with
    | none => exact .inl rfl
    | some to =>
      simp only [ha] at he
      right
      split at he
      · rename_i h2
        left; refine ⟨h2, ?_⟩
        cases hb : (nth xs 1).2 with
        | none => rfl
        | some _ => simp [hb] at he
      · rename_i h2
        right; refine ⟨h2, ?_⟩
        cases hs : (nth xs 1).bytes4 with
        | none => exact .inl rfl
        | some sel =>
          simp only [hs] at he
          cases hx : encodeArgs (xs.length - 2) (xs.drop 2) [] [] with
          | none => exact .inr rfl
          | some p => simp [hx] at he

theorem lengths_mal {σ : Type} {M : Mem σ} {s : σ} {ops : List Operand}
    (h : lengths M s ops = .error .malformed) : ops = [] ∨ ∃ o ∈ ops, M.ln s o.index = none := by
  cases ops with
  | nil => exact .inl rfl
  | cons o os =>
    right
    unfold lengths at h
    cases hn : M.ln s o.index with
    | none => exact ⟨o, by simp, hn⟩
    | some n =>
      simp only [hn] at h
      suffices H : ∀ os', (∀ o' ∈ os', o' ∈ os) → lengths.go M s n os' = .error .malformed →
          ∃ o' ∈ os, M.ln s o'.index = none by
        obtain ⟨o', ho', h'⟩ := H os (fun _ h => h) h
        exact ⟨o', by simp [ho'], h'⟩
      intro os' hsub hgo
      induction os' with
      | nil => simp [lengths.go] at hgo
      | cons o' os'' ih =>
        simp only [lengths.go] at hgo
        cases hn' : M.ln s o'.index with
        | none => exact ⟨o', hsub o' (by simp), hn'⟩
        | some m =>
          simp only [hn'] at hgo
          split at hgo
          · simp at hgo
          · exact ih (fun x hx => hsub x (by simp [hx])) hgo
end

/-! ## What `Integrity` says about a node's operands -/

section
variable (ns : Array FNode) (sc : Scope)

theorem kinds_vv {ops : List Operand} (h : matchK ns sc ops "vv".toList = true) : ops.length = 2 := by
  rw [show "vv".toList = ['v', 'v'] from rfl] at h
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, ops⟩⟩⟩ <;> simp [matchK] at h ⊢

theorem kinds_bbb {ops : List Operand} (h : matchK ns sc ops "bbb".toList = true) : ops.length = 3 := by
  rw [show "bbb".toList = ['b', 'b', 'b'] from rfl] at h
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, ops⟩⟩⟩⟩ <;> simp [matchK] at h ⊢

theorem kinds_slice {ops : List Operand} (h : matchK ns sc ops "cn|n".toList = true) :
    (ops.length = 2 ∨ ops.length = 3) ∧ isKind ns sc (ops.getD 0 default) 'c' = true := by
  rw [show "cn|n".toList = ['c', 'n', '|', 'n'] from rfl] at h
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, ops⟩⟩⟩⟩ <;> simp [matchK] at h ⊢ <;> simp [h]

theorem kinds_ratio {ops : List Operand} (h : matchK ns sc ops "uuuu|uu|ub|ub".toList = true) :
    (ops.length = 4 ∨ ops.length = 6 ∨ ops.length = 8 ∨ ops.length = 10) ∧
    ∀ m < ops.length, m ≠ 7 → m ≠ 9 → isKind ns sc (ops.getD m default) 'u' = true := by
  rw [show "uuuu|uu|ub|ub".toList = ['u', 'u', 'u', 'u', '|', 'u', 'u', '|', 'u', 'b', '|', 'u', 'b']
    from rfl] at h
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | ⟨o7,
    _ | ⟨o8, _ | ⟨o9, _ | ⟨o10, ops⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [matchK, Nat.forall_lt_succ_right] at h ⊢ <;> simp [h]

theorem kinds_allow {ops : List Operand} (h : matchK ns sc ops "wu|uu|ub".toList = true) :
    (ops.length = 2 ∨ ops.length = 4 ∨ ops.length = 6) ∧
    ∀ m < ops.length, 1 ≤ m → m ≠ 5 → isKind ns sc (ops.getD m default) 'u' = true := by
  rw [show "wu|uu|ub".toList = ['w', 'u', '|', 'u', 'u', '|', 'u', 'b'] from rfl] at h
  rcases ops with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, ops⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [matchK, Nat.forall_lt_succ_right] at h ⊢ <;> simp [h]

theorem isKind_u_uint {o : Operand} (h : isKind ns sc o 'u' = true) : o.i = .uint := by
  simp [isKind] at h; exact h.2

theorem isKind_c_cd {o : Operand} (h : isKind ns sc o 'c' = true) : o.src = .calldata := by
  simp [isKind] at h; exact h.1

end

/-! ## The classification -/

section
variable {E : Env} {Rd : Reads} {ops : List Operand}

theorem getD_eq {k : Nat} (hk : k < ops.length) : ops.getD k default = ops[k] := by
  simp [List.getD, hk]

theorem nth_drop (xs : List Arg) (d j : Nat) : nth (xs.drop d) j = nth xs (d + j) := by
  simp [nth, List.getD]

theorem args_length : (args E Rd ops).length = ops.length := by simp [args]

theorem mem_args {x : Arg} (h : x ∈ args E Rd ops) : x.1 ∈ ops ∧ x.2 = asBytes E Rd x.1 := by
  simp only [args, List.mem_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  exact ⟨ho, rfl⟩

theorem arg_none {op : Op} {x : Arg} (hx : x ∈ args E Rd ops) (h : x.2 = none) : Fault E op ops Rd := by
  obtain ⟨ho, he⟩ := mem_args hx
  rw [he] at h
  rcases asBytes_none ho h with h | h
  · exact .inl h
  · exact .inr (.inl h)

theorem arg_word_none {op : Op} {x : Arg} (hx : x ∈ args E Rd ops) (hi : x.1.i ≠ .raw)
    (h : x.word = none) : Fault E op ops Rd := by
  obtain ⟨ho, he⟩ := mem_args hx
  unfold Arg.word at h
  cases hb : x.2 with
  | none => exact arg_none hx hb
  | some bs =>
    rw [hb] at h
    simp only [Option.bind_some] at h
    rcases wordOf_none h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1 hi
    · exact .inr (.inr (.inl (.inl ⟨x.1, ho, hi, bs, he ▸ hb, h2⟩)))

end

section
variable (E : Env) (ns : Array FNode) (R : Sh) (v : Val)

/-- **Integrity leaves only the §6 cases.** On a node `Integrity` accepts
    (in scope `sc`), a `Malformed` of the node's own step is a `Fault` of
    what its operands read. -/
theorem local_fault {sc : Scope} {op : Op} {ops : List Operand} {kids : List Rule} {ret : List Nat}
    {S : SpecSt} (h : Evaluate.nodeOK ns sc op ops kids.length) (hl : LocalMal E R v ret (.mk op ops kids) S) :
    Fault E op ops ((spec R v).reads S ret) := by
  unfold Evaluate.nodeOK at h
  obtain ⟨-, -, h⟩ := h
  simp only [LocalMal] at hl
  generalize hRd : (spec R v).reads S ret = Rd at *
  have hxs : argsAt E (spec R v) ret S ops = args E Rd ops := by rw [← hRd]; rfl
  rw [hxs] at hl
  have hlen := (args_length (E := E) (Rd := Rd) (ops := ops))
  cases op with
  | and | or => exact hl.elim
  | some | every =>
    simp only at h hl
    rcases lengths_mal hl with h0 | ⟨o, ho, hn⟩
    · exact absurd (by rw [h0]; rfl) h.1
    · have := List.all_eq_true.mp h.2.2 o ho
      simp only [decide_eq_true_eq] at this
      refine .inl ⟨o, ho, .inl (isKind_c_cd ns sc this.1), .inr ?_⟩
      rw [← hRd]; exact hn
  | slice =>
    simp only at h hl
    obtain ⟨hn, hk⟩ := kinds_slice ns sc h.2.1
    have h0 : 0 < ops.length := by omega
    rcases hl with hl | ⟨len, hlen', hb⟩
    · refine .inl ⟨ops[0], List.getElem_mem h0, .inl ?_, .inr ?_⟩
      · rw [← getD_eq h0]; exact isKind_c_cd ns sc hk
      · rw [← hRd, ← getD_eq h0]; exact hl
    · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, len, ?_, hb⟩)))))
      rw [← hRd]; exact hlen'
  | equal | greaterThan | lessThan =>
    simp only at h hl
    have h2 := kinds_vv ns sc h.2.1
    have hi := h.2.2.1
    rcases compare_mal hl with ⟨-, hn | hn⟩ | ⟨hr, hn | hn⟩
    · exact read_none (k := 0) (by omega) hn
    · exact read_none (k := 1) (by omega) hn
    · rw [nth_args (by omega)] at hn hr
      exact word_none (k := 0) (by omega) (by simpa [getD_eq (show 0 < ops.length by omega)] using hr)
        (by rw [nth_args (by omega)]; exact hn)
    · rw [nth_args (by omega)] at hr
      rw [getD_eq (show 0 < ops.length by omega), getD_eq (show 1 < ops.length by omega)] at hi
      exact word_none (k := 1) (by omega) (by rw [← hi]; simpa using hr) hn
  | bitmask =>
    simp only at h hl
    have h3 := kinds_bbb ns sc h.2
    rcases bitmask_mal hl with hn | hn | hn | ⟨a, b, c, ha, hb, hc, hh⟩
    · exact read_none (k := 0) (by omega) hn
    · exact read_none (k := 1) (by omega) hn
    · exact read_none (k := 2) (by omega) hn
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, a, b, c, ha, hb, hc, hh⟩)))))
  | withinRatio =>
    simp only at h hl
    obtain ⟨hn, hk⟩ := kinds_ratio ns sc h.2.1
    have hu : ∀ m (hm : m < ops.length), m ≠ 7 → m ≠ 9 → ops[m].i = .uint := fun m hm h7 h9 => by
      rw [← getD_eq hm]; exact isKind_u_uint ns sc (hk m hm h7 h9)
    have hU : ∀ m < ops.length, m ≠ 7 → m ≠ 9 → (nth (args E Rd ops) m).uint = none →
        Fault E .withinRatio ops Rd := fun m hm h7 h9 hu' => uint_none hm (hu m hm h7 h9) hu'
    have hP : ∀ m, m < ops.length → m + 1 < ops.length → (m = 6 ∨ m = 8) →
        priceOf E (nth (args E Rd ops) m) (nth (args E Rd ops) (m + 1)) = .error .malformed →
        Fault E .withinRatio ops Rd := by
      intro m hm hm1 h68 hp
      rcases priceOf_mal hp with ha | ha
      · exact addr_none hm (by rw [hu m hm (by omega) (by omega)]; simp)
          (.inr (.inl ⟨rfl, h68, hm⟩)) ha
      · exact read_none hm1 ha
    rcases withinRatio_mal hl with hn' | hn' | hn' | hn' | ⟨a, b, ha⟩
    · exact hU 0 (by omega) (by omega) (by omega) hn'
    · exact hU 1 (by omega) (by omega) (by omega) hn'
    · exact hU 2 (by omega) (by omega) (by omega) hn'
    · exact hU 3 (by omega) (by omega) (by omega) hn'
    · rcases align_mal ha with ⟨hl0, hn' | hn'⟩ | ⟨hl0, hl2, hp⟩ | ⟨hl0, hl2, hl4, hp⟩ <;>
        simp only [List.length_drop, hlen, nth_drop] at *
      · exact hU 4 (by omega) (by omega) (by omega) hn'
      · exact hU 5 (by omega) (by omega) (by omega) hn'
      · exact hP 6 (by omega) (by omega) (by omega) hp
      · exact hP 8 (by omega) (by omega) (by omega) hp
  | withinAllowance =>
    simp only at h hl
    obtain ⟨hn, hk⟩ := kinds_allow ns sc h.2.1
    have hraw := h.2.2
    have hu : ∀ m (hm : m < ops.length), 1 ≤ m → m ≠ 5 → ops[m].i = .uint := fun m hm h1 h5 => by
      rw [← getD_eq hm]; exact isKind_u_uint ns sc (hk m hm h1 h5)
    have hU : ∀ m < ops.length, 1 ≤ m → m ≠ 5 → (nth (args E Rd ops) m).uint = none →
        Fault E .withinAllowance ops Rd := fun m hm h1 h5 hu' => uint_none hm (hu m hm h1 h5) hu'
    obtain ⟨c, c', hl⟩ := hl
    rcases withinAllowance_mal hl with hw | hn' | ⟨a, ha⟩
    · unfold Arg.word at hw
      cases hb : (nth (args E Rd ops) 0).2 with
      | none => exact read_none (k := 0) (by omega) hb
      | some bs =>
        rw [hb] at hw
        simp only [Option.bind_some] at hw
        rw [nth_args (by omega)] at hw
        rw [← getD_eq (show 0 < ops.length by omega), hraw] at hw
        simp only [wordOf] at hw
        refine .inr (.inr (.inl (.inr ⟨rfl, bs, hb, ?_⟩)))
        split at hw
        · simp at hw
        · assumption
    · exact hU 1 (by omega) (by omega) (by omega) hn'
    · rcases align_mal ha with ⟨hl0, hn' | hn'⟩ | ⟨hl0, hl2, hp⟩ | ⟨hl0, hl2, hl4, hp⟩ <;>
        simp only [List.length_drop, hlen, nth_drop] at *
      · exact hU 2 (by omega) (by omega) (by omega) hn'
      · exact hU 3 (by omega) (by omega) (by omega) hn'
      · rcases priceOf_mal hp with ha' | ha'
        · exact addr_none (k := 4) (by omega) (by rw [hu 4 (by omega) (by omega) (by omega)]; simp)
            (.inr (.inr ⟨rfl, rfl, by omega⟩)) ha'
        · exact read_none (k := 5) (by omega) ha'
      · omega
  | call =>
    simp only at h hl
    obtain ⟨-, h2, hu0, -, -⟩ := h
    have hi0 : ops[0].i = .uint := by
      rw [← getD_eq (show 0 < ops.length by omega)]; exact isKind_u_uint ns sc hu0
    rcases callExec_mal hl with ha | ⟨h2', hn⟩ | ⟨h2', hs | he⟩
    · exact addr_none (by omega) (by rw [hi0]; simp) (.inl ⟨rfl, rfl⟩) ha
    · exact read_none (k := 1) (by omega) hn
    · unfold Arg.bytes4 bytes4Of at hs
      cases hb : (nth (args E Rd ops) 1).2 with
      | none => exact read_none (k := 1) (by omega) hb
      | some bs =>
        rw [hb] at hs
        simp only [Option.bind_some] at hs
        refine .inr (.inr (.inr (.inr (.inl ⟨rfl, by omega, bs, hb, ?_⟩))))
        split at hs
        · simp at hs
        · assumption
    · obtain ⟨x, hx, hx'⟩ := encodeArgs_none he
      have hx2 : x ∈ args E Rd ops := List.mem_of_mem_drop hx
      rcases hx' with ⟨-, hn⟩ | ⟨hi, hn⟩
      · exact arg_none hx2 hn
      · exact arg_word_none hx2 hi hn

end

end Typing
