import MultiSend.Core

/-!
# `Authorization._authorize`: every transaction the avatar executes passed its permission

Transcription of `Authorization._authorize` and `_transaction`
(`contracts/core/Authorization.sol`, `contracts-v3-next` at `cad7518b`). The
dispatch to batches is `MultiSend.checks`; this file adds the per-transaction
check and threads the consumptions through a batch.

The evaluator is a separate, stateless contract that Core calls
(`IEvaluator.evaluate`, a staticcall). Core trusts its answer: the status
decides, and the consumptions it returns are what Core passes to the next
transaction and finally settles. So the evaluator is a parameter here, an
arbitrary function, and every theorem holds for every evaluator.

Deviations, each checked by reading the code:
- Storage is functions: `clearance` per target (`0` None, `1` Target, `2`
  Function, as `enum Clearance`), `scopeConfig` per key, unwrappers per
  target and selector (`MultiSend.checks`).
- The evaluator is a function of `scopeConfig` and the transaction, `none`
  when the call reverts (also when `evaluator` has no code:
  `EvaluatorNotAContract`). The status is a number, `0` passes.
- Reverts are `none`, without the error.
-/

namespace EndToEnd
open MultiSend

/-- `Consumption`: an allowance key, the balance the evaluator read, and the
    amount consumed. -/
structure Consumption where
  key : Nat
  balance : Nat
  consumed : Nat
  deriving DecidableEq, Repr

/-- `IEvaluator.evaluate(scopeConfig, to, value, data, operation, consumptions)`:
    `(status, next)`, `none` if it reverts. -/
abbrev Evaluator := Nat → Entry → List Consumption → Option (Nat × List Consumption)

/-- A role's permissions. -/
structure Role where
  clearance : Nat → Nat
  scope : Nat → Nat

/-! ## Scope resolution -/

/-- `bytes32(bytes20(to)) | (bytes32(selector) >> 160)`. -/
def fnKey (to s : Nat) : Nat := to * 2 ^ 96 + s * 2 ^ 64
/-- `bytes32(bytes20(to)) | (~bytes32(0) >> 160)`. -/
def targetKey (to : Nat) : Nat := to * 2 ^ 96 + (2 ^ 96 - 1)
/-- `bytes32(selector) >> 160`: the function key of address zero. -/
def globalKey (s : Nat) : Nat := s * 2 ^ 64

/-- The two lookups of `_transaction`. -/
def resolve (r : Role) (to : Nat) (data : Bytes) : Nat :=
  let sc :=
    if r.clearance to = 2 then
      (if 4 ≤ data.length then r.scope (fnKey to (selector data)) else 0)
    else if r.clearance to = 1 then r.scope (targetKey to)
    else 0
  if sc = 0 ∧ 4 ≤ data.length then r.scope (globalKey (selector data)) else sc

/-- The execution options: bit 0 send, bit 1 delegatecall. -/
def optionsOk (sc value op : Nat) : Bool :=
  !((sc / 2 ^ 160) % 2 = 0 && value > 0) && !((sc / 2 ^ 160 / 2) % 2 = 0 && op = 1)

/-- `_transaction`: the consumptions after one transaction, `none` if it reverts. -/
def transaction (r : Role) (ev : Evaluator) (cons : List Consumption) (e : Entry) :
    Option (List Consumption) :=
  if e.data.length ≠ 0 ∧ e.data.length < 4 then none   -- FunctionSignatureTooShort
  else
    let sc := resolve r e.to e.data
    if sc = 0 then none                                  -- TransactionNotAllowed
    else if !optionsOk sc e.value e.op then none         -- SendNotAllowed / DelegateCallNotAllowed
    else
      match ev sc e cons with
      | none => none
      | some (status, next) => if status ≠ 0 then none else some next   -- ConditionViolation

/-- The checks of a batch, in order, each starting from the consumptions the
    previous one returned. -/
def chain (r : Role) (ev : Evaluator) : List Consumption → List Entry → Option (List Consumption)
  | cons, [] => some cons
  | cons, e :: es => (transaction r ev cons e).bind (chain r ev · es)

/-- `_authorize`: the consumptions to settle, `none` if it reverts. -/
def authorize (reg : Nat → Nat → Option Unwrapper) (r : Role) (ev : Evaluator)
    (to value : Nat) (data : Bytes) (op : Nat) : Option (List Consumption) :=
  match checks reg to value data op with
  | none => none
  | some (.single e) => transaction r ev [] e
  | some (.batch es) => chain r ev [] es

/-! ## Keys -/

/-- A function entry is never a target entry: its low 8 bytes are zero. -/
theorem fnKey_ne_targetKey (to to' s : Nat) (_hs : s < 2 ^ 32) : fnKey to s ≠ targetKey to' := by
  unfold fnKey targetKey; omega

/-- Function keys determine target and selector. -/
theorem fnKey_inj {to to' s s' : Nat} (hs : s < 2 ^ 32) (hs' : s' < 2 ^ 32)
    (h : fnKey to s = fnKey to' s') : to = to' ∧ s = s' := by
  unfold fnKey at h; omega

/-- A global entry is the function entry of address zero: it never coincides
    with the function entry of a target (`allow*` reject address zero). -/
theorem globalKey_ne_fnKey {to s s' : Nat} (hto : to ≠ 0) (hs : s < 2 ^ 32) (hs' : s' < 2 ^ 32) :
    globalKey s ≠ fnKey to s' := by
  intro h
  have : fnKey 0 s = fnKey to s' := by simpa [fnKey, globalKey] using h
  exact hto (fnKey_inj hs hs' this).1.symm

theorem selector_lt (data : Bytes) : selector data < 2 ^ 32 := by
  unfold selector
  have := wordVal_lt ((data ++ zeros 4).take 4)
  have hl : ((data ++ zeros 4).take 4).length = 4 := by simp
  rw [hl] at this
  exact Nat.lt_of_lt_of_le this (by decide)

/-! ## What a resolved scope is -/

/-- **Scope resolution.** A transaction resolves a non-zero `scopeConfig`
    only through: the target entry of a target with clearance `Target`; the
    function entry for its own target and selector, on a target with
    clearance `Function`; or the global entry for its selector. The last two
    need a full selector: calldata shorter than four bytes never
    resolves a function or global entry. -/
theorem resolve_cases {r : Role} {to : Nat} {data : Bytes} (h : resolve r to data ≠ 0) :
    (r.clearance to = 1 ∧ resolve r to data = r.scope (targetKey to)) ∨
    (4 ≤ data.length ∧ r.clearance to = 2 ∧ resolve r to data = r.scope (fnKey to (selector data))) ∨
    (4 ≤ data.length ∧ resolve r to data = r.scope (globalKey (selector data))) := by
  generalize hF : r.scope (fnKey to (selector data)) = F at *
  generalize hT : r.scope (targetKey to) = T at *
  generalize hG : r.scope (globalKey (selector data)) = G at *
  have hres : resolve r to data =
      let sc := if r.clearance to = 2 then (if 4 ≤ data.length then F else 0)
        else if r.clearance to = 1 then T else 0
      if sc = 0 ∧ 4 ≤ data.length then G else sc := by
    rw [← hF, ← hT, ← hG]; rfl
  rw [hres] at h ⊢
  by_cases h2 : r.clearance to = 2
  · by_cases h4 : 4 ≤ data.length
    · by_cases hz : F = 0
      · have e : (let sc := if r.clearance to = 2 then (if 4 ≤ data.length then F else 0)
            else if r.clearance to = 1 then T else 0
            if sc = 0 ∧ 4 ≤ data.length then G else sc) = G := by simp [h2, h4, hz]
        rw [e]; exact .inr (.inr ⟨h4, rfl⟩)
      · have e : (let sc := if r.clearance to = 2 then (if 4 ≤ data.length then F else 0)
            else if r.clearance to = 1 then T else 0
            if sc = 0 ∧ 4 ≤ data.length then G else sc) = F := by simp [h2, h4, hz]
        rw [e]; exact .inr (.inl ⟨h4, h2, rfl⟩)
    · simp [h2, h4] at h
  · by_cases h1 : r.clearance to = 1
    · by_cases hz : T = 0 ∧ 4 ≤ data.length
      · have e : (let sc := if r.clearance to = 2 then (if 4 ≤ data.length then F else 0)
            else if r.clearance to = 1 then T else 0
            if sc = 0 ∧ 4 ≤ data.length then G else sc) = G := by simp [h1, hz]
        rw [e]; exact .inr (.inr ⟨hz.2, rfl⟩)
      · have e : (let sc := if r.clearance to = 2 then (if 4 ≤ data.length then F else 0)
            else if r.clearance to = 1 then T else 0
            if sc = 0 ∧ 4 ≤ data.length then G else sc) = T := by simp [h1, hz]
        rw [e]; exact .inl ⟨h1, rfl⟩
    · by_cases h4 : 4 ≤ data.length
      · have e : (let sc := if r.clearance to = 2 then (if 4 ≤ data.length then F else 0)
            else if r.clearance to = 1 then T else 0
            if sc = 0 ∧ 4 ≤ data.length then G else sc) = G := by simp [h2, h1, h4]
        rw [e]; exact .inr (.inr ⟨h4, rfl⟩)
      · simp [h2, h1, h4] at h

/-- Calldata shorter than four bytes, empty included, resolves only a
    target entry. -/
theorem resolve_short {r : Role} {to : Nat} {data : Bytes} (h4 : data.length < 4) :
    resolve r to data = if r.clearance to = 1 then r.scope (targetKey to) else 0 := by
  unfold resolve
  by_cases h2 : r.clearance to = 2
  · simp [h2, show ¬ 4 ≤ data.length by omega]
  · by_cases h1 : r.clearance to = 1 <;> simp [h1, h2, show ¬ 4 ≤ data.length by omega]

/-! ## Every executed transaction passed its permission -/

/-- What a transaction that `_transaction` accepted satisfied. -/
structure Permitted (r : Role) (e : Entry) : Prop where
  /-- Empty, or with a full selector. -/
  length : e.data.length = 0 ∨ 4 ≤ e.data.length
  /-- A scope entry for its target and selector (`resolve_cases`). -/
  scope : resolve r e.to e.data ≠ 0
  /-- Its options allow its value and operation. -/
  options : optionsOk (resolve r e.to e.data) e.value e.op = true

/-- One step of the chain, with the evaluator's verdict on it. -/
def Passed (r : Role) (ev : Evaluator) (cons : List Consumption) (e : Entry)
    (next : List Consumption) : Prop :=
  Permitted r e ∧ ev (resolve r e.to e.data) e cons = some (0, next)

theorem transaction_passed {r : Role} {ev : Evaluator} {cons next : List Consumption} {e : Entry}
    (h : transaction r ev cons e = some next) : Passed r ev cons e next := by
  unfold transaction at h
  by_cases hl : e.data.length ≠ 0 ∧ e.data.length < 4
  · simp [hl] at h
  · rw [ite_eq_right hl] at h
    simp only at h
    by_cases hs : resolve r e.to e.data = 0
    · simp [hs] at h
    · rw [ite_eq_right hs] at h
      by_cases ho : optionsOk (resolve r e.to e.data) e.value e.op = true
      · simp only [ho, Bool.not_true, Bool.false_eq_true, ite_false] at h
        cases hev : ev (resolve r e.to e.data) e cons with
        | none => rw [hev] at h; simp at h
        | some p =>
          obtain ⟨st, nx⟩ := p
          rw [hev] at h
          simp only at h
          by_cases hst : st = 0
          · subst hst; simp at h; subst h
            exact ⟨⟨by omega, hs, ho⟩, hev⟩
          · simp [hst] at h
      · simp [ho] at h

/-- The evaluator passed every transaction of `es`, in order, threading the
    consumptions from `cons` to `cons'`. -/
inductive Chain (r : Role) (ev : Evaluator) : List Consumption → List Entry → List Consumption → Prop
  | nil (cons) : Chain r ev cons [] cons
  | cons {cons mid fin e es} : Passed r ev cons e mid → Chain r ev mid es fin →
      Chain r ev cons (e :: es) fin

theorem chain_sound {r : Role} {ev : Evaluator} :
    ∀ {es : List Entry} {cons fin : List Consumption}, chain r ev cons es = some fin →
      Chain r ev cons es fin
  | [], cons, fin, h => by simp [chain] at h; subst h; exact .nil _
  | e :: es, cons, fin, h => by
    simp only [chain] at h
    cases ht : transaction r ev cons e with
    | none => rw [ht] at h; simp at h
    | some mid =>
      rw [ht] at h
      exact .cons (transaction_passed ht) (chain_sound h)

theorem Chain.mem_permitted {r : Role} {ev : Evaluator} :
    ∀ {cons es fin}, Chain r ev cons es fin → ∀ e ∈ es, Permitted r e
  | _, _, _, .nil _, e, he => by simp at he
  | _, _, _, .cons hp hc, e, he => by
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact hp.1
    · exact hc.mem_permitted e he

/-- **Every transaction the avatar executes passed its permission.** Assume
    every registered unwrapper is `MultiSendUnwrapper` (a deployment fact).
    When `_authorize` lets a call through with consumptions `cons`, there
    is a list `es` of transactions such that
    - the evaluator passed each of them, in order, on its own calldata and
      scope, with the consumptions threaded from `[]` to `cons`, and each
      was `Permitted` (scope entry for its target and selector, options);
    - `es` is what the avatar executes: the call itself (no unwrapper for
      it), or exactly the transactions `MultiSend`'s loop runs on the
      calldata (`MultiSend.checks_exec`). -/
theorem executed_authorized {reg : Nat → Nat → Option Unwrapper} {r : Role} {ev : Evaluator}
    {to value op : Nat} {data junk : Bytes} {self : Nat} {cons : List Consumption}
    (hreg : ∀ t s uw, reg t s = some uw → uw = multiSendUnwrapper)
    (h : authorize reg r ev to value data op = some cons) (hb : data.length < 2 ^ 256) :
    ∃ es, Chain r ev [] es cons ∧ (∀ e ∈ es, Permitted r e) ∧
      ((adapter reg to data = none ∧ es = [⟨op, to, value, data⟩]) ∨
       (let tx := (data.drop 68).take (load data 36)
        let mem := word tx.length ++ tx ++ junk
        execLoop self mem (mload mem 0) (es.length + 1) 32 = some es)) := by
  unfold authorize at h
  cases hc : checks reg to value data op with
  | none => rw [hc] at h; simp at h
  | some c =>
    rw [hc] at h
    cases c with
    | single e =>
      simp only at h
      have hp := transaction_passed h
      have hch : Chain r ev [] [e] cons := .cons hp (.nil _)
      refine ⟨[e], hch, hch.mem_permitted, .inl ?_⟩
      unfold checks at hc
      cases ha : adapter reg to data with
      | none => rw [ha] at hc; simp at hc; exact ⟨rfl, hc.symm ▸ rfl⟩
      | some uw =>
        rw [ha] at hc
        simp only at hc
        cases hr : uw to value data op with
        | none => rw [hr] at hc; simp at hc
        | some us =>
          rw [hr] at hc
          cases us with
          | nil => simp at hc
          | cons u us =>
            change Option.map Checked.batch ((u :: us).mapM (slice data)) = _ at hc
            cases hm : (u :: us).mapM (slice data) with
            | none => rw [hm] at hc; simp at hc
            | some es => rw [hm] at hc; simp at hc
    | batch es =>
      simp only at h
      have hch := chain_sound h
      refine ⟨es, hch, hch.mem_permitted, .inr ?_⟩
      obtain ⟨_, uw, hu, _⟩ := checks_batch_adapter hc
      have := hreg _ _ _ hu
      subst this
      exact checks_exec hu hc hb

/-- `_authorize` lets calldata shorter than four bytes through only as one
    call, under a target entry: never through an unwrapper, a
    function entry or a global entry, and calldata of one to three bytes not
    at all. -/
theorem authorize_short {reg : Nat → Nat → Option Unwrapper} {r : Role} {ev : Evaluator}
    {to value op : Nat} {data : Bytes} {cons : List Consumption} (h4 : data.length < 4)
    (h : authorize reg r ev to value data op = some cons) :
    data = [] ∧ r.clearance to = 1 ∧
      ev (r.scope (targetKey to)) ⟨op, to, value, data⟩ [] = some (0, cons) := by
  unfold authorize at h
  rw [checks_short reg to value op data h4] at h
  simp only at h
  obtain ⟨⟨hl, hs, _⟩, hev⟩ := transaction_passed h
  rw [resolve_short h4] at hs hev
  simp only at hl hs hev
  by_cases h1 : r.clearance to = 1
  · rw [ite_eq_left h1] at hev
    refine ⟨?_, h1, hev⟩
    cases data with
    | nil => rfl
    | cons b t => simp at hl h4; omega
  · simp [h1] at hs

end EndToEnd
