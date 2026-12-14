import EndToEnd.Authorize
import EndToEnd.Routes
import Evaluate.Faithful
import CheckAndPack

/-!
# Roles authorizes only what the permission says

The top-level statement, composed from the libraries:

* Core (`executed_authorized`, for any evaluator): every transaction the
  avatar executes, batches included, resolved a scope for its own target and
  selector, had options allowing its value and operation, and passed the
  evaluator on its own calldata, with the consumptions threaded;
* `MultiSend` (`checks_exec`): those are exactly the transactions MultiSend
  runs;
* the deployed evaluator (`evNext`: `Evaluator.evaluate` of
  `evaluator-next` on a condition `Integrity` accepted): its pass means the
  calldata is the standard ABI encoding of a value `v` the shapes describe
  (`strict_reading`), and the rules pass when evaluated on `v` itself
  (`evaluate_faithful`).

`roles_authorizes_only_permitted`: when `_authorize` lets a call through,
every transaction the avatar executes is permitted, and either its scope
has no condition, or its calldata encodes a value `v` on which the
permission's rules pass. The rules' meaning on values is
`Evaluate.evaluateSpec` (what each operator computes on `v`: `Operators`).
Allowances are bounded separately, for any evaluator output
(`Allowance.settle_limit`, `EndToEnd.settle_spec`).

Modelling steps this file takes, beyond those of the libraries it uses:

* **Stored conditions.** Core keeps, per scope, a pointer to code holding
  `0x00 ++ buffer` (`ExtCode`). `store sc` is the condition that buffer
  packs (`none` for an empty buffer, which passes everything: the scope's
  pass-through). That the buffer reads back as that condition is
  `ConditionPacking` (`read_header`, `read_shape`, `read_rule`,
  `read_operand`); that the pointer's code is the bytes the owner stored is
  the EVM's (code is immutable once created). Conditions were packed by the
  SDK's `checkAndPack` or by `Evaluator.pack`, so they follow
  `specs/integrity.md` (`integrityOK`).
* **The call context** (`Env`: avatar, `to`, `value`, keccak256 and the
  oracles) is a function of the transaction (`envOf`).
-/

namespace EndToEnd
open DecoderFaithfulness DecoderFaithfulness.Scan Evaluate
open MultiSend (Unwrapped Unwrapper Checked slice checks adapter multiSendUnwrapper
  checks_batch_adapter checks_exec execLoop mload load)

/-! ## Executed calldata is a slice of the call's -/

def checkedEntries : Checked → List MultiSend.Entry
  | .single e => [e]
  | .batch es => es

theorem slice_len {data : MultiSend.Bytes} {u : Unwrapped} {e : MultiSend.Entry} (h : slice data u = some e) :
    e.data.length ≤ data.length := by
  unfold slice at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp [MultiSend.Unwrapped.view]; omega
  · simp at h

theorem mapM_slice_len {data : MultiSend.Bytes} :
    ∀ {us : List Unwrapped} {es : List MultiSend.Entry}, us.mapM (slice data) = some es →
      ∀ e ∈ es, e.data.length ≤ data.length
  | [], es, h => by simp at h; subst h; simp
  | u :: us, es, h => by
    simp only [List.mapM_cons] at h
    cases hu : slice data u with
    | none => rw [hu] at h; simp at h
    | some e =>
      cases hm : us.mapM (slice data) with
      | none => rw [hu, hm] at h; simp at h
      | some es' =>
        rw [hu, hm] at h
        simp at h
        subst h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact slice_len hu
        · exact mapM_slice_len hm x hx

/-- Every transaction `_authorize` checks has calldata no longer than the call's. -/
theorem checks_len {reg : Nat → Nat → Option Unwrapper} {to value op : Nat} {data : MultiSend.Bytes}
    {c : Checked} (h : checks reg to value data op = some c) :
    ∀ e ∈ checkedEntries c, e.data.length ≤ data.length := by
  unfold checks at h
  cases ha : adapter reg to data with
  | none =>
    rw [ha] at h
    simp only [Option.some.injEq] at h; subst h
    intro e he; simp [checkedEntries] at he; subst he; simp
  | some uw =>
    rw [ha] at h
    simp only at h
    cases hr : uw to value data op with
    | none => rw [hr] at h; simp at h
    | some us =>
      rw [hr] at h
      cases us with
      | nil => simp at h
      | cons u us =>
        change Option.map Checked.batch ((u :: us).mapM (slice data)) = _ at h
        cases hm : (u :: us).mapM (slice data) with
        | none => rw [hm] at h; simp at h
        | some es =>
          rw [hm] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          exact mapM_slice_len hm

/-! ## The deployed evaluator -/

/-- A condition Core stores for a scope: shapes and rules `Integrity`
    accepted. `Stored.ofPack` is the one for bytes `Evaluator.pack`
    returned. -/
structure Stored where
  ns : Array FNode
  rs : Array FRule
  ok : integrityOK ns rs

/-- The condition in the bytes `Evaluator.pack` returned. -/
def Stored.ofPack {ns : Array FNode} {rs : Array FRule}
    {b : DecoderFaithfulness.Bytes} (h : ConditionPacking.pack ns rs = some b) :
    Stored :=
  ⟨ns, ConditionPacking.normRules rs, ConditionPacking.integrity_norm (ConditionPacking.pack_eq h).1⟩

/-- The evaluator reading the bytes `Evaluator.pack` returned sees exactly
    `Stored.ofPack`'s shapes and rules, with the capture flags the model
    (`Evaluate.evaluate`) uses. -/
theorem Stored.ofPack_reads {ns : Array FNode} {rs : Array FRule}
    {b : DecoderFaithfulness.Bytes} (hin : ConditionPacking.InputOK ns rs)
    (h : ConditionPacking.pack ns rs = some b) (junk : DecoderFaithfulness.Bytes) :
    ConditionPacking.decShapeAt (b ++ junk) ns.size 0 = build (Stored.ofPack h).ns 0 ∧
    ConditionPacking.decRuleAt (b ++ junk) rs.size 0 = buildR (Stored.ofPack h).rs 0 ∧
    ∀ i < ns.size,
      ConditionPacking.shSelfCap (b ++ junk) (ConditionPacking.shapesPtr + 9 * i) =
        capOf (buildR (Stored.ofPack h).rs 0) i ∧
      ConditionPacking.shInnerCap (b ++ junk) (ConditionPacking.shapesPtr + 9 * i) =
        (build ns i).innerCap (capOf (buildR (Stored.ofPack h).rs 0)) :=
  (ConditionPacking.pack_certain hin h junk).2

/-- The condition in the bytes the SDK's `checkAndPack` returned. -/
def Stored.ofSdk {ss : Array CheckAndPack.ShapeIn} {rs : Array ConditionPacking.RuleIn}
    {b : DecoderFaithfulness.Bytes} (h : CheckAndPack.checkAndPack ss rs = some b) : Stored :=
  Stored.ofPack (CheckAndPack.pack_of_checkAndPack h)

/-- The evaluator reading those bytes sees exactly that condition. -/
theorem Stored.ofSdk_reads {ss : Array CheckAndPack.ShapeIn} {rs : Array ConditionPacking.RuleIn}
    {b : DecoderFaithfulness.Bytes} (h : CheckAndPack.checkAndPack ss rs = some b)
    (junk : DecoderFaithfulness.Bytes) :
    ConditionPacking.decShapeAt (b ++ junk) ss.size 0 = build (Stored.ofSdk h).ns 0 ∧
    ConditionPacking.decRuleAt (b ++ junk) rs.size 0 = buildR (Stored.ofSdk h).rs 0 ∧
    ∀ i < ss.size,
      ConditionPacking.shSelfCap (b ++ junk) (ConditionPacking.shapesPtr + 9 * i) =
        capOf (buildR (Stored.ofSdk h).rs 0) i ∧
      ConditionPacking.shInnerCap (b ++ junk) (ConditionPacking.shapesPtr + 9 * i) =
        (build (Stored.ofSdk h).ns i).innerCap (capOf (buildR (Stored.ofSdk h).rs 0)) :=
  (CheckAndPack.checkAndPack_certain h junk).2

def toA (c : Consumption) : Allowance.Entry := ⟨c.key, c.balance, c.consumed⟩
def ofA (c : Allowance.Entry) : Consumption := ⟨c.key, c.balance, c.consumed⟩

/-- `Evaluator.evaluate` of `evaluator-next` as Core calls it: the scope's
    stored condition, or pass-through for an empty buffer. -/
def evNext (envOf : MultiSend.Entry → Env) (store : Nat → Option Stored) : Evaluator := fun sc e cons =>
  match store sc with
  | none => some (0, cons)
  | some c =>
    (evaluator (envOf e) (build c.ns) e.data (buildR c.rs 0) (cons.map toA)).map
      fun (st, l) => (st, l.map ofA)

theorem code_ne_zero {st : Status} (h : st ≠ .ok) : st.code ≠ 0 := by
  cases st <;> simp_all [Status.code]

/-- **What a pass of the deployed evaluator means.** If `evaluator-next`
    passes a transaction on a stored condition, its calldata is the standard
    ABI encoding of a value `v` the condition's shapes describe, and the
    condition's rules, evaluated on `v` itself, pass with the records
    returned. -/
theorem evNext_passed {envOf : MultiSend.Entry → Env} {store : Nat → Option Stored} {sc : Nat} {e : MultiSend.Entry}
    {cons next : List Consumption} (h : evNext envOf store sc e cons = some (0, next))
    (hl : e.data.length < 2 ^ 200) :
    (store sc = none ∧ next = cons) ∨
    ∃ c v l, store sc = some c ∧ Desc (build c.ns 0) v ∧ content v = e.data ∧
      evaluateSpec (envOf e) (build c.ns 0) v (buildR c.rs 0) (cons.map toA) = some (.ok, l) ∧
      next = l.map ofA := by
  unfold evNext at h
  cases hs : store sc with
  | none => rw [hs] at h; simp at h; exact .inl ⟨rfl, h.symm⟩
  | some c =>
    rw [hs] at h
    simp only at h
    cases he : evaluate (envOf e) (build c.ns) e.data (buildR c.rs 0) (cons.map toA) with
    | none =>
      simp [evaluator, he] at h
    | some r =>
      obtain ⟨st, l⟩ := r
      simp only [evaluator, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      by_cases hst : st = .ok
      · subst hst
        simp only [ite_true] at h
        obtain ⟨-, hn⟩ := h
        have hscan := evaluate_ok_scan c.ok.1 he
        obtain ⟨v, hd, hc⟩ := (strict_reading c.ns c.ok.1 e.data hl).mp hscan
        have hf := evaluate_faithful (envOf e) c.ok.1 c.ok.2.2.2 hl hd hc (cons.map toA)
        rw [hf] at he
        exact .inr ⟨c, v, l, rfl, hd, hc, he, hn.symm⟩
      · simp only [hst, ite_false] at h
        exact absurd h.1 (code_ne_zero hst)

/-! ## The top-level statement -/

/-- **Roles authorizes only what the permission says.** Assume every
    registered unwrapper is `MultiSendUnwrapper` and Core's scopes hold
    conditions packed by the SDK's `checkAndPack` (`Stored.ofSdk`) or by
    `Evaluator.pack` (`Stored.ofPack`). When `_authorize` lets a call
    through (calldata shorter than `2^200` bytes), there is a list `es` of
    transactions such that:
    - `es` is what the avatar executes: the call itself, or exactly the
      transactions MultiSend's loop runs on the calldata;
    - each was `Permitted` (a scope for its target and selector, options
      allowing its value and operation);
    - for each, either its scope has no condition, or its calldata is the
      standard ABI encoding of a value `v` the condition's shapes describe,
      and the condition's rules pass when evaluated on `v`. -/
theorem roles_authorizes_only_permitted {reg : Nat → Nat → Option Unwrapper} {r : Role}
    {envOf : MultiSend.Entry → Env} {store : Nat → Option Stored}
    {to value op : Nat} {data junk : MultiSend.Bytes} {self : Nat} {cons : List Consumption}
    (hreg : ∀ t s uw, reg t s = some uw → uw = multiSendUnwrapper)
    (h : authorize reg r (evNext envOf store) to value data op = some cons)
    (hb : data.length < 2 ^ 200) :
    ∃ es,
      ((adapter reg to data = none ∧ es = [⟨op, to, value, data⟩]) ∨
       (let tx := (data.drop 68).take (load data 36)
        let mem := word tx.length ++ tx ++ junk
        execLoop self mem (mload mem 0) (es.length + 1) 32 = some es)) ∧
      ∀ e ∈ es, Permitted r e ∧
        (store (resolve r e.to e.data) = none ∨
         ∃ c v cin l, store (resolve r e.to e.data) = some c ∧ Desc (build c.ns 0) v ∧
           content v = e.data ∧
           evaluateSpec (envOf e) (build c.ns 0) v (buildR c.rs 0) cin = some (.ok, l)) := by
  have hb' : data.length < 2 ^ 256 := Nat.lt_trans hb (Nat.pow_lt_pow_right (by decide) (by decide))
  -- the transactions `_authorize` checked, and each passed
  have key : ∀ (es : List MultiSend.Entry) (cons0 fin : List Consumption), Chain r (evNext envOf store) cons0 es fin →
      (∀ e ∈ es, e.data.length ≤ data.length) →
      ∀ e ∈ es, Permitted r e ∧
        (store (resolve r e.to e.data) = none ∨
         ∃ c v cin l, store (resolve r e.to e.data) = some c ∧ Desc (build c.ns 0) v ∧
           content v = e.data ∧
           evaluateSpec (envOf e) (build c.ns 0) v (buildR c.rs 0) cin = some (.ok, l)) := by
    intro es cons0 fin hch hlen
    induction hch with
    | nil => intro e he; simp at he
    | @cons c0 mid fin' e0 es0 hp _ ih =>
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · refine ⟨hp.1, ?_⟩
        have hl : e.data.length < 2 ^ 200 := Nat.lt_of_le_of_lt (hlen e (by simp)) hb
        rcases evNext_passed hp.2 hl with ⟨hn, -⟩ | ⟨c, v, l, hc, hd, hcv, hs, -⟩
        · exact .inl hn
        · exact .inr ⟨c, v, _, l, hc, hd, hcv, hs⟩
      · exact ih (fun x hx => hlen x (by simp [hx])) e he
  unfold authorize at h
  cases hc : checks reg to value data op with
  | none => rw [hc] at h; simp at h
  | some c =>
    rw [hc] at h
    have hlen := checks_len hc
    cases c with
    | single e =>
      simp only at h
      have hp := transaction_passed h
      have hch : Chain r (evNext envOf store) [] [e] cons := .cons hp (.nil _)
      refine ⟨[e], .inl ?_, key [e] [] cons hch hlen⟩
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
      refine ⟨es, .inr ?_, key es [] cons hch hlen⟩
      obtain ⟨_, uw, hu, _⟩ := checks_batch_adapter hc
      have := hreg _ _ _ hu
      subst this
      exact checks_exec hu hc hb'

end EndToEnd
