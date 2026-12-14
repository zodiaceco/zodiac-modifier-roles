import MultiSend.Agree

/-!
# What Core checks for a call, batches included

`checks` transcribes the dispatch at the top of `Authorization._authorize`
(`contracts/core/Authorization.sol`, `contracts-v3-next` at `cad7518b`): which
transactions Core hands to `_transaction`, each with the calldata it is
checked on. `_transaction` itself (scope, options, the evaluator) is not
part of this library; `EndToEnd.Authorize` composes the two.

```solidity
address adapter = data.length >= 4
    ? unwrappers[_key(to, bytes4(data))]
    : address(0);
if (adapter == address(0)) return _transaction(..., data, ..., Transaction(to, value, operation));
try ITransactionUnwrapper(adapter).unwrap(to, value, data, operation)
returns (UnwrappedTransaction[] memory unwrapped) {
    if (unwrapped.length == 0) revert MalformedMultiEntrypoint();
    for (...) _transaction(..., data[entry.dataLocation : entry.dataLocation + entry.dataSize], ...);
} catch { revert MalformedMultiEntrypoint(); }
```

Deviations, each checked by reading the code:
- The registry `unwrappers[_key(to, selector)]` is a function `reg` from
  target and selector to an unwrapper (`none`: `address(0)`). An unwrapper is
  a function of `(to, value, data, operation)`, `none` when it reverts. Both
  a revert of the unwrapper and an empty result revert `_authorize`.
- `data[a : a + b]` reverts unless `a + b ≤ data.length` (the addition is
  checked; with `data.length < 2^256`, `a + b ≤ data.length` rules out its
  overflow).
- The checks of the transactions run in order and each can revert; that is
  `EndToEnd.Authorize`'s part. Here `checks` returns the list they run on.

The adapter is looked up only when `data` has a full selector, and an empty
unwrap result reverts.
-/

namespace MultiSend

/-- `bytes4(data)` as a number (zero-padded, as Solidity converts). -/
def selector (data : Bytes) : Nat := wordVal ((data ++ zeros 4).take 4)

/-- An unwrapper: `unwrap(to, value, data, operation)`, `none` if it reverts. -/
abbrev Unwrapper := Nat → Nat → Bytes → Nat → Option (List Unwrapped)

/-- `MultiSendUnwrapper` (it ignores `to`). -/
def multiSendUnwrapper : Unwrapper := fun _ value data op => unwrap data value op

/-- What `_authorize` checks: the call itself, or the transactions of a
    batch. -/
inductive Checked where
  | single (e : Entry)
  | batch (es : List Entry)
  deriving DecidableEq, Repr

/-- `data[u.dataLocation : u.dataLocation + u.dataSize]`, with the fields of `u`. -/
def slice (data : Bytes) (u : Unwrapped) : Option Entry :=
  if u.loc + u.size ≤ data.length then some (u.view data) else none

/-- The adapter `_authorize` looks up. -/
def adapter (reg : Nat → Nat → Option Unwrapper) (to : Nat) (data : Bytes) : Option Unwrapper :=
  if 4 ≤ data.length then reg to (selector data) else none

/-- The dispatch of `_authorize`: `none` when it reverts before any check. -/
def checks (reg : Nat → Nat → Option Unwrapper) (to value : Nat) (data : Bytes) (op : Nat) :
    Option Checked :=
  match adapter reg to data with
  | none => some (.single ⟨op, to, value, data⟩)
  | some uw =>
    match uw to value data op with
    | none => none
    | some [] => none
    | some us => (us.mapM (slice data)).map .batch

/-! ## Calldata without a selector is never unwrapped -/

/-- Calldata shorter than four bytes is checked as one call, whatever the
    registry holds. -/
theorem checks_short (reg : Nat → Nat → Option Unwrapper) (to value op : Nat) (data : Bytes)
    (h : data.length < 4) :
    checks reg to value data op = some (.single ⟨op, to, value, data⟩) := by
  simp [checks, adapter, show ¬ 4 ≤ data.length by omega]

/-- An unwrapper is consulted only for its exact target and selector, on
    calldata with a full selector. -/
theorem checks_batch_adapter {reg : Nat → Nat → Option Unwrapper} {to value op : Nat} {data : Bytes}
    {es : List Entry} (h : checks reg to value data op = some (.batch es)) :
    4 ≤ data.length ∧ ∃ uw, reg to (selector data) = some uw ∧ es ≠ [] := by
  unfold checks at h
  cases ha : adapter reg to data with
  | none => rw [ha] at h; simp at h
  | some uw =>
    rw [ha] at h
    simp only at h
    unfold adapter at ha
    by_cases h4 : 4 ≤ data.length
    · rw [ite_eq_left h4] at ha
      refine ⟨h4, uw, ha, ?_⟩
      cases hr : uw to value data op with
      | none => rw [hr] at h; simp at h
      | some us =>
        cases us with
        | nil => rw [hr] at h; simp at h
        | cons u us =>
          rw [hr] at h
          simp only [List.mapM_cons] at h
          cases hu : slice data u with
          | none => rw [hu] at h; simp at h
          | some e =>
            cases hm : us.mapM (slice data) with
            | none => rw [hu, hm] at h; simp at h
            | some es' => rw [hu, hm] at h; simp at h; subst h; simp
    · rw [ite_eq_right h4] at ha; simp at ha

/-! ## With the MultiSend unwrapper -/

theorem mapM_slice (data : Bytes) :
    ∀ us : List Unwrapped, (∀ u ∈ us, u.loc + u.size ≤ data.length) →
      us.mapM (slice data) = some (us.map (Unwrapped.view data))
  | [], _ => rfl
  | u :: us, h => by
    simp only [List.mapM_cons, List.map_cons]
    rw [show slice data u = some (u.view data) by
      simp [slice, h u (by simp)]]
    rw [mapM_slice data us (fun v hv => h v (by simp [hv]))]
    rfl

theorem mapM_slice_inv (data : Bytes) :
    ∀ (us : List Unwrapped) (es : List Entry), us.mapM (slice data) = some es →
      es = us.map (Unwrapped.view data)
  | [], es, h => by simp at h; simp [h]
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
        unfold slice at hu
        split at hu
        · simp at hu; subst hu
          rw [mapM_slice_inv data us es' hm]
          rfl
        · simp at hu

/-- **Core checks exactly what MultiSend executes.** If `_authorize` reaches
    the checks of a batch through `MultiSendUnwrapper`, the transactions it
    checks, each with its calldata slice, are exactly the transactions
    MultiSend executes when the Safe delegatecalls it with the same calldata,
    in order. -/
theorem checks_exec {reg : Nat → Nat → Option Unwrapper} {to value op : Nat} {data junk : Bytes} {self : Nat}
    {es : List Entry} (hreg : reg to (selector data) = some multiSendUnwrapper)
    (h : checks reg to value data op = some (.batch es)) (hb : data.length < 2 ^ 256) :
    let tx := (data.drop 68).take (load data 36)
    let mem := word tx.length ++ tx ++ junk
    execLoop self mem (mload mem 0) (es.length + 1) 32 = some es := by
  intro tx mem
  obtain ⟨h4, _, _, _⟩ := checks_batch_adapter h
  unfold checks adapter at h
  rw [ite_eq_left h4, hreg] at h
  simp only [multiSendUnwrapper] at h
  cases hu : unwrap data value op with
  | none => rw [hu] at h; simp at h
  | some us =>
    have hm : us.mapM (slice data) = some es := by
      cases us with
      | nil => rw [hu] at h; simp at h
      | cons u us =>
        rw [hu] at h
        simp only at h
        cases hm : (u :: us).mapM (slice data) with
        | none => rw [hm] at h; simp at h
        | some es' => rw [hm] at h; simp at h; rw [h]
    rw [mapM_slice_inv data us es hm, List.length_map]
    exact unwrap_exec self data junk value op us hu hb

/-- **Core's checks never reject what the unwrapper accepts.** When
    `MultiSendUnwrapper` accepts, `_authorize` checks every unwrapped entry:
    the new empty-result check and the calldata slices never revert. -/
theorem checks_total {reg : Nat → Nat → Option Unwrapper} {to value op : Nat} {data : Bytes}
    {us : List Unwrapped} (hreg : reg to (selector data) = some multiSendUnwrapper)
    (h : unwrap data value op = some us) :
    checks reg to value data op = some (.batch (us.map (Unwrapped.view data))) := by
  obtain ⟨_, _, _, _, hsize, hne, _, hb, _⟩ := unwrap_parse data value op us h
  have h4 : 4 ≤ data.length := by omega
  unfold checks adapter
  rw [ite_eq_left h4, hreg]
  simp only [multiSendUnwrapper]
  rw [h]
  cases us with
  | nil => exact absurd rfl hne
  | cons u us => show Option.map _ _ = _; rw [mapM_slice data _ hb]; rfl

end MultiSend
