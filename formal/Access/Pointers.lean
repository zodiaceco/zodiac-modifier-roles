import Access.Owner

/-!
# Scopes read what the owner stored

`allowTarget`, `allowFunction` and `allowFunctionGlobally` store the
condition buffer with `ExtCode.write` and put its pointer, with the
options, in the `scopeConfig` word; the evaluator reads the buffer back
from the pointer (`Evaluator._extcodecopy`).

- `allow_reads`: after such a step the scope word is `options << 160 |
  ptrOf buf`, and the pointer reads `buf`, unless another buffer with the
  same pointer address was there first.
- `reads_persist`: what a pointer reads never changes afterwards, through
  any steps (code is never changed once there: `code_stable`).
- `ptrInv_steps`: `PtrInv` (code at pointer addresses is pointer code)
  holds through every step.

Together with `owner_needed` (only the owner changes a scope word): the
buffer the evaluator reads for a scope is the one the owner last stored for
it, or a pointer-address collision.
-/

namespace Access
open MultiSend EndToEnd

/-- The scope entry a setter writes: role, key, buffer, options. -/
def Call.stores : Call → Option (Nat × Nat × Bytes × Nat)
  | .allowTarget r t buf opt => some (r, targetKey t, buf, opt)
  | .allowFunction r t sel buf opt => some (r, fnKey t sel, buf, opt)
  | .allowFunctionGlobally r sel buf => some (r, globalKey sel, buf, 0)
  | _ => none

theorem addrOf_lt (h : Bytes) : addrOf h < 2 ^ 160 := Nat.mod_lt _ (by decide)

/-- The scope word splits back into the options and the pointer. -/
theorem scope_word (opt p : Nat) (hp : p < 2 ^ 160) :
    (opt * 2 ^ 160 + p) % 2 ^ 160 = p ∧ (opt * 2 ^ 160 + p) / 2 ^ 160 = opt := by
  constructor <;> omega

theorem storeScope_spec {K : Bytes → Bytes} {code code' : Nat → Bytes} {buf : Bytes} {opt sc : Nat}
    (hb : buf.length + 1 < 2 ^ 32) (hI : PtrInv K code) (h : storeScope K code buf opt = some (code', sc)) :
    sc = opt * 2 ^ 160 + ptrOf K buf ∧ PtrInv K code' ∧
      (readPtr code' (ptrOf K buf) = some buf ∨
        ∃ b', b' ≠ buf ∧ ptrOf K b' = ptrOf K buf ∧ readPtr code' (ptrOf K buf) = some b') := by
  obtain ⟨⟨c2, p⟩, hw, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, -, hI', hr⟩ := extWrite_read hb hI hw
  exact ⟨rfl, hI', hr⟩

/-- **Write, then read, through the setters.** After the owner's
    `allowTarget` / `allowFunction` / `allowFunctionGlobally` of `buf`
    with options `opt` for role `r` and key `k`, on code satisfying
    `PtrInv`: the scope word is `opt << 160 | ptrOf buf`, and that pointer
    reads `buf`, or a different buffer with the same pointer address. -/
theorem allow_reads {X : Ext} {env : Env} {c : Call} {w w' : World} {r k : Nat} {buf : Bytes} {opt : Nat}
    (h : One X env (.owner c) w w') (hs : c.stores = some (r, k, buf, opt)) (hI : PtrInv X.K w.code) :
    w'.s.scope r k = opt * 2 ^ 160 + ptrOf X.K buf ∧ PtrInv X.K w'.code ∧
      (readPtr w'.code (ptrOf X.K buf) = some buf ∨
        ∃ b', b' ≠ buf ∧ ptrOf X.K b' = ptrOf X.K buf ∧ readPtr w'.code (ptrOf X.K buf) = some b') := by
  obtain ⟨hv, -, h⟩ := h
  unfold ownerStep at h
  split at h; · simp at h
  obtain ⟨⟨s', code'⟩, hset, rfl⟩ := Option.map_eq_some_iff.1 h
  cases c <;> simp only [Call.stores, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hs
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    simp only [setter] at hset
    split at hset; · simp at hset
    obtain ⟨⟨c2, sc⟩, hst, he⟩ := Option.map_eq_some_iff.1 hset
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨e, hI', hr⟩ := storeScope_spec hv.2.2.1 hI hst
    exact ⟨by simp [upd2, e], hI', hr⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    simp only [setter] at hset
    split at hset; · simp at hset
    obtain ⟨⟨c2, sc⟩, hst, he⟩ := Option.map_eq_some_iff.1 hset
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨e, hI', hr⟩ := storeScope_spec hv.2.2.2.1 hI hst
    exact ⟨by simp [upd2, e], hI', hr⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    simp only [setter] at hset
    obtain ⟨⟨c2, sc⟩, hst, he⟩ := Option.map_eq_some_iff.1 hset
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨e, hI', hr⟩ := storeScope_spec hv.2.2 hI hst
    exact ⟨by simp [upd2, e], hI', hr⟩

/-- **What a pointer reads never changes**, through any steps. -/
theorem reads_persist {X : Ext} {env : Env} {ls : List Label} {w w' : World} (h : Steps X env ls w w')
    {p : Nat} {b : Bytes} (hr : readPtr w.code p = some b) : readPtr w'.code p = some b := by
  have hne : w.code p ≠ [] := by
    intro e; simp [readPtr, e] at hr
  unfold readPtr at hr ⊢
  rw [code_stable h p hne]; exact hr

theorem setter_ptrInv {X : Ext} {env : Env} {s s' : Store} {code code' : Nat → Bytes} {c : Call}
    (hv : c.Valid) (hI : PtrInv X.K code) (h : setter X env s code c = some (s', code')) :
    PtrInv X.K code' := by
  have hw : ∀ {buf : Bytes} {opt : Nat} {code'' : Nat → Bytes} {sc : Nat}, buf.length + 1 < 2 ^ 32 →
      storeScope X.K code buf opt = some (code'', sc) → PtrInv X.K code'' :=
    fun hb hs => (storeScope_spec hb hI hs).2.1
  cases c <;> simp only [setter] at h
  case allowTarget r t buf opt =>
    split at h; · simp at h
    obtain ⟨⟨c2, sc⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.2]; exact hw hv.2.2.1 hs
  case allowFunction r t sel buf opt =>
    split at h; · simp at h
    obtain ⟨⟨c2, sc⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.2]; exact hw hv.2.2.2.1 hs
  case allowFunctionGlobally r sel buf =>
    obtain ⟨⟨c2, sc⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.2]; exact hw hv.2.2 hs
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hI)
    | (obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 h; simp only [Prod.mk.injEq] at he; rw [← he.2]; exact hI)
    | (split at h
       · simp at h
       · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hI)
    | (split at h <;> (try split at h) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
        rw [← h.2] <;> exact hI)

theorem one_ptrInv {X : Ext} {env : Env} {l : Label} {w w' : World} (h : One X env l w w')
    (hI : PtrInv X.K w.code) : PtrInv X.K w'.code := by
  cases l with
  | owner c =>
    obtain ⟨hv, -, h⟩ := h
    unfold ownerStep at h
    split at h; · simp at h
    obtain ⟨⟨s', code'⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact setter_ptrInv hv hI hs
  | setUp =>
    obtain ⟨-, o, a, t, e, h⟩ := h
    unfold setUpStep at h
    split at h; · simp at h
    split at h; · simp at h
    split at h; · simp at h
    simp only [Option.some.injEq] at h; rw [← h]; exact hI
  | _ => rw [(nonOwner_one h rfl).2.1]; exact hI

/-- `PtrInv` holds through every step. -/
theorem ptrInv_steps {X : Ext} {env : Env} :
    ∀ {ls : List Label} {w w' : World}, Steps X env ls w w' → PtrInv X.K w.code → PtrInv X.K w'.code
  | [], _, _, .nil _, h => h
  | _ :: _, _, _, .cons h1 hs, h => ptrInv_steps hs (one_ptrInv h1 h)

end Access
