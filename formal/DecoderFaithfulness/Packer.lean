import DecoderFaithfulness.Integrity

/-!
# `Packer` lays out the tree the theorems are about

Transcribed from `contracts/evaluator-next/serialize/Packer.sol`
(`_layoutShapes`, `_packShapes`; branch `contracts-v3-next`, commit cad7518b).

The scanner reads, per shape entry, `childCount`, `childOffset` (children
are the `childCount` entries starting `childOffset` after it), `headWords`
and the flags `IS_INLINE` and `HAS_CAPTURED_DESCENDANT`. `Scanner.lean` walks the tree `build` instead.
This file proves they agree, for every shape array `Integrity` accepts:

* `packed_children`: the entries `childOffset` / `childCount` point to are
  exactly `kids` (the children `build` uses), in order;
* `packed_layout`: `headWords` and `IS_INLINE` are those of the subtree
  (`Sh.headWords`, `!Sh.dyn`), which define `Sh.inlineSize`, and
  `HAS_CAPTURED_DESCENDANT` is set exactly when a node strictly below is
  captured (`Sh.innerCap`).

The byte encoding of these fields is modeled in `ConditionPacking`.
-/

namespace DecoderFaithfulness.Scan
open DecoderFaithfulness

section
variable (ns : Array FNode)

/-! ## Children: `_packShapes` -/

/-- `nextChild` when `_packShapes` reaches entry `i`: one past the root, plus
    the children of every earlier entry. -/
def nextChild : Nat → Nat
  | 0 => 1
  | i + 1 => nextChild i + childCount ns i

/-- Entries `[nextChild i, nextChild i + childCount i)`: the block
    `childOffset = nextChild i - i` and `childCount` describe. -/
def packedKids (i : Nat) : List Nat := List.range' (nextChild ns i) (childCount ns i)

/-- Nodes after the root whose parent is below `i`. -/
def below (i : Nat) : List Nat :=
  (List.range ns.size).filter (fun j => decide (1 ≤ j ∧ par ns j < i))

theorem filter_or_length (l : List Nat) (p q : Nat → Bool) (h : ∀ x, ¬(p x ∧ q x)) :
    (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hp : p x <;> by_cases hq : q x
    · exact absurd ⟨hp, hq⟩ (h x)
    · simp [List.filter_cons, hp, hq, ih]; omega
    · simp [List.filter_cons, hp, hq, ih]; omega
    · simp [List.filter_cons, hp, hq, ih]

theorem nextChild_eq (i : Nat) : nextChild ns i = 1 + (below ns i).length := by
  induction i with
  | zero => simp [nextChild, below]
  | succ i ih =>
    simp only [nextChild, ih, childCount, below]
    have : (List.range ns.size).filter (fun j => decide (1 ≤ j ∧ par ns j < i + 1)) =
        (List.range ns.size).filter (fun j => decide (1 ≤ j ∧ par ns j < i) ||
          decide (1 ≤ j ∧ par ns j = i)) := by
      apply List.filter_congr; intro j _; simp only [Bool.decide_and, Bool.decide_or]
      by_cases h1 : 1 ≤ j <;> by_cases h2 : par ns j < i <;> by_cases h3 : par ns j = i <;>
        simp [h1, h2, h3] <;> omega
    rw [this, filter_or_length]
    · omega
    · intro x; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; intro h1 h2; omega

/-- Nodes `1 ≤ j < n` satisfying `P`. -/
def cnt (P : Nat → Bool) (n : Nat) : Nat :=
  ((List.range n).filter (fun j => decide (1 ≤ j) && P j)).length

theorem cnt_le (P : Nat → Bool) (n : Nat) : cnt P n ≤ n - 1 := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have hc : cnt P (n + 1) ≤ cnt P n + (if 1 ≤ n then 1 else 0) := by
      simp only [cnt, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil]
      by_cases h1 : 1 ≤ n
      · split <;> simp [h1]
      · have : ¬(decide (1 ≤ n) && P n) = true := by simp [h1]
        simp [this, h1]
    split at hc <;> omega

/-- A downward-closed `P` on `[1, n)` holds exactly on `[1, cnt P n]`. -/
theorem prefix_iff (P : Nat → Bool) (n : Nat)
    (hP : ∀ j j', 1 ≤ j' → j' ≤ j → j < n → P j = true → P j' = true) :
    ∀ j, 1 ≤ j → j < n → (P j = true ↔ j ≤ cnt P n) := by
  induction n with
  | zero => intro j _ h; omega
  | succ n ih =>
    have ih' := ih (fun j j' h1 h2 h3 h4 => hP j j' h1 h2 (by omega) h4)
    have hc : cnt P (n + 1) = cnt P n + (if decide (1 ≤ n) && P n then 1 else 0) := by
      simp only [cnt, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil]
      split <;> simp
    intro j h1 hj
    have hle := cnt_le P n
    by_cases hn : (decide (1 ≤ n) && P n) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
      rw [hc, if_pos (by simp [hn])]
      -- everything up to `n` holds, so `cnt P n = n - 1`
      have hall : cnt P n = n - 1 := by
        have h := ih' (n - 1)
        by_cases hn1 : 1 ≤ n - 1
        · have := (h hn1 (by omega)).mp (hP n (n - 1) hn1 (by omega) (by omega) hn.2); omega
        · omega
      constructor
      · intro _; omega
      · intro _; exact hP n j h1 (by omega) (by omega) hn.2
    · rw [hc, if_neg hn]
      by_cases hjn : j < n
      · exact ih' j h1 hjn
      · have : j = n := by omega
        subst this
        constructor
        · intro h; exact absurd (by simp [h1, h]) hn
        · intro h; omega

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_sorted : (l1 l2 : List Nat) → l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
    (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hm => absurd ((hm y).mpr (by simp)) (by simp)
  | x :: _, [], _, _, hm => absurd ((hm x).mp (by simp)) (by simp)
  | x :: xs, y :: ys, h1, h2, hm => by
    rw [List.pairwise_cons] at h1 h2
    have hxy : x = y := by
      have hx := (hm x).mp (by simp)
      have hy := (hm y).mpr (by simp)
      simp only [List.mem_cons] at hx hy
      rcases hx with hx | hx
      · exact hx
      rcases hy with hy | hy
      · exact hy.symm
      have := h1.1 y hy; have := h2.1 x hx; omega
    subst hxy
    congr 1
    apply eq_of_sorted xs ys h1.2 h2.2
    intro z
    constructor
    · intro hz
      have := (hm z).mp (by simp [hz])
      simp only [List.mem_cons] at this
      rcases this with e | e
      · have := h1.1 z hz; omega
      · exact e
    · intro hz
      have := (hm z).mpr (by simp [hz])
      simp only [List.mem_cons] at this
      rcases this with e | e
      · have := h2.1 z hz; omega
      · exact e

theorem par_mono (hb : bfsOK ns) {j j' : Nat} (hj : 1 ≤ j') (hjj : j' ≤ j) (hn : j < ns.size) :
    par ns j' ≤ par ns j := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases e : j' = k + 1
    · subst e; exact Nat.le_refl _
    · have h := (hb (k + 1) (by omega) hn).2
      rcases h with h | h
      · omega
      · exact Nat.le_trans (ih (by omega) (by omega)) (by simpa using h)

/-- **Children.** Under `Integrity`'s breadth-first order, the block
    `_packShapes` records for entry `i` holds exactly its children. -/
theorem packed_children (hb : bfsOK ns) (i : Nat) : packedKids ns i = kids ns i := by
  -- `par j < c` is downward closed on `[1, n)`
  have hdc : ∀ c, ∀ j j', 1 ≤ j' → j' ≤ j → j < ns.size →
      decide (par ns j < c) = true → decide (par ns j' < c) = true := by
    intro c j j' h1 h2 h3 h4
    simp only [decide_eq_true_eq] at h4 ⊢
    exact Nat.lt_of_le_of_lt (par_mono ns hb h1 h2 h3) h4
  have hlt := fun c => prefix_iff (fun j => decide (par ns j < c)) ns.size (hdc c)
  have hbelow : ∀ c, (below ns c).length = cnt (fun j => decide (par ns j < c)) ns.size := by
    intro c; simp only [below, cnt, Bool.decide_and]
  have hcc : childCount ns i = cnt (fun j => decide (par ns j < i + 1)) ns.size -
      cnt (fun j => decide (par ns j < i)) ns.size := by
    have := nextChild_eq ns (i + 1)
    simp only [nextChild, nextChild_eq ns i] at this
    rw [← hbelow, ← hbelow]; omega
  apply eq_of_sorted
  · exact List.pairwise_lt_range'
  · exact List.pairwise_lt_range.filter _
  intro j
  rw [packedKids, List.mem_range'_1, mem_kids, nextChild_eq, hbelow]
  have hle := cnt_le (fun j => decide (par ns j < i + 1)) ns.size
  have hmono : cnt (fun j => decide (par ns j < i)) ns.size ≤
      cnt (fun j => decide (par ns j < i + 1)) ns.size := by
    have := hcc; have := nextChild_eq ns (i + 1)
    simp only [nextChild, nextChild_eq ns i] at this
    rw [← hbelow, ← hbelow]; omega
  constructor
  · intro ⟨h1, h2⟩
    have hjn : j < ns.size := by omega
    have hj1 : 1 ≤ j := by omega
    have a := (hlt (i + 1) j hj1 hjn).mpr (by omega)
    have b : ¬(par ns j < i) := fun h => by
      have := (hlt i j hj1 hjn).mp (by simpa using h); omega
    simp only [decide_eq_true_eq] at a
    refine ⟨hjn, ?_, by omega⟩
    have := (hb j hj1 hjn).1; omega
  · intro ⟨hjn, hij, hpj⟩
    have hj1 : 1 ≤ j := by omega
    have a := (hlt (i + 1) j hj1 hjn).mp (by simp; omega)
    have b : ¬ j ≤ cnt (fun j => decide (par ns j < i)) ns.size := fun h => by
      have := (hlt i j hj1 hjn).mpr h; simp at this; omega
    omega

/-! ## Layout: `_layoutShapes` -/

/-- A `ShapeLayout` entry. -/
structure Lay where
  childCount : Nat
  headWords : Nat
  isDynamic : Bool
  inner : Bool

def Lay.zero : Lay := ⟨0, 0, false, false⟩

/-- The loop body's first part, on entry `k` with what its children added:
    `Buffer` / `Array` are dynamic; every shape but a `Tuple` has one head
    word. -/
def own (k : Nat) (p : Lay) : Lay :=
  ⟨p.childCount, if enc' ns k ≠ .tuple then 1 else p.headWords,
    if enc' ns k = .buffer ∨ enc' ns k = .array then true else p.isDynamic, p.inner⟩

/-- `HAS_CAPTURED_DESCENDANT`, on the tree: some node strictly below is
    captured. -/
def Sh.innerCap (cap : Nat → Bool) : Sh → Bool
  | .word _ => false
  | .buffer _ _ ks | .tuple _ ks => (idsAll ks).any cap
  | .array _ e => e.ids.any cap

variable (cap : Nat → Bool)

/-- One iteration of `_layoutShapes`'s loop, on node `i`: finish the node
    itself, then add it to its parent (`++childCount`, its slot in the
    parent's head, `isDynamic`, `hasCapturedDescendant`). `cap` is the
    `captured` array. -/
def layStep (L : Nat → Lay) (i : Nat) : Nat → Lay :=
  let node := own ns i (L i)
  let L1 : Nat → Lay := fun k => if k = i then node else L k
  if i = 0 then L1 else
  fun k =>
    if k = par ns i then
      ⟨(L1 k).childCount + 1,
        (L1 k).headWords + (if node.isDynamic then 1 else node.headWords),
        (L1 k).isDynamic || node.isDynamic,
        (L1 k).inner || (cap i || node.inner)⟩
    else L1 k

/-- The loop, from the last node down to `m` (`for (i = n; i > 0;) { --i … }`). -/
def runFrom (m : Nat) : Nat → Lay :=
  if m < ns.size then layStep ns cap (runFrom (m + 1)) m else fun _ => Lay.zero
termination_by ns.size - m

/-- What `_layoutShapes` returns. -/
def layouts : Nat → Lay := runFrom ns cap 0

def contrib (c : Nat) : Nat := if (build ns c).dyn then 1 else (build ns c).headWords

/-- Children of `k` processed once the loop has reached `m`. -/
def doneKids (m k : Nat) : List Nat := (kids ns k).filter (fun c => decide (m ≤ c))

/-- What has accumulated in entry `k` once the loop has reached `m`. -/
def part (m k : Nat) : Lay :=
  ⟨(doneKids ns m k).length, ((doneKids ns m k).map (contrib ns)).sum,
    (doneKids ns m k).any (fun c => (build ns c).dyn),
    (doneKids ns m k).any (fun c => (build ns c).ids.any cap)⟩

def state (m k : Nat) : Lay := if m ≤ k ∧ k < ns.size then own ns k (part ns cap m k) else part ns cap m k

theorem doneKids_all (k m : Nat) (hm : m ≤ k + 1) : doneKids ns m k = kids ns k := by
  unfold doneKids
  rw [List.filter_eq_self]
  intro c hc
  have := (mem_kids ns).mp hc
  simp; omega

theorem doneKids_out {k m : Nat} (hk : ns.size ≤ m) : doneKids ns m k = [] := by
  unfold doneKids
  rw [List.filter_eq_nil_iff]
  intro c hc
  have := (mem_kids ns).mp hc
  simp; omega

theorem part_self (k m : Nat) (hm : m ≤ k + 1) : part ns cap m k = part ns cap 0 k := by
  unfold part; rw [doneKids_all ns k m hm, doneKids_all ns k 0 (by omega)]

theorem kids_sorted (k : Nat) : (kids ns k).Pairwise (· < ·) := by
  unfold kids; exact List.pairwise_lt_range.filter _

/-- Moving the loop down past `m` adds `m` to its parent's children, and
    nothing else. -/
theorem doneKids_step (hb : bfsOK ns) (m k : Nat) (hm : m < ns.size) :
    doneKids ns m k =
      if 1 ≤ m ∧ par ns m = k then m :: doneKids ns (m + 1) k else doneKids ns (m + 1) k := by
  unfold doneKids
  split
  · next h =>
    have hmk : m ∈ kids ns k := (mem_kids ns).mpr ⟨hm, by have := (hb m h.1 hm).1; omega, h.2⟩
    have : ∀ l : List Nat, l.Pairwise (· < ·) → m ∈ l →
        l.filter (fun c => decide (m ≤ c)) = m :: l.filter (fun c => decide (m + 1 ≤ c)) := by
      intro l hl hml
      induction l with
      | nil => simp at hml
      | cons x l ih =>
        rw [List.pairwise_cons] at hl
        simp only [List.mem_cons] at hml
        rcases hml with e | e
        · subst e
          have h1 : decide (m ≤ m) = true := by simp
          have h2 : decide (m + 1 ≤ m) = false := by simp
          rw [List.filter_cons, List.filter_cons, h1, h2]
          simp only [ite_true, Bool.false_eq_true, ite_false]
          congr 1
          apply List.filter_congr
          intro c hc; have := hl.1 c hc; simp; omega
        · have hx := hl.1 m e
          simp only [List.filter_cons, show ¬(m ≤ x) by omega, show ¬(m + 1 ≤ x) by omega,
            decide_false, Bool.false_eq_true, ite_false]
          exact ih hl.2 e
    exact this (kids ns k) (kids_sorted ns k) hmk
  · next h =>
    apply List.filter_congr
    intro c hc
    have := (mem_kids ns).mp hc
    by_cases e : c = m
    · subst e; exfalso; apply h; exact ⟨by omega, this.2.2⟩
    · simp; omega

theorem part_step (hb : bfsOK ns) (m k : Nat) (hm : m < ns.size) :
    part ns cap m k =
      if 1 ≤ m ∧ par ns m = k then
        ⟨(part ns cap (m + 1) k).childCount + 1,
          (part ns cap (m + 1) k).headWords + contrib ns m,
          (part ns cap (m + 1) k).isDynamic || (build ns m).dyn,
          (part ns cap (m + 1) k).inner || (build ns m).ids.any cap⟩
      else part ns cap (m + 1) k := by
  unfold part
  rw [doneKids_step ns hb m k hm]
  split
  · simp only [List.length_cons, List.map_cons, List.sum_cons, List.any_cons, Lay.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · first | trivial | rfl
    · first | trivial | omega
    · first | trivial | exact Bool.or_comm _ _
    · first | trivial | exact Bool.or_comm _ _
  · rfl

/-- The node itself or one below: `captured[i] || node.hasCapturedDescendant`. -/
theorem anyCap_split (i : Nat) :
    (cap i || (build ns i).innerCap cap) = (build ns i).ids.any cap := by
  rw [build_eq]
  cases enc' ns i
  · simp [Sh.innerCap, Sh.ids]
  · simp [Sh.innerCap, Sh.ids]
  · simp only; split <;> simp [Sh.innerCap, Sh.ids]
  · simp [Sh.innerCap, Sh.ids]

/-- The finished entry of `k` is `build`'s layout of `k`. -/
theorem own_full (hok : shapesOK ns) (k : Nat) (hk : k < ns.size) :
    own ns k (part ns cap 0 k) = ⟨childCount ns k, (build ns k).headWords, (build ns k).dyn, (build ns k).innerCap cap⟩ := by
  have hall := doneKids_all ns k 0 (by omega)
  have hsum : ((kids ns k).map (contrib ns)).sum = sumHead ((kids ns k).map (build ns)) := by
    generalize kids ns k = l
    induction l with
    | nil => simp [sumHead]
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, sumHead, contrib, ih]
  have hany : (kids ns k).any (fun c => (build ns c).dyn) = anyDyn ((kids ns k).map (build ns)) := by
    generalize kids ns k = l
    induction l with
    | nil => simp [anyDyn]
    | cons c l ih => simp [anyDyn, ih]
  have hcap : (kids ns k).any (fun c => (build ns c).ids.any cap) =
      (idsAll ((kids ns k).map (build ns))).any cap := by
    generalize kids ns k = l
    induction l with
    | nil => simp [idsAll]
    | cons c l ih => simp only [List.any_cons, List.map_cons, idsAll, List.any_append, ih]
  have hn := hok.2.2 k hk
  simp only [nodeOK] at hn
  have hin : (build ns k).innerCap cap = (idsAll ((kids ns k).map (build ns))).any cap := by
    have hkl := kids_length ns hok.2.1 k
    rw [build_eq]
    cases he : enc' ns k
    · simp only [he, ne_eq, not_true_eq_false, false_or] at hn
      rw [hn.1] at hkl
      simp [Sh.innerCap, List.eq_nil_of_length_eq_zero hkl, idsAll]
    · simp [Sh.innerCap]
    · simp only [he] at hn
      simp only
      have h1 : childCount ns k = 1 := by simpa using hn.2.2.1
      rw [h1] at hkl
      obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hkl
      rw [hj]; simp [Sh.innerCap, idsAll]
    · simp [Sh.innerCap]
  have hhw : (build ns k).headWords =
      if enc' ns k = .tuple then sumHead ((kids ns k).map (build ns)) else 1 := by
    rw [build_eq]
    cases he : enc' ns k
    · simp [Sh.headWords]
    · simp [Sh.headWords]
    · simp only; split <;> simp [Sh.headWords]
    · simp [Sh.headWords]
  have hdyn : (build ns k).dyn = match enc' ns k with
      | .word => false
      | .tuple => anyDyn ((kids ns k).map (build ns))
      | _ => true := by
    rw [build_eq]
    cases he : enc' ns k
    · simp [Sh.dyn]
    · simp [Sh.dyn]
    · simp only; split <;> simp [Sh.dyn]
    · simp [Sh.dyn]
  unfold own part
  rw [hall, kids_length ns hok.2.1, hhw, hdyn, hin, ← hcap]
  cases he : enc' ns k
  · -- Word: no children
    simp only [he, ne_eq, not_true_eq_false, false_or] at hn
    have : kids ns k = [] := by
      have := kids_length ns hok.2.1 k; rw [hn.1] at this; exact List.eq_nil_of_length_eq_zero this
    simp [this]
  · simp
  · simp
  · simp [hsum, hany]

/-- How `state` moves when the loop goes down past `m`. -/
theorem state_step (hok : shapesOK ns) (m k : Nat) (hm : m < ns.size) :
    state ns cap m k =
      if 1 ≤ m ∧ par ns m = k then
        ⟨(state ns cap (m + 1) k).childCount + 1,
          (state ns cap (m + 1) k).headWords + contrib ns m,
          (state ns cap (m + 1) k).isDynamic || (build ns m).dyn,
          (state ns cap (m + 1) k).inner || (build ns m).ids.any cap⟩
      else if k = m then ⟨childCount ns m, (build ns m).headWords, (build ns m).dyn, (build ns m).innerCap cap⟩
      else state ns cap (m + 1) k := by
  have hb := hok.2.1
  unfold state
  rw [part_step ns cap hb m k hm]
  by_cases hp : 1 ≤ m ∧ par ns m = k
  · have : k < m := by have := (hb m hp.1 hm).1; omega
    simp only [hp, and_self, ite_true, show ¬(m ≤ k ∧ k < ns.size) by omega,
      show ¬(m + 1 ≤ k ∧ k < ns.size) by omega, ite_false]
  · simp only [hp, ite_false]
    by_cases hkm : k = m
    · subst hkm
      simp only [ite_true, Nat.le_refl, hm, and_self, show ¬(k + 1 ≤ k ∧ k < ns.size) by omega]
      rw [part_self ns cap k (k + 1) (by omega)]
      exact own_full ns cap hok k hm
    · simp only [hkm, ite_false]
      by_cases h1 : m ≤ k ∧ k < ns.size
      · simp only [h1, ite_true, show m + 1 ≤ k ∧ k < ns.size by omega]
      · simp only [h1, ite_false, show ¬(m + 1 ≤ k ∧ k < ns.size) by omega]

/-- The loop invariant: once the loop has reached `m`, entry `k` holds
    `state m k`. -/
theorem runFrom_state (hok : shapesOK ns) (m : Nat) : ∀ k, runFrom ns cap m k = state ns cap m k := by
  intro k
  rw [runFrom]
  split
  · next hlt =>
    have hL : runFrom ns cap (m + 1) = state ns cap (m + 1) := funext (runFrom_state hok (m + 1))
    have hnode : own ns m (state ns cap (m + 1) m) =
        ⟨childCount ns m, (build ns m).headWords, (build ns m).dyn, (build ns m).innerCap cap⟩ := by
      have : state ns cap (m + 1) m = part ns cap 0 m := by
        unfold state
        rw [if_neg (by omega), part_self ns cap m (m + 1) (by omega)]
      rw [this]; exact own_full ns cap hok m hlt
    have hb := hok.2.1
    simp only [layStep, hL, hnode]
    rw [state_step ns cap hok m k hlt]
    by_cases h0 : m = 0
    · subst h0
      simp only [ite_true, show ¬(1 ≤ 0) by omega, false_and, ite_false]
    · have hpm : par ns m < m := (hb m (by omega) hlt).1
      simp only [h0, ite_false, show 1 ≤ m by omega, true_and]
      by_cases hp : k = par ns m
      · subst hp
        simp only [ite_true, show ¬(par ns m = m) by omega, ite_false, contrib, anyCap_split]
      · simp only [hp, ite_false, show ¬(par ns m = k) from fun e => hp e.symm]
  · next hge =>
    unfold state part
    rw [doneKids_out ns (by omega)]
    simp [Lay.zero, show ¬(m ≤ k ∧ k < ns.size) by omega]
termination_by ns.size - m

/-- **Layout.** For every shape array `Integrity` accepts, `_layoutShapes`
    gives each entry its number of children, the `headWords` and `IS_INLINE`
    (`!isDynamic`) of its subtree, and whether a node below is captured. -/
theorem packed_layout (hok : shapesOK ns) (k : Nat) (hk : k < ns.size) :
    layouts ns cap k = ⟨childCount ns k, (build ns k).headWords, (build ns k).dyn, (build ns k).innerCap cap⟩ := by
  unfold layouts
  rw [runFrom_state ns cap hok 0 k]
  unfold state
  simp only [Nat.zero_le, hk, and_self, ite_true]
  exact own_full ns cap hok k hk

end

end DecoderFaithfulness.Scan
