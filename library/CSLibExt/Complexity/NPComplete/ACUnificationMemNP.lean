/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ACUnificationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ACMatchingMemNP
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Sort

/-!
# AC-UNIFICATION belongs to NP

The certificate consists of a table of numbered values and an annotated parse of the two terms.
The table describes a value by the index of its head symbol and a list: under a free symbol, the
numbers of its arguments; under an AC symbol, the multiplicities, in binary, of the smaller
numbers among its flattened arguments. A head index that names no symbol describes a variable.
The parse gives every subterm the number of its value, and all occurrences of a variable the same
number.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ACUnification

open FirstOrder FirstOrder.Language
open UnificationForFinitelyPresentedAlgebras (lang tokens)
open ACMatching (ACEquiv Word Pattern tok_func arity child_lt sym forest root_mem forest_length
  children tok_var)

private abbrev Input := ACUnificationInstance
-- A head index with argument numbers or, under an AC head, multiplicities.
private abbrev Value := ℕ × List ℕ
-- The word of a subterm and the number of its value. A row adds the entries of the immediate
-- children.
private abbrev Entry := Word × ℕ
private abbrev Row := Entry × List Entry
private abbrev Cert := List Value × List Row
private abbrev Tm (ar : List ℕ) := (lang ar).Term ℕ

variable {ar ac : List ℕ} {β : Type} {n : ℕ}

private def value (D : List Value) (k : ℕ) : Value := D.getD k (0, [])

-- The multiplicity of the number `q` in the value `k`, flattened at the head `h`.
private def mult (D : List Value) (h k q : ℕ) : ℕ :=
  if (value D k).1 = h then (value D k).2.getD q 0 else if k = q then 1 else 0

-- The value `k` is built from smaller numbers, and it is no empty product.
private def Below (ac : List ℕ) (D : List Value) (k : ℕ) : Prop :=
  if (value D k).1 ∈ ac then (value D k).2.length ≤ k ∧ ∃ a ∈ (value D k).2, a ≠ 0
  else ∀ a ∈ (value D k).2, a < k

-- The value `k` has the arguments `ks`; under an AC head, their multiplicities add up.
private def Node (ar ac : List ℕ) (D : List Value) (k : ℕ) (ks : List ℕ) : Prop :=
  ar[(value D k).1]? = some ks.length ∧
    if (value D k).1 ∈ ac then ∀ q < D.length, mult D (value D k).1 k q =
      mult D (value D k).1 (ks.getD 0 0) q + mult D (value D k).1 (ks.getD 1 0) q
    else (value D k).2 = ks

private def Local (i : Input) (c : Cert) (r : Row) : Prop :=
  r.1.2 < c.1.length ∧
    ((∃ p ∈ r.1.1, r.1.1 = [(0, p.2)] ∧ p.2 < i.2.2.1) ∨
      (r.1.1 = (1, (value c.1 r.1.2).1) :: r.2.flatMap Prod.fst ∧
        (∀ e ∈ r.2, e ∈ c.2.map Prod.fst) ∧ Node i.1 i.2.1 c.1 r.1.2 (r.2.map Prod.snd)))

private def Valid (i : Input) (c : Cert) : Prop :=
  (∀ k ∈ i.2.1, i.1[k]? = some 2) ∧ (∀ k < c.1.length, Below i.2.1 c.1 k) ∧
    (∀ r ∈ c.2, Local i c r) ∧
    (∀ a ∈ c.2, ∀ b ∈ c.2, ∀ p ∈ a.1.1, a.1.1 = [(0, p.2)] → a.1.1 = b.1.1 → a.1.2 = b.1.2) ∧
    ∃ a ∈ c.2, ∃ b ∈ c.2, a.1.1 = i.2.2.2.1 ∧ b.1.1 = i.2.2.2.2 ∧ a.1.2 = b.1.2

/-! ### Products modulo associativity and commutativity -/

private theorem equivalence : Equivalence (ACEquiv (ar := ar) (β := β) ac) :=
  ⟨fun s _ e _ _ _ => e.refl s, fun h R e f a c => e.symm (h R e f a c),
    fun h g R e f a c => e.trans (h R e f a c) (g R e f a c)⟩

private theorem congr {f : (lang ar).Functions n} {u v : Fin n → (lang ar).Term β}
    (h : ∀ j, ACEquiv ac (u j) (v j)) : ACEquiv ac (.func f u) (.func f v) :=
  fun R e F a c => F f u v fun j => h j R e F a c

private theorem congr₂ {f : (lang ar).Functions 2} {s s' t t' : (lang ar).Term β}
    (h : ACEquiv ac s s') (h' : ACEquiv ac t t') :
    ACEquiv ac (f.apply₂ s t) (f.apply₂ s' t') :=
  congr (Fin.forall_fin_two.mpr ⟨h, h'⟩)

private theorem assoc {f : (lang ar).Functions 2} (hf : f.1.val ∈ ac) (s t u : (lang ar).Term β) :
    ACEquiv ac (f.apply₂ s (f.apply₂ t u)) (f.apply₂ (f.apply₂ s t) u) :=
  fun _ _ _ a _ => a f hf s t u

private theorem comm {f : (lang ar).Functions 2} (hf : f.1.val ∈ ac) (s t : (lang ar).Term β) :
    ACEquiv ac (f.apply₂ s t) (f.apply₂ t s) :=
  fun _ _ _ _ c => c f hf s t

-- The product of a nonempty list, nested to the right.
private def comb (f : (lang ar).Functions 2) : List (Tm ar) → Tm ar
  | [] => .var 0
  | [a] => a
  | a :: b :: l => f.apply₂ a (comb f (b :: l))

private theorem comb_append {f : (lang ar).Functions 2} (hf : f.1.val ∈ ac) {l m : List (Tm ar)}
    (hl : l ≠ []) (hm : m ≠ []) :
    ACEquiv ac (comb f (l ++ m)) (f.apply₂ (comb f l) (comb f m)) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    cases l with
    | nil =>
      obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil hm
      exact equivalence.refl _
    | cons b l =>
      exact equivalence.trans (congr₂ (equivalence.refl a) (ih (by simp))) (assoc hf _ _ _)

private theorem comb_perm {f : (lang ar).Functions 2} (hf : f.1.val ∈ ac) {l m : List (Tm ar)}
    (h : l.Perm m) : ACEquiv ac (comb f l) (comb f m) := by
  induction h with
  | nil => exact equivalence.refl _
  | @cons a l m h ih =>
    cases l with
    | nil => rw [List.nil_perm.mp h]; exact equivalence.refl _
    | cons b l =>
      cases m with
      | nil => exact absurd h (by simp)
      | cons c m => exact congr₂ (equivalence.refl a) ih
  | swap a b l =>
    cases l with
    | nil => exact comm hf b a
    | cons c l =>
      exact equivalence.trans (assoc hf _ _ _) (equivalence.trans
        (congr₂ (comm hf b a) (equivalence.refl _)) (equivalence.symm (assoc hf _ _ _)))
  | trans _ _ h₁ h₂ => exact equivalence.trans h₁ h₂

/-! ### Soundness -/

-- The term that the value `k` stands for; a malformed value stands for a variable.
private noncomputable def val (ar ac : List ℕ) (D : List Value) (k : ℕ) : Tm ar :=
  if h : (value D k).1 ∈ ac ∧ ar[(value D k).1]? = some 2 then
    comb (sym h.2) (∑ q ∈ Finset.range D.length, (value D k).2.getD q 0 •
      ({if q < k then val ar ac D q else .var 0} : Multiset (Tm ar))).toList
  else if h : ar[(value D k).1]? = some (value D k).2.length then
    .func (sym h) fun j => if (value D k).2.get j < k then val ar ac D ((value D k).2.get j)
      else .var 0
  else .var 0
termination_by k

private noncomputable def parts (ar ac : List ℕ) (D : List Value) (h k : ℕ) : Multiset (Tm ar) :=
  ∑ q ∈ Finset.range D.length, mult D h k q • {val ar ac D q}

private theorem val_parts {D : List Value} {k : ℕ} (hk : k < D.length) (hb : Below ac D k)
    (f : (lang ar).Functions 2) (hf : f.1.val ∈ ac) :
    val ar ac D k = comb f (parts ar ac D f.1.val k).toList ∧ parts ar ac D f.1.val k ≠ 0 := by
  unfold parts mult
  by_cases h : (value D k).1 = f.1.val
  · rw [Below, ite_eq_left (h ▸ hf)] at hb
    obtain ⟨hl, a, ha, ha'⟩ := hb
    simp only [h, ite_true]
    constructor
    · rw [val, dite_eq_left ⟨h ▸ hf, h ▸ arity f⟩, show sym _ = f from Subtype.ext (Fin.ext h)]
      congr 2
      refine Finset.sum_congr rfl fun q _ => ?_
      split
      · rfl
      · rw [List.getD_eq_default _ _ (hl.trans (by omega)), zero_smul, zero_smul]
    · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ha
      intro h0
      have := Finset.sum_eq_zero_iff.mp h0 q (Finset.mem_range.mpr (by omega))
      rw [List.getD_eq_getElem _ _ hq] at this
      simp [ha'] at this
  · simp only [h, ite_false, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_range,
      hk, ite_true, Multiset.toList_singleton]
    exact ⟨rfl, by simp⟩

private theorem val_node {D : List Value} {k k₁ k₂ : ℕ} (hD : ∀ k < D.length, Below ac D k)
    (hk : k < D.length) (h₁ : k₁ < D.length) (h₂ : k₂ < D.length)
    (f : (lang ar).Functions 2) (hf : f.1.val ∈ ac)
    (h : ∀ q < D.length, mult D f.1.val k q = mult D f.1.val k₁ q + mult D f.1.val k₂ q) :
    ACEquiv ac (f.apply₂ (val ar ac D k₁) (val ar ac D k₂)) (val ar ac D k) := by
  obtain ⟨e₁, z₁⟩ := val_parts h₁ (hD _ h₁) f hf
  obtain ⟨e₂, z₂⟩ := val_parts h₂ (hD _ h₂) f hf
  have hp : parts ar ac D f.1.val k = parts ar ac D f.1.val k₁ + parts ar ac D f.1.val k₂ := by
    simp only [parts, ← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_congr rfl fun q hq => by rw [h q (Finset.mem_range.mp hq)]
  rw [(val_parts hk (hD _ hk) f hf).1, e₁, e₂, hp]
  refine equivalence.symm (equivalence.trans (comb_perm hf (Multiset.coe_eq_coe.mp ?_))
    (comb_append hf (by simpa using z₁) (by simpa using z₂)))
  rw [← Multiset.coe_add]
  simp only [Multiset.coe_toList]

private theorem val_free {D : List Value} {k : ℕ} (hb : Below ac D k) (f : (lang ar).Functions n)
    (hf : f.1.val ∉ ac) (ks : Fin n → ℕ) (hd : value D k = (f.1.val, List.ofFn ks)) :
    val ar ac D k = .func f fun j => val ar ac D (ks j) := by
  rw [Below, hd, ite_eq_right hf] at hb
  have e : ar[(value D k).1]? = some (value D k).2.length := by rw [hd, List.length_ofFn, arity]
  rw [val, dite_eq_right (by rw [hd]; exact fun h => hf h.1), dite_eq_left e]
  generalize value D k = d at *
  subst hd
  generalize hl : List.ofFn ks = l at *
  obtain rfl : l.length = n := by rw [← hl, List.length_ofFn]
  obtain rfl : ks = l.get := List.ofFn_injective (hl.trans (List.ofFn_get l).symm)
  exact congrArg _ (funext fun j => ite_eq_left (hb _ (List.get_mem l j)))

private theorem parse {i : Input} {c : Cert} (h : Valid i c) (σ : Fin i.2.2.1 → Tm i.1)
    (hσ : ∀ r ∈ c.2, ∀ a : Fin i.2.2.1, r.1.1 = [(0, a.val)] → σ a = val i.1 i.2.1 c.1 r.1.2)
    {r : Row} (hr : r ∈ c.2) : ∃ t : Pattern i.1 i.2.2.1,
      tokens Fin.val t = r.1.1 ∧ ACEquiv i.2.1 (t.subst σ) (val i.1 i.2.1 c.1 r.1.2) := by
  obtain ⟨ha, hD, hl, -⟩ := h
  induction hlen : r.1.1.length using Nat.strong_induction_on generalizing r with
  | _ m ih =>
  obtain ⟨⟨w, k⟩, cs⟩ := r
  obtain ⟨hk, ⟨p, -, hw, hp⟩ | ⟨hw, hc, hn, hs⟩⟩ := hl _ hr
  · refine ⟨.var ⟨p.2, hp⟩, hw.symm, ?_⟩
    rw [Term.subst, hσ _ hr ⟨p.2, hp⟩ hw]
    exact equivalence.refl _
  dsimp only at hk hw hn hs ⊢
  have sub (j : Fin cs.length) : ∃ t : Pattern i.1 i.2.2.1, cs[j].2 < c.1.length ∧
      tokens Fin.val t = cs[j].1 ∧ ACEquiv i.2.1 (t.subst σ) (val i.1 i.2.1 c.1 cs[j].2) := by
    have hj := List.getElem_mem j.isLt
    obtain ⟨b, hb, he⟩ := List.mem_map.mp (hc _ hj)
    obtain ⟨t, h₁, h₂⟩ := ih _ (by
      rw [← hlen, hw, List.length_cons, he]
      exact child_lt hj Prod.fst) hb rfl
    exact ⟨t, by rw [Fin.getElem_fin, ← he]; exact ⟨(hl b hb).1, h₁, h₂⟩⟩
  choose u hu ht hv using sub
  rw [List.length_map] at hn
  refine ⟨.func (sym hn) u, ?_, ?_⟩
  · rw [tok_func, hw, List.flatMap_def, List.map_ofFn, List.flatMap_def,
      show tokens Fin.val ∘ u = fun j : Fin cs.length => cs[j.val].1 from funext ht,
      List.ofFn_getElem_eq_map cs Prod.fst]
    rfl
  · rw [Term.subst]
    refine equivalence.trans (congr hv) ?_
    split at hs
    next h =>
      obtain ⟨c₁, c₂, rfl⟩ := List.length_eq_two.mp (Option.some.inj (hn.symm.trans (ha _ h)))
      convert val_node hD hk (hu 0) (hu 1) (sym hn) h hs using 1
      exact congrArg _ (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
    next h =>
      rw [val_free (hD _ hk) (sym hn) h (fun j => cs[j].2)
        (Prod.ext rfl (hs.trans (List.ofFn_getElem_eq_map cs Prod.snd).symm))]
      exact equivalence.refl _

private theorem sound {i : Input} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ ACUnificationFeasible i := by
  have select (a : Fin i.2.2.1) : ∃ t, ∀ r ∈ c.2, r.1.1 = [(0, a.val)] →
      t = val i.1 i.2.1 c.1 r.1.2 := by
    by_cases ha : ∃ r ∈ c.2, r.1.1 = [(0, a.val)]
    · obtain ⟨r, hr, he⟩ := ha
      exact ⟨_, fun s hs hs' => congrArg _
        (h.2.2.2.1 r hr s hs (0, a.val) (by simp [he]) he (he.trans hs'.symm))⟩
    · exact ⟨.var 0, fun r hr he => (ha ⟨r, hr, he⟩).elim⟩
  choose σ hσ using select
  have hp {r : Row} := parse h σ (fun r hr a => hσ a r hr) (r := r)
  obtain ⟨ha, -, -, -, a, ha', b, hb, ea, eb, e⟩ := h
  obtain ⟨s, hs, vs⟩ := hp ha'
  obtain ⟨t, ht, vt⟩ := hp hb
  exact ⟨⟨ha, ⟨s, hs.trans ea⟩, t, ht.trans eb⟩, s, t, hs.trans ea, ht.trans eb, σ,
    equivalence.trans vs (e ▸ equivalence.symm vt)⟩

/-! ### Small solutions of equations between multiplicities -/

-- Every solution of equations `x a = x b + x c` in natural numbers dominates one that has the same
-- support and entries at most exponential in the number of equations.
private theorem small {ι : Type*} (s : Finset ι) (E : List (ι × ι × ι)) (x : ι → ℕ)
    (h : ∀ e ∈ E, x e.1 = x e.2.1 + x e.2.2) :
    ∃ y : ι → ℕ, (∀ e ∈ E, y e.1 = y e.2.1 + y e.2.2) ∧
      (∀ i, y i ≤ x i ∧ (y i = 0 → x i = 0)) ∧ ∀ i ∈ s, y i < 2 ^ (E.length + 1) := by
  induction hn : ∑ i ∈ s, x i using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx : ∀ i ∈ s, x i < 2 ^ (E.length + 1)
  · exact ⟨x, h, fun _ => ⟨le_rfl, id⟩, hx⟩
  push Not at hx
  obtain ⟨i₀, hi, hx⟩ := hx
  -- Rounding down the multiple `k / 2 ^ (E.length + 1)` of `x` breaks an equation by at most one,
  -- so two multiples `k < l` break the same equations.
  let f (k : ℕ) (i : ι) := k * x i / 2 ^ (E.length + 1)
  have hf (k : ℕ) {e} (he : e ∈ E) : f k e.2.1 + f k e.2.2 ≤ f k e.1 ∧
      f k e.1 ≤ f k e.2.1 + f k e.2.2 + 1 := by
    simp only [f, h e he, mul_add, Nat.add_div (Nat.two_pow_pos _)]
    split <;> omega
  let holds (k : Fin (2 ^ E.length + 1)) (j : Fin E.length) : Bool :=
    f k E[j].1 = f k E[j].2.1 + f k E[j].2.2
  obtain ⟨k, l, hkl, he⟩ : ∃ k l, k < l ∧ holds k = holds l := by
    obtain ⟨k, l, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt holds (by simp)
    exact hne.lt_or_gt.elim (fun h => ⟨k, l, h, he⟩) fun h => ⟨l, k, h, he.symm⟩
  replace he : ∀ e ∈ E, (f k e.1 = f k e.2.1 + f k e.2.2 ↔ f l e.1 = f l e.2.1 + f l e.2.2) :=
    List.forall_mem_iff_getElem.mpr fun j hj => decide_eq_decide.mp (congrFun he ⟨j, hj⟩)
  have hz (i) : f k i ≤ f l i ∧ f l i ≤ x i / 2 := by
    refine ⟨Nat.div_le_div_right (Nat.mul_le_mul_right _ hkl.le), (Nat.div_le_div_right
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ l.isLt))).trans ?_⟩
    rw [pow_succ, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
  have hlt : f k i₀ < f l i₀ := by
    refine lt_of_lt_of_le ?_ (Nat.div_le_div_right (Nat.mul_le_mul_right _ hkl))
    rw [Nat.succ_mul, Nat.add_div (Nat.two_pow_pos _)]
    have := Nat.div_pos hx (Nat.two_pow_pos _)
    simp only [f]
    omega
  -- The difference of the two points is a solution, at most half of `x`: subtract it.
  obtain ⟨y, h₁, h₂, h₃⟩ := ih (∑ i ∈ s, (x i - (f l i - f k i)))
    (hn ▸ Finset.sum_lt_sum (fun i _ => Nat.sub_le _ _) ⟨i₀, hi, by have := hz i₀; omega⟩)
    (fun i => x i - (f l i - f k i)) (fun e h' => by
      have := h e h'
      have := hf k h'
      have := hf l h'
      have := he e h'
      have := hz e.1
      have := hz e.2.1
      have := hz e.2.2
      omega) rfl
  refine ⟨y, h₁, fun i => ?_, h₃⟩
  have := h₂ i
  have := hz i
  omega

/-! ### Invariants of terms -/

-- The number of occurrences of symbols and variables.
private def weight : Tm ar → ℕ
  | .var _ => 1
  | .func _ u => ∑ j, weight (u j) + 1

private theorem weight_pos (t : Tm ar) : 0 < weight t := by
  cases t <;> simp [weight]

private theorem weight_child (f : (lang ar).Functions n) (u : Fin n → Tm ar) (j : Fin n) :
    weight (u j) < weight (.func f u) :=
  Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j => weight (u j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

private theorem weight_eq {s t : Tm ar} (h : ACEquiv ac s t) : weight s = weight t := by
  refine h (fun a b => weight a = weight b) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ ?_ ?_ ?_
  · intro n f u v huv
    simp [weight, huv]
  · intro f _ u v w
    simp [Functions.apply₂, weight, Fin.sum_univ_two]
    omega
  · intro f _ u v
    simp [Functions.apply₂, weight, Fin.sum_univ_two]
    omega

-- The index of the head symbol. A variable gets an index that names no symbol.
private def head : (lang ar).Term β → ℕ
  | .var _ => ar.length
  | .func f _ => f.1.val

-- The head and, under a free head, the numbers of the arguments.
private def view (ac : List ℕ) (ν : Tm ar → ℕ) (t : Tm ar) : Value :=
  (head t, if head t ∈ ac then [] else (children t).map ν)

-- The multiplicity of the number `q` among the arguments of a term, flattened at the head `h`.
private def count (ν : Tm ar → ℕ) (h q : ℕ) : Tm ar → ℕ
  | .var a => if ν (.var a) = q then 1 else 0
  | .func f u => if f.1.val = h then ∑ j, count ν h q (u j)
    else if ν (.func f u) = q then 1 else 0

private theorem count_ne (ν : Tm ar → ℕ) {h : ℕ} (q : ℕ) {t : Tm ar} (ht : head t ≠ h) :
    count ν h q t = if ν t = q then 1 else 0 := by
  cases t with
  | var => rfl
  | func f u => exact ite_eq_right ht

private theorem invariant {ν : Tm ar → ℕ} (hν : ∀ s t, ACEquiv ac s t → ν s = ν t) {s t : Tm ar}
    (h : ACEquiv ac s t) : view ac ν s = view ac ν t ∧ ∀ h q, count ν h q s = count ν h q t := by
  refine (h (fun s t => ACEquiv ac s t ∧ view ac ν s = view ac ν t ∧
    ∀ h q, count ν h q s = count ν h q t) ⟨fun s => ⟨equivalence.refl s, rfl, fun _ _ => rfl⟩,
      fun h => ⟨equivalence.symm h.1, h.2.1.symm, fun p q => (h.2.2 p q).symm⟩,
      fun h h' => ⟨equivalence.trans h.1 h'.1, h.2.1.trans h'.2.1,
        fun p q => (h.2.2 p q).trans (h'.2.2 p q)⟩⟩ ?_ ?_ ?_).2
  · intro n f u v huv
    have e := congr (f := f) fun j => (huv j).1
    refine ⟨e, ?_, fun p q => ?_⟩
    · simp [view, head, children, show ν ∘ u = ν ∘ v from funext fun j => hν _ _ (huv j).1]
    · simp only [count, hν _ _ e, fun j => (huv j).2.2 p q]
  · intro f hf u v w
    have e := assoc hf u v w
    refine ⟨e, by simp [view, head, Functions.apply₂, hf], fun p q => ?_⟩
    have e' := hν _ _ e
    simp only [Functions.apply₂] at e' ⊢
    simp only [count, e']
    split <;> simp [count, Fin.sum_univ_two, *, add_assoc]
  · intro f hf u v
    have e := comm hf u v
    refine ⟨e, by simp [view, head, Functions.apply₂, hf], fun p q => ?_⟩
    have e' := hν _ _ e
    simp only [Functions.apply₂] at e' ⊢
    simp only [count, e']
    split <;> simp [Fin.sum_univ_two, add_comm]

-- A number with a nonzero multiplicity in `t` is the number of a term that is no heavier than `t`,
-- and lighter if `t` has the head `h`.
private theorem exists_lighter {ν : Tm ar → ℕ} {h q : ℕ} (hh : h < ar.length) {t : Tm ar}
    (ht : count ν h q t ≠ 0) :
    ∃ u, ν u = q ∧ weight u ≤ weight t ∧ (head t = h → weight u < weight t) := by
  induction t with
  | var a => exact ⟨.var a, by simpa [count] using ht, le_rfl, fun e => absurd e hh.ne'⟩
  | func f u ih =>
    by_cases hf : f.1.val = h
    · simp only [count, hf, ite_true] at ht
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      obtain ⟨v, hv, hw, -⟩ := ih j hj
      have := hw.trans_lt (weight_child f u j)
      exact ⟨v, hv, this.le, fun _ => this⟩
    · exact ⟨_, by simpa [count, hf] using ht, le_rfl, fun e => absurd e hf⟩

private theorem exists_count_ne_zero (ν : Tm ar → ℕ) {h : ℕ} (hh : ar[h]? = some 2) (t : Tm ar) :
    ∃ q, count ν h q t ≠ 0 := by
  induction t with
  | var a => exact ⟨ν (.var a), by simp [count]⟩
  | @func n f u ih =>
    by_cases hf : f.1.val = h
    · obtain rfl : n = 2 := Option.some.inj ((arity f).symm.trans (hf ▸ hh))
      obtain ⟨q, hq⟩ := ih 0
      exact ⟨q, by simp [count, hf, Fin.sum_univ_two, hq]⟩
    · exact ⟨ν (.func f u), by simp [count, hf]⟩

/-! ### Numbering the values of a unifier -/

-- The number of a class in a list of terms with decreasing weights: heavier classes get larger
-- numbers, and `0` is left for all other classes.
open Classical in
private noncomputable def number (ac : List ℕ) (S : List (Tm ar)) (t : Tm ar) : ℕ :=
  S.length - S.findIdx fun u => ACEquiv ac t u

private def term (S : List (Tm ar)) (k : ℕ) : Tm ar := S.getD (S.length - k) (.var 0)

private theorem number_eq (S : List (Tm ar)) (s t : Tm ar) (h : ACEquiv ac s t) :
    number ac S s = number ac S t := by
  have : ACEquiv ac s = ACEquiv ac t := funext fun u => propext
    ⟨equivalence.trans (equivalence.symm h), equivalence.trans h⟩
  rw [number, number, this]

private theorem term_number {S : List (Tm ar)} {t : Tm ar} (h : t ∈ S) :
    ACEquiv ac (term S (number ac S t)) t := by
  classical
  have hi : S.findIdx (fun u => ACEquiv ac t u) < S.length :=
    List.findIdx_lt_length_of_exists ⟨t, h, decide_eq_true (equivalence.refl t)⟩
  rw [term, number, Nat.sub_sub_self hi.le, List.getD_eq_getElem _ _ hi]
  exact equivalence.symm (of_decide_eq_true (List.findIdx_getElem (w := hi)))

private theorem number_lt {S : List (Tm ar)} (hS : S.Pairwise fun a b => weight b ≤ weight a)
    {k : ℕ} {t : Tm ar} (h : weight t < weight (term S k)) : number ac S t < k := by
  classical
  by_cases hi : S.length - k < S.length
  · rw [term, List.getD_eq_getElem _ _ hi] at h
    have := List.lt_findIdx_of_not (p := fun u => ACEquiv ac t u) hi fun j hj hp => by
      have hw := weight_eq (of_decide_eq_true hp)
      rcases hj.eq_or_lt with rfl | hj
      · omega
      · have := List.pairwise_iff_getElem.mp hS _ _ (hj.trans hi) hi hj
        omega
    unfold number
    omega
  · rw [term, List.getD_eq_default _ _ (not_lt.mp hi), weight] at h
    have := weight_pos t
    omega

private theorem forest_sublist {t z : (lang ar).Term β} (hz : z ∈ forest t) :
    (forest z).Sublist (forest t) := by
  induction t with
  | var a => rw [List.mem_singleton.mp hz]
  | func f u ih =>
    rw [forest, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact .refl _
    · obtain ⟨j, hj, he⟩ := List.mem_flatMap.mp hz
      rw [forest]
      exact ((ih j he).trans (List.sublist_flatten_of_mem
        (List.mem_map_of_mem (f := fun j => forest (u j)) hj))).cons _

private theorem children_sublist (t : (lang ar).Term β) : (children t).Sublist (forest t) := by
  cases t with
  | var => exact List.nil_sublist _
  | func f u =>
    rw [children, forest, List.ofFn_eq_map, List.map_eq_flatMap]
    exact (List.Sublist.flatMap_right _ fun j _ => List.singleton_sublist.mpr (root_mem _)).cons _

-- Small replacements for the multiplicities `count`: they are no larger, vanish only where `count`
-- does, and still add up on the terms in `L` with AC heads. Here `t k` is a term with number `k`.
private theorem multiplicities (ha : ∀ k ∈ ac, ar[k]? = some 2) {L : List (Pattern ar n)}
    (hL : ∀ z ∈ L, (children z).Sublist L) {σ : Fin n → Tm ar} {ν : Tm ar → ℕ}
    (hν : ∀ s t, ACEquiv ac s t → ν s = ν t) {t : ℕ → Tm ar}
    (ht : ∀ z ∈ L, ACEquiv ac (t (ν (z.subst σ))) (z.subst σ)) : ∃ X : ℕ → ℕ → ℕ → ℕ,
      (∀ (f : (lang ar).Functions 2) u q, f.1.val ∈ ac → .func f u ∈ L →
        X f.1.val q (ν ((Term.func f u).subst σ)) =
          X f.1.val q (ν ((u 0).subst σ)) + X f.1.val q (ν ((u 1).subst σ))) ∧
      (∀ h q k, X h q k ≤ count ν h q (t k) ∧ (X h q k = 0 → count ν h q (t k) = 0)) ∧
      ∀ h q, ∀ k ≤ L.length, X h q k < 2 ^ (L.length + 1) := by
  -- One equation for every term in `L` with the AC head `h`.
  let E (h : ℕ) := (L.filter fun z => h ∈ ac ∧ head z = h).map fun z =>
    let ks := (children z).map fun c => ν (c.subst σ)
    (ν (z.subst σ), ks.getD 0 0, ks.getD 1 0)
  have hE (h q) : ∀ e ∈ E h, count ν h q (t e.1) =
      count ν h q (t e.2.1) + count ν h q (t e.2.2) := by
    intro e he
    obtain ⟨z, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨hz, hd⟩ := List.mem_filter.mp hf
    obtain ⟨hh, rfl⟩ := of_decide_eq_true hd
    cases z with
    | var a => exact absurd (List.getElem?_eq_some_iff.mp (ha _ hh)).1 (lt_irrefl _)
    | @func m f u =>
      obtain rfl : m = 2 := Option.some.inj ((arity f).symm.trans (ha _ hh))
      have hu (j) := (invariant hν (ht (u j)
        ((hL _ hz).subset (List.mem_ofFn.mpr ⟨j, rfl⟩)))).2 f.1.val q
      simp only [children, List.ofFn_succ, List.map_cons, List.getD_cons_zero, List.getD_cons_succ]
      refine ((invariant hν (ht _ hz)).2 _ q).trans (Eq.trans ?_
        (congrArg₂ (· + ·) (hu 0) (hu 1)).symm)
      simp [Term.subst, count, head, Fin.sum_univ_two]
  choose X hX using fun h q => small (Finset.range (L.length + 1)) (E h)
    (fun k => count ν h q (t k)) (hE h q)
  refine ⟨X, fun f u q hf hz => ?_, fun h q => (hX h q).2.1, fun h q k hk =>
    ((hX h q).2.2 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ ?_))⟩
  · have := (hX _ q).1 _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨hz, decide_eq_true ⟨hf, rfl⟩⟩))
    simpa [children, List.ofFn_succ] using this
  · rw [List.length_map]
    exact List.length_filter_le _ _

-- A numbering of all classes of terms, and a table of the values that the terms in `L` have under
-- a substitution.
private theorem table (ha : ∀ k ∈ ac, ar[k]? = some 2) {L : List (Pattern ar n)}
    (hL : ∀ z ∈ L, (children z).Sublist L) (σ : Fin n → Tm ar) :
    ∃ (ν : Tm ar → ℕ) (D : List Value), (∀ s t, ACEquiv ac s t → ν s = ν t) ∧
      (∀ t, ν t ≤ L.length) ∧ D.length = L.length + 1 ∧ (∀ k < D.length, Below ac D k) ∧
      (∀ {m} (f : (lang ar).Functions m) u, .func f u ∈ L →
        (value D (ν ((Term.func f u).subst σ))).1 = f.1.val ∧
        Node ar ac D (ν ((Term.func f u).subst σ)) (List.ofFn fun j => ν ((u j).subst σ))) ∧
      ∀ d ∈ D, d.1 ≤ ar.length ∧ d.2.length ≤ L.length ∧ ∀ a ∈ d.2, a < 2 ^ (L.length + 1) := by
  let S := (L.map (·.subst σ)).insertionSort fun a b => weight b ≤ weight a
  have hS : S.Pairwise fun a b => weight b ≤ weight a := by
    have : IsTrans (Tm ar) fun a b => weight b ≤ weight a := ⟨fun _ _ _ h h' => h'.trans h⟩
    have : Std.Total fun a b : Tm ar => weight b ≤ weight a := ⟨fun _ _ => le_total _ _⟩
    exact List.pairwise_insertionSort _ _
  let ν := number ac S
  have hν : ∀ s t, ACEquiv ac s t → ν s = ν t := number_eq S
  have hle (t) : ν t ≤ L.length := (Nat.sub_le _ _).trans (by simp [S])
  have hr (z) (hz : z ∈ L) : ACEquiv ac (term S (ν (z.subst σ))) (z.subst σ) :=
    term_number ((List.mem_insertionSort _).mpr (List.mem_map_of_mem hz))
  have hac {h} (hh : h ∈ ac) : h < ar.length := (List.getElem?_eq_some_iff.mp (ha h hh)).1
  obtain ⟨X, hadd, hX, hsmall⟩ := multiplicities ha hL hν hr
  have hlt {h q k} (hh : h ∈ ac) (he : head (term S k) = h) (h0 : X h q k ≠ 0) : q < k := by
    obtain ⟨u, rfl, -, hu⟩ := exists_lighter (hac hh) (q := q) fun h => h0 (Nat.le_zero.mp
      (h ▸ (hX _ q k).1))
    exact number_lt hS (hu he)
  -- A term with too many arguments to list is no instance of a compound term in `L`. It is
  -- replaced by a variable.
  let d (k : ℕ) : Value :=
    let v := view ac ν (term S k)
    if v.1 ∈ ac then (v.1, (List.range k).map (X v.1 · k))
    else if v.2.length ≤ L.length then v else (ar.length, [])
  let D := (List.range (L.length + 1)).map d
  have hD {k} (hk : k ≤ L.length) : value D k = d k := by
    rw [value, List.getD_eq_getElem _ _ (by simp [D]; omega)]
    simp [D]
  have hmult {z} (hz : z ∈ L) {h} (hh : h ∈ ac) (q) :
      mult D h (ν (z.subst σ)) q = X h q (ν (z.subst σ)) := by
    have hr := hν _ _ (hr z hz)
    have hk := hle (z.subst σ)
    generalize ν (z.subst σ) = k at *
    rw [mult, hD hk]
    by_cases he : head (term S k) = h
    · simp only [d, view, he, hh, ite_true]
      by_cases hq : q < k
      · simp [hq]
      · rw [List.getD_eq_default _ _ (by simpa using hq)]
        exact (not_not.mp (mt (hlt hh he) hq)).symm
    · have hn : (d k).1 ≠ h := by
        simp only [d, view]
        split_ifs
        exacts [he, he, (hac hh).ne']
      have hx := hX h q k
      rw [count_ne ν q he, hr] at hx
      rw [ite_eq_right hn]
      have : (if k = q then 1 else 0) ≤ 1 := by split <;> omega
      omega
  refine ⟨ν, D, hν, hle, by simp [D], fun k hk => ?_, fun f u hz => ?_, fun d' hd => ?_⟩
  · rw [Below, hD (by simpa [D, Nat.lt_succ_iff] using hk)]
    by_cases h : head (term S k) ∈ ac
    · simp only [d, view, h, ite_true]
      obtain ⟨q, hq⟩ := exists_count_ne_zero ν (ha _ h) (term S k)
      have h0 : X (head (term S k)) q k ≠ 0 := mt (hX _ q k).2 hq
      exact ⟨by simp, _, List.mem_map.mpr ⟨q, List.mem_range.mpr (hlt h rfl h0), rfl⟩, h0⟩
    · simp only [d, view, h, ite_false]
      split
      · intro a ha'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha'
        refine number_lt hS ?_
        cases hr : term S k with
        | var => simp [hr, children] at hc
        | func f u =>
          rw [hr, children] at hc
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
          exact weight_child f u j
      · rw [ite_eq_right fun h => (hac h).ne rfl]
        simp
  · have hv : view ac ν (term S (ν ((Term.func f u).subst σ))) = (f.1.val,
        if f.1.val ∈ ac then [] else List.ofFn fun j => ν ((u j).subst σ)) :=
      (invariant hν (hr _ hz)).1.trans (by simp [view, head, children, Term.subst]; rfl)
    rw [Node, hD (hle _)]
    by_cases hf : f.1.val ∈ ac
    · simp only [d, hv, hf, ite_true]
      refine ⟨trivial, by rw [List.length_ofFn, arity], fun q _ => ?_⟩
      obtain rfl := Option.some.inj ((arity f).symm.trans (ha _ hf))
      have hu (j) := hmult ((hL _ hz).subset (List.mem_ofFn.mpr ⟨j, rfl⟩)) hf q
      simp only [List.ofFn_succ, List.getD_cons_zero, List.getD_cons_succ]
      exact (hmult hz hf q).trans ((hadd f u q hf hz).trans
        (congrArg₂ (· + ·) (hu 0) (hu 1)).symm)
    · have := (hL _ hz).length_le
      rw [children, List.length_ofFn] at this
      simp only [d, hv, hf, ite_false, List.length_ofFn, this, ite_true]
      exact ⟨trivial, arity f, trivial⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hd
    replace hk : k ≤ L.length := by simpa [Nat.lt_succ_iff] using hk
    have hh : head (term S k) ≤ ar.length := by
      cases term S k with
      | var => exact le_rfl
      | func f => exact f.1.isLt.le
    by_cases h : head (term S k) ∈ ac
    · simp only [d, view, h, ite_true]
      refine ⟨hh, by simpa using hk, fun a ha' => ?_⟩
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp ha'
      exact hsmall _ q k hk
    · simp only [d, view, h, ite_false]
      split
      next h' =>
        refine ⟨hh, h', fun a ha' => ?_⟩
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha'
        exact (Nat.lt_succ_of_le (hle c)).trans Nat.lt_two_pow_self
      next => simp

/-! ### Certificates of yes-instances -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open ACMatching (Bits input_bounds pair_bound list_bound token_bound)

private def entry (ν : Tm ar → ℕ) (σ : Fin n → Tm ar) (z : Pattern ar n) : Entry :=
  (tokens Fin.val z, ν (z.subst σ))

private def row (ν : Tm ar → ℕ) (σ : Fin n → Tm ar) (z : Pattern ar n) : Row :=
  (entry ν σ z, (children z).map (entry ν σ))

private noncomputable def bound : Polynomial ℕ :=
  let x := Polynomial.X
  let two := Polynomial.C 2
  let d := two * x + 1 + x * (two * (x + 1) + 1)
  let e := two * (x * (two * (two * 1 + 1 + x) + 1)) + 1 + x
  two * ((x + 1) * (two * d + 1)) + 1 + x * (two * (two * e + 1 + x * (two * e + 1)) + 1)

private theorem short {i : Input} {x : Bits} (hx : bitDecode x = some i)
    {L : List (Pattern i.1 i.2.2.1)} (hL : L.length ≤ x.length)
    (hz : ∀ z ∈ L, (forest z).Sublist L) {ν : Tm i.1 → ℕ} (hν : ∀ t, ν t ≤ L.length)
    {D : List Value} (hl : D.length = L.length + 1)
    (hD : ∀ d ∈ D, d.1 ≤ i.1.length ∧ d.2.length ≤ L.length ∧ ∀ a ∈ d.2, a < 2 ^ (L.length + 1))
    (σ : Fin i.2.2.1 → Tm i.1) :
    (bitEncode ((D, L.map (row ν σ)) : Cert)).length ≤ bound.eval x.length := by
  obtain ⟨har, hn, -⟩ := input_bounds hx
  have sz {p q : ℕ} (hp : p < 2 ^ q) : (bitEncode p).length ≤ q := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr hp
  have ent (z) (h : z ∈ L) := pair_bound (p := entry ν σ z)
    (list_bound (((forest_length Fin.val z).symm.trans_le (hz z h).length_le).trans hL)
      (token_bound har hn z))
    (sz (((hν _).trans hL).trans_lt Nat.lt_two_pow_self))
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  refine pair_bound (list_bound (hl ▸ Nat.succ_le_succ hL) fun d hd => ?_)
    (list_bound (by rwa [List.length_map]) fun r hr => ?_)
  · obtain ⟨h₁, h₂, h₃⟩ := hD d hd
    exact pair_bound (sz ((h₁.trans har).trans_lt Nat.lt_two_pow_self)) (list_bound (h₂.trans hL)
      fun a ha => sz ((h₃ a ha).trans_le (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ hL))))
  · obtain ⟨z, hz', rfl⟩ := List.mem_map.mp hr
    have hc := (children_sublist z).trans (hz z hz')
    refine pair_bound (ent z hz') (list_bound ?_ fun y hy => ?_)
    · rw [row, List.length_map]
      exact hc.length_le.trans hL
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hy
      exact ent c (hc.subset hc')

private theorem complete {i : Input} {x : Bits} (hx : bitDecode x = some i)
    (ha : ∀ k ∈ i.2.1, i.1[k]? = some 2) {s t : Pattern i.1 i.2.2.1}
    (hs : tokens Fin.val s = i.2.2.2.1) (ht : tokens Fin.val t = i.2.2.2.2)
    {σ : Fin i.2.2.1 → Tm i.1} (h : ACEquiv i.2.1 (s.subst σ) (t.subst σ)) :
    ∃ c : Cert, Valid i c ∧ (bitEncode c).length ≤ bound.eval x.length := by
  let L := forest s ++ forest t
  have hL : ∀ z ∈ L, (forest z).Sublist L := fun z hz => (List.mem_append.mp hz).elim
    (fun h => (forest_sublist h).trans (List.sublist_append_left _ _))
    fun h => (forest_sublist h).trans (List.sublist_append_right _ _)
  have hc : ∀ z ∈ L, (children z).Sublist L := fun z hz => (children_sublist z).trans (hL z hz)
  obtain ⟨ν, D, hν, hle, hl, hb, hn, hd⟩ := table ha hc σ
  refine ⟨(D, L.map (row ν σ)), ⟨ha, hb, ?_, ?_, _,
    List.mem_map_of_mem (List.mem_append_left _ (root_mem s)), _,
    List.mem_map_of_mem (List.mem_append_right _ (root_mem t)), hs, ht, hν _ _ h⟩,
    short hx ?_ hL hle hl hd σ⟩
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    refine ⟨hl ▸ Nat.lt_succ_of_le (hle _), ?_⟩
    cases z with
    | var a => exact .inl ⟨(0, a.val), List.mem_singleton.mpr rfl, rfl, a.isLt⟩
    | func f u =>
      refine .inr ⟨?_, fun e he => ?_, ?_⟩
      · dsimp only [row, entry, children]
        rw [(hn f u hz).1, tok_func, List.flatMap_map]
        rfl
      · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp he
        rw [List.map_map]
        exact List.mem_map_of_mem (f := Prod.fst ∘ row ν σ) ((hc _ hz).subset hc')
      · dsimp only [row, children]
        rw [List.map_ofFn, List.map_ofFn]
        exact (hn f u hz).2
  · intro a ha' b hb p _ ep eq
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hb
    obtain ⟨a, rfl, ea⟩ := tok_var ep
    obtain ⟨b, rfl, eb⟩ := tok_var (eq.symm.trans ep)
    rw [Fin.ext (ea.trans eb.symm)]
  · rw [List.length_append, forest_length Fin.val, forest_length Fin.val, hs, ht]
    exact (input_bounds hx).2.2

/-! ### Decoded polynomial-time tests -/

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MultipleDepotVehicleScheduling (Calc Test decodePair)
open ACMatching (negTest impTest orTest exTest consCalc getTest equal eqNat eqPair eqList eqWord
  memTest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section
variable {A : Type} [BitstringEncoding A] {ar ac ks : A → List ℕ} {D : A → List Value}
  {h k q : A → ℕ}

private theorem iteTest {P Q R : A → Prop} [DecidablePred P] (hp : Test P) (hq : Test Q)
    (hr : Test R) : Test fun a => if P a then Q a else R a :=
  ((impTest hp hq).and (impTest (negTest hp) hr)).congr fun a => by split <;> simp_all

private theorem multCalc (hD : Calc D) (hh : Calc h) (hk : Calc k) (hq : Calc q) :
    Calc fun a => mult (D a) (h a) (k a) (q a) :=
  have d := hD.getD hk (0, [])
  (d.fst.eq hh).branch (d.snd.getD hq 0) ((hk.eq hq).branch (Calc.const 1) (Calc.const 0))

private theorem belowTest (hac : Calc ac) (hD : Calc D) (hk : Calc k) :
    Test fun a => Below (ac a) (D a) (k a) := by
  have d := hD.getD hk (0, [])
  have z := Calc.ident (A := A × ℕ)
  exact iteTest (memTest eqNat d.fst hac)
    (((negTest (hk.lt d.snd.length)).congr fun _ => not_lt).and
      (exTest d.snd (negTest (z.snd.eq (Calc.const 0)))))
    (d.snd.all (z.snd.lt (z.fst.comp hk)))

private theorem nodeTest (har : Calc ar) (hac : Calc ac) (hD : Calc D) (hk : Calc k)
    (hks : Calc ks) : Test fun a => Node (ar a) (ac a) (D a) (k a) (ks a) := by
  have d := hD.getD hk (0, [])
  have z := Calc.ident (A := A × ℕ)
  have m {j : A → ℕ} (hj : Calc j) := multCalc (z.fst.comp hD) (z.fst.comp d.fst)
    (z.fst.comp hj) z.snd
  have child (j : ℕ) := m (hks.getD (Calc.const j) 0)
  exact (getTest har d.fst hks.length).and (iteTest (memTest eqNat d.fst hac)
    (hD.forIndices ((m hk).eq ((child 0).add (child 1)))) (equal (eqList eqNat) d.snd hks))

end

private theorem localTest : Test fun q : (Input × Cert) × Row => Local q.1.1 q.1.2 q.2 := by
  have q := Calc.ident (A := (Input × Cert) × Row)
  have p := Calc.ident (A := ((Input × Cert) × Row) × ℕ × ℕ)
  have e := Calc.ident (A := ((Input × Cert) × Row) × Entry)
  have w := q.snd.fst.fst
  have cs := q.snd.snd
  have entries := q.fst.snd.snd.map (g := fun _ => Prod.fst)
    (Calc.ident (A := ((Input × Cert) × Row) × Row)).snd.fst
  refine (q.snd.fst.snd.lt q.fst.snd.fst.length).and (orTest (exTest w ?_) ((equal eqWord w
    (consCalc ((Calc.const 1).pair (q.fst.snd.fst.getD q.snd.fst.snd (0, [])).fst)
      (cs.flatMap (g := fun _ => Prod.fst) e.snd.fst))).and ((cs.all ?_).and
        (nodeTest q.fst.fst.fst q.fst.fst.snd.fst q.fst.snd.fst q.snd.fst.snd
          (cs.map (g := fun _ => Prod.snd) e.snd.snd)))))
  · exact (equal eqWord (p.fst.comp w) ((Calc.const 0).pair p.snd.snd).single).and
      (p.snd.snd.lt (p.fst.comp q.fst.fst.snd.snd.fst))
  · exact memTest (eqPair eqWord eqNat) e.snd (e.fst.comp entries)

private theorem validTest : Test fun q : Input × Cert => Valid q.1 q.2 := by
  have q := Calc.ident (A := Input × Cert)
  have k := Calc.ident (A := (Input × Cert) × ℕ)
  have r := Calc.ident (A := (Input × Cert) × Row)
  have z := Calc.ident (A := ((Input × Cert) × Row) × Row)
  have a := z.fst.snd.fst
  have b := z.snd.fst
  have u := Calc.ident (A := (((Input × Cert) × Row) × Row) × ℕ × ℕ)
  refine (q.fst.snd.fst.all (getTest k.fst.fst.fst k.snd (Calc.const 2))).and
    ((q.snd.fst.forIndices (belowTest k.fst.fst.snd.fst k.fst.snd.fst k.snd)).and
      ((q.snd.snd.all localTest).and ((q.snd.snd.all (r.fst.snd.snd.all ?_)).and
        (exTest q.snd.snd (exTest r.fst.snd.snd ?_)))))
  · exact a.fst.all (impTest
      (equal eqWord (u.fst.comp a.fst) ((Calc.const 0).pair u.snd.snd).single)
      (impTest (equal eqWord (u.fst.comp a.fst) (u.fst.comp b.fst))
        ((u.fst.comp a.snd).eq (u.fst.comp b.snd))))
  · have w := z.fst.fst.fst.snd.snd.snd
    exact (equal eqWord a.fst w.fst).and ((equal eqWord b.fst w.snd).and (a.snd.eq b.snd))

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Valid i c := by
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have t := polyDecodable_list (polyDecodable_prod n n)
  have e := polyDecodable_prod t n
  have hd : PolyDecodable (Input × Cert) := polyDecodable_prod
    (polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod n (polyDecodable_prod t t))))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n l))
      (polyDecodable_list (polyDecodable_prod e (polyDecodable_list e))))
  obtain ⟨f, hf, he⟩ := validTest
  let test (s : Bits) := (bitDecode (α := Input × Cert) s).isSome && f s
  have ht : IsPolyTime test := combine Bool.and (hd _ polyId) hf
  have hp : PolyRaw fun p : Bits × Bits => delimit p.1 ++ p.2 :=
    ((PolyRaw.fst.comp (.of_bits (polyPack polyId (polyConst [])))).append .snd).congr
      fun p => by simp
  refine ⟨fun p => test (delimit p.1 ++ p.2), (hp.comp (.of_bits ht)).isPolyTime, fun x w => ?_⟩
  simp only [test, Bool.and_eq_true, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨i, c⟩, h⟩, h'⟩
    obtain ⟨hx, hw⟩ := decode_pair_fields h
    exact ⟨i, c, by simpa using hx, by simpa using hw, (he h).mp h'⟩
  · rintro ⟨i, c, hx, hw, h⟩
    exact ⟨⟨_, decodePair hx hw⟩, (he (decodePair hx hw)).mpr h⟩

/-- **AC-UNIFICATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem acUnification_mem_NP :
    acUnificationDec ∈ Cslib.Complexity.NP := by
  obtain ⟨v, hp, hv⟩ := verifier
  refine ⟨bound, v, hp, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [acUnificationDec, hx, hv]
  | some i =>
    simp only [acUnificationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨ha, -⟩, s, t, hs, ht, σ, h⟩
      obtain ⟨c, hc, hl⟩ := complete hx ha hs ht h
      exact ⟨_, hl, (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, c, hj, -, hc⟩ := (hv x w).mp h
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.ACUnification
