/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfareEF1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Maximum Nash welfare and envy-freeness up to any good

For additive valuations, maximum Nash welfare allocations (`IsMaxNashWelfare`, which first
maximize the number of agents with positive value and then the product of their values) are
envy-free up to any good (`IsEFX`) when the values of single goods take only two values. With two
positive values `0 < a < b`, every maximum Nash welfare allocation is envy-free up to any good.
With values in `{0, 1}`, so is a maximum Nash welfare allocation of the goods that some agent
values positively, completed by giving every good that all agents value at `0` to an agent of
least value; giving these goods to an agent of larger value instead can break envy-freeness up
to any good.

## Main results

* `isEFX_of_isMaxNashWelfare_of_twoValued`: values in `{a, b}` with `0 < a < b`.
* `isEFX_of_binary_of_zeroGoods_to_least`: values in `{0, 1}`, with the goods valued `0` by all
  agents given to an agent of least value.
* `exists_not_isEFX_of_zeroGoods_to_larger`: a binary instance where giving them to an agent of
  larger value is not envy-free up to any good.

## Implementation notes

The proofs move one good from one agent to another and compare either the product of the two
agents' values (`exchange_le`) or the number of agents with positive value. If agent `i` violates
envy-freeness up to any good towards `j`, envy-freeness up to one good
(`isEF1_of_isMaxNashWelfare`) gives a good of `j` that `i` values more than the good whose removal
fails. In the two-valued case, a case analysis on the values of `j`'s goods then gives a good
whose move to `i` increases the product: one that `i` values at `b` and `j` at `a`, else one that
both value at `a`, else one that both value at `b`. For the first case the source also swaps two
goods; here the bound `v j (A j) ≥ a |A j|` makes the move enough. An agent `i` of value `0` is
handled by moving a good of `j` to `i`, which adds an agent with positive value. In the binary
case, the goods that some agent values positively form a subtype, on which `B` is a maximum Nash
welfare allocation.

## References

* G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender and A. A. Voudouris, "Maximum Nash
  welfare and other stories about EFX", Theoretical Computer Science 863 (2021), 69–85; IJCAI
  2020; arXiv:2001.09838v2 (the version read): Section 3, pp. 6–9.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-! ### Moving goods between two agents -/

section Moves

variable {ι γ : Type*}

private theorem mem_bundle_iff [Fintype γ] [DecidableEq ι] {A : γ → ι} {g : γ} {i : ι} :
    g ∈ bundle A i ↔ A g = i := by
  simp [bundle]

private theorem value_nonneg' [Fintype γ] [DecidableEq ι] {v : ι → γ → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) (A : γ → ι) (i : ι) : 0 ≤ value v A i :=
  Finset.sum_nonneg fun g _ => hv i g

private theorem bundleValue_erase' (v : ι → γ → ℝ) (i : ι) {S : Finset γ} {g : γ}
    [DecidableEq γ] (hg : g ∈ S) :
    bundleValue v i (S.erase g) = bundleValue v i S - v i g :=
  Finset.sum_erase_eq_sub hg

private theorem bundleValue_le_card_mul {v : ι → γ → ℝ} {i : ι} {S : Finset γ} {c : ℝ}
    (h : ∀ g ∈ S, v i g ≤ c) : bundleValue v i S ≤ S.card * c := by
  simpa [bundleValue] using Finset.sum_le_sum h

private theorem card_mul_le_bundleValue {v : ι → γ → ℝ} {i : ι} {S : Finset γ} {c : ℝ}
    (h : ∀ g ∈ S, c ≤ v i g) : S.card * c ≤ bundleValue v i S := by
  simpa [bundleValue] using Finset.sum_le_sum h

/-- Moving a good `g` to an agent `i` adds the value of `g` to that of `i` and removes it from that
of the previous owner `A g`. -/
private theorem value_transfer_eq [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (A : γ → ι) (g : γ) (i k : ι) :
    value v (transfer A g i) k =
      value v A k + (if i = k then v k g else 0) - if A g = k then v k g else 0 := by
  have hself : transfer A g i g = i := Function.update_self ..
  have hne (x) (hx : x ∈ Finset.univ.erase g) : transfer A g i x = A x :=
    Function.update_of_ne (Finset.ne_of_mem_erase hx) ..
  simp only [value, bundleValue, bundle, Finset.sum_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), hself,
    Finset.sum_congr rfl fun x hx => by rw [hne x hx],
    ← Finset.add_sum_erase _ (fun x => if A x = k then v k x else 0) (Finset.mem_univ g)]
  ring

variable [Fintype ι] [Fintype γ] [DecidableEq ι] {v : ι → γ → ℝ} {A : γ → ι}

/-- At a maximum Nash welfare allocation with nonnegative values, an agent `i` that values a good
`g` of another agent `j` positively has positive value, if `j` keeps positive value without `g`. -/
private theorem value_pos_of_isMaxNashWelfare (hA : IsMaxNashWelfare v A)
    (hv : ∀ i g, 0 ≤ v i g) {i j : ι} {g : γ} (hg : g ∈ bundle A j) (hij : i ≠ j)
    (hi : 0 < v i g) (hj : 0 < value v A j - v j g) : 0 < value v A i := by
  classical
  obtain rfl := mem_bundle_iff.1 hg
  have hS : positiveAgents v A = positiveAgents v (transfer A g i) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (hA _).1
    rw [mem_positiveAgents] at hk ⊢
    rw [value_transfer_eq]
    split_ifs with h1 h2 h2
    · exact (hij (h1.trans h2.symm)).elim
    · linarith [hv k g]
    · subst h2
      linarith
    · linarith
  rw [← mem_positiveAgents, hS, mem_positiveAgents, value_transfer_eq, ite_eq_left rfl,
    ite_eq_right hij.symm]
  linarith [value_nonneg' hv A i]

/-- With nonnegative values, an allocation `B` that gives every agent at least its value under a
maximum Nash welfare allocation `A` gives no agent more. -/
private theorem value_le_of_isMaxNashWelfare (hA : IsMaxNashWelfare v A) (hv : ∀ i g, 0 ≤ v i g)
    {B : γ → ι} (hB : ∀ k, value v A k ≤ value v B k) (m : ι) : value v B m ≤ value v A m := by
  by_contra! hm
  have hS : positiveAgents v A = positiveAgents v B :=
    Finset.eq_of_subset_of_card_le (fun k hk => (mem_positiveAgents v B k).2
      (((mem_positiveAgents v A k).1 hk).trans_le (hB k))) (hA B).1
  refine ((hA B).2 (by rw [hS])).not_gt ?_
  unfold positiveWelfare
  rw [← hS]
  exact Finset.prod_lt_prod₀ (fun k hk => (mem_positiveAgents v A k).1 hk) (fun k _ => hB k)
    ⟨m, hS ▸ (mem_positiveAgents v B m).2 ((value_nonneg' hv A m).trans_lt hm), hm⟩

/-- At a maximum Nash welfare allocation with nonnegative values, if agent `i` values the bundle of
`j` without its good `g` more than its own bundle, then `i ≠ j`, and envy-freeness up to one good
gives a good of `j` that `i` values more than `g`. -/
private theorem exists_lt_of_isMaxNashWelfare (hA : IsMaxNashWelfare v A)
    (hv : ∀ i g, 0 ≤ v i g) {i j : ι} {g : γ} (hg : g ∈ bundle A j)
    (h : value v A i < bundleValue v i (bundle A j) - v i g) :
    i ≠ j ∧ ∃ g' ∈ bundle A j, v i g < v i g' := by
  classical
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact h.not_ge (sub_le_self _ (hv i g))
  · obtain ⟨g', hg', hef⟩ := isEF1_of_isMaxNashWelfare hv hA i j ⟨g, hg⟩
    rw [bundleValue_erase' v i hg'] at hef
    exact ⟨g', hg', by linarith⟩

end Moves

/-! ### Two-valued instances -/

section TwoValued

variable {ι γ : Type*}

/-- **Maximum Nash welfare is EFX for two-valued instances.** Let agents have additive valuations
`v i` whose values for single goods take two positive values: there are real numbers `0 < a < b`
with `v i g = a` or `v i g = b` for every agent `i` and good `g`. Then every maximum Nash welfare
allocation `A`, one that first maximizes the number of agents with positive value and, among
those, the product of their values, is envy-free up to any good: `v i (A j \ {g}) ≤ v i (A i)`
for all agents `i` and `j` and every good `g` in `A j`.

Source: G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender and A. A. Voudouris, Maximum Nash
welfare and other stories about EFX, Theoretical Computer Science 863 (2021), 69–85; numbering of
arXiv:2001.09838v2 (the version read): Theorem 3.2, p. 8. -/
theorem isEFX_of_isMaxNashWelfare_of_twoValued [Fintype ι] [Fintype γ] [DecidableEq ι]
    [DecidableEq γ] {v : ι → γ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hv : ∀ i g, v i g = a ∨ v i g = b) {A : γ → ι} (hA : IsMaxNashWelfare v A) :
    IsEFX v A := by
  have hb : 0 < b := ha.trans hab
  have hva (i g) : a ≤ v i g := (hv i g).elim Eq.ge fun h => h ▸ hab.le
  have hvb (i g) : v i g ≤ b := (hv i g).elim (fun h => h ▸ hab.le) Eq.le
  have hv0 (i g) : 0 ≤ v i g := ha.le.trans (hva i g)
  intro i j g hg
  rw [bundleValue_erase' v i hg]
  by_contra! hcon
  -- EF1 gives a good `g'` with `v i g < v i g'`
  obtain ⟨hij, g', hg', hlt⟩ := exists_lt_of_isMaxNashWelfare hA hv0 hg hcon
  have hga : v i g = a := (hv i g).resolve_right fun h => by linarith [hvb i g']
  have hgb : v i g' = b := (hv i g').resolve_left fun h => by linarith [hva i g]
  set N : ℝ := (((bundle A j).erase g).card : ℝ) with hN
  have hcard {h : γ} (hh : h ∈ bundle A j) : (((bundle A j).erase h).card : ℝ) = N := by
    rw [hN, Finset.card_erase_of_mem hh, Finset.card_erase_of_mem hg]
  have hN1 : 1 ≤ N := by
    rw [hN, Nat.one_le_cast]
    exact Finset.card_pos.2 ⟨g', Finset.mem_erase.2 ⟨fun e => (e ▸ hlt).false, hg'⟩⟩
  -- `j` keeps positive value after losing any single good
  have hrest (h) (hh : h ∈ bundle A j) : N * a ≤ value v A j - v j h := by
    rw [← hcard hh, value, ← bundleValue_erase' v j hh]
    exact card_mul_le_bundleValue fun x _ => hva j x
  have hrest' (h) (hh : h ∈ bundle A j) : 0 < value v A j - v j h :=
    (mul_pos (by linarith) ha).trans_le (hrest h hh)
  have hVi := value_pos_of_isMaxNashWelfare hA hv0 hg' hij (hgb ▸ hb) (hrest' g' hg')
  -- moving one good from `j` to `i` does not increase their product
  have hT (h) (hh : h ∈ bundle A j) := exchange_le hA hv0 hh hij hVi (hrest' h hh)
  -- `i`'s value for `j`'s bundle without `g` is at most `(|A j| - 1) b`
  have hviS : bundleValue v i (bundle A j) - v i g ≤ N * b := by
    rw [← bundleValue_erase' v i hg]
    exact bundleValue_le_card_mul fun x _ => hvb i x
  by_cases hA1 : ∃ g1 ∈ bundle A j, v i g1 = b ∧ v j g1 = a
  · -- `j` holds a good that `i` values at `b` and `j` at `a`
    obtain ⟨g1, hg1, hg1i, hg1j⟩ := hA1
    have h1 := hT g1 hg1
    have h2 := hrest g1 hg1
    rw [hg1i, hg1j] at h1
    rw [hg1j] at h2
    nlinarith [mul_pos ha hb]
  · push Not at hA1
    by_cases hB1 : ∃ h0 ∈ bundle A j, v i h0 = a ∧ v j h0 = a
    · -- every good of `j` is worth at least as much to `j` as to `i`
      obtain ⟨h0, hh0, hh0i, hh0j⟩ := hB1
      have hle : bundleValue v i (bundle A j) ≤ value v A j := Finset.sum_le_sum fun h hh =>
        (hv i h).elim (fun hi => hi ▸ hva j h) fun hi =>
          hi.trans_le ((hv j h).resolve_left (hA1 h hh hi)).ge
      have hT0 := hT h0 hh0
      rw [hh0i, hh0j] at hT0
      nlinarith
    · -- `j` values every good of its bundle at `b`
      push Not at hB1
      have hjb (h) (hh : h ∈ bundle A j) : v j h = b :=
        (hv j h).resolve_left ((hv i h).elim (hB1 h hh) (hA1 h hh))
      have h1 := hT g' hg'
      have h2 : N * b ≤ value v A j - v j g' := by
        rw [← hcard hg', value, ← bundleValue_erase' v j hg']
        exact card_mul_le_bundleValue fun x hx => (hjb x (Finset.mem_of_mem_erase hx)).ge
      rw [hgb, hjb g' hg'] at h1
      rw [hjb g' hg'] at h2
      nlinarith

end TwoValued

/-! ### Binary instances -/

section Binary

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ]

/-- In a maximum Nash welfare allocation of goods that some agent values positively, with
values in `{0, 1}`, the value of every agent is the number of goods in its bundle, and the
allocation is envy-free up to any good. -/
private theorem binary_value_and_isEFX {v : ι → γ → ℝ} (hv : ∀ i g, v i g = 0 ∨ v i g = 1)
    (hpos : ∀ g, ∃ i, 0 < v i g) {B : γ → ι} (hB : IsMaxNashWelfare v B) :
    (∀ l, value v B l = (bundle B l).card) ∧ IsEFX v B := by
  have hv0 (i g) : 0 ≤ v i g := (hv i g).elim Eq.ge fun h => h ▸ zero_le_one
  have hv1 (i g) : v i g ≤ 1 := (hv i g).elim (fun h => h ▸ zero_le_one) Eq.le
  -- each agent values every good of its bundle at `1`
  have hown (l) (p) (hp : p ∈ bundle B l) : v l p = 1 := by
    by_contra hp1
    have hp0 : v l p = 0 := (hv l p).resolve_right hp1
    obtain ⟨m, hm⟩ := hpos p
    have hml : m ≠ l := fun e => hm.ne' (e ▸ hp0)
    have h := value_le_of_isMaxNashWelfare hB hv0 (B := transfer B p m) (fun k => ?_) m
    · rw [value_transfer_eq, ite_eq_left rfl, mem_bundle_iff.1 hp, ite_eq_right hml.symm] at h
      linarith
    · rw [value_transfer_eq, mem_bundle_iff.1 hp]
      split_ifs with h1 h2 h2
      · linarith
      · linarith [hv0 k p]
      · rw [← h2, hp0, add_zero, sub_zero]
      · rw [add_zero, sub_zero]
  have hcard (l) : value v B l = (bundle B l).card := by
    simp [value, bundleValue, Finset.sum_congr rfl (hown l)]
  refine ⟨hcard, fun i j p hp => ?_⟩
  rw [bundleValue_erase' v i hp]
  by_contra! hcon
  obtain ⟨hij, p', hp', hlt⟩ := exists_lt_of_isMaxNashWelfare hB hv0 hp hcon
  have hp'1 : v i p' = 1 := (hv i p').resolve_left fun h => by linarith [hv0 i p]
  have hle : bundleValue v i (bundle B j) - v i p ≤ value v B j - 1 := by
    rw [← bundleValue_erase' v i hp, hcard, ← Finset.card_erase_add_one hp, Nat.cast_add_one,
      add_sub_cancel_right]
    simpa using bundleValue_le_card_mul (c := 1) fun x _ => hv1 i x
  have hrest : 0 < value v B j - v j p' := by
    linarith [value_nonneg' hv0 B i, hown j p' hp']
  have hT := exchange_le hB hv0 hp' hij
    (value_pos_of_isMaxNashWelfare hB hv0 hp' hij (hp'1 ▸ one_pos) hrest) hrest
  rw [hp'1, hown j p' hp'] at hT
  linarith

omit [Fintype ι] [DecidableEq γ] in
/-- If all agents value the goods outside `p` at `0`, an allocation of the goods in `p`, completed
by giving the other goods to `k`, has the same bundle values. -/
private theorem bundleValue_extend {p : γ → Prop} [DecidablePred p] {v : ι → γ → ℝ}
    (hv : ∀ m g, ¬ p g → v m g = 0) (B : {g // p g} → ι) (k m j : ι) :
    bundleValue v m (bundle (fun g => if h : p g then B ⟨g, h⟩ else k) j) =
      bundleValue (fun i (g : {g // p g}) => v i g) m (bundle B j) := by
  unfold bundleValue bundle
  rw [Finset.sum_filter, Finset.sum_filter, ← Fintype.sum_subtype_add_sum_subtype p,
    Finset.sum_eq_zero (s := (Finset.univ : Finset {g // ¬ p g}))
      fun g _ => by rw [hv m g g.2, ite_self], add_zero]
  exact Finset.sum_congr rfl fun g _ => by simp only [dite_eq_left g.2]

open Classical in
/-- **Binary maximum Nash welfare is EFX when all-zero goods go to an agent of least value.**
Let agents have additive valuations with values $v_i(g) \in \{0, 1\}$ for single goods. Let $B$ be
a maximum Nash welfare allocation, one that first maximizes the number of agents with positive
value and, among those, the product of their values, of the goods that some agent values
positively, and let $k$ be an agent of least value under $B$. Then the allocation that gives
each such good $g$ to $B(g)$, and every good valued $0$ by all agents to $k$, is envy-free up to
any good.

Source: G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender and A. A. Voudouris, Maximum Nash
welfare and other stories about EFX, Theoretical Computer Science 863 (2021), 69–85; numbering of
arXiv:2001.09838v2 (the version read): Theorem 3.1, p. 7, for the maximum Nash welfare allocations
of Section 3, which give the goods valued `0` by all agents to an agent of least value (p. 7). -/
theorem isEFX_of_binary_of_zeroGoods_to_least {v : ι → γ → ℝ}
    (hv : ∀ i g, v i g = 0 ∨ v i g = 1) {B : {g : γ // ∃ i, 0 < v i g} → ι}
    (hB : IsMaxNashWelfare (fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g) B) {k : ι}
    (hk : ∀ i, value (fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g) B k ≤
      value (fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g) B i) :
    IsEFX v (fun g => if h : ∃ i, 0 < v i g then B ⟨g, h⟩ else k) := by
  have hzero (m g) (hg : ¬ ∃ i, 0 < v i g) : v m g = 0 :=
    (hv m g).resolve_right fun h => hg ⟨m, h ▸ one_pos⟩
  obtain ⟨hcard, hefx⟩ := binary_value_and_isEFX
    (v := fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g) (fun i g => hv i g) (fun g => g.2) hB
  intro i j g hg
  rw [bundleValue_erase' v i hg, value, bundleValue_extend hzero, bundleValue_extend hzero]
  rw [mem_bundle_iff] at hg
  by_cases hgp : ∃ i, 0 < v i g
  · -- a good valued positively by some agent
    rw [dite_eq_left hgp] at hg
    have h := hefx i j ⟨g, hgp⟩ (mem_bundle_iff.2 hg)
    rwa [bundleValue_erase' _ i (mem_bundle_iff.2 hg)] at h
  · -- a good valued `0` by everyone, which went to `k`
    rw [dite_eq_right hgp] at hg
    subst hg
    rw [hzero i g hgp, sub_zero]
    refine le_trans ?_ ((hcard k).ge.trans (hk i))
    simpa using bundleValue_le_card_mul (c := 1) (S := bundle B k)
      (v := fun i (g : {g : γ // ∃ i, 0 < v i g}) => v i g) (i := i)
      fun x _ => (hv i x).elim (fun h => h.trans_le zero_le_one) Eq.le

end Binary

/-! ### A binary instance where giving the all-zero goods to a richer agent breaks EFX -/

section Counterexample

/-- Values of three agents for four goods: agents `0` and `1` value only good `0`, agent `2`
values goods `1` and `2`, and nobody values good `3`. -/
private noncomputable def exValues : Fin 3 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 1, 0]]

private theorem exValues_binary : ∀ i g, exValues i g = 0 ∨ exValues i g = 1 := by
  intro i g
  fin_cases i <;> fin_cases g <;> simp [exValues]

open Classical in
/-- **Giving the all-zero goods to an agent of larger value can break EFX.** There are three
agents and four goods with values in `{0, 1}`, a maximum Nash welfare allocation `B` of the goods
that some agent values positively, and an agent `k` whose value under `B` exceeds another agent's,
such that the allocation that gives each such good `g` to `B g`, and every good valued `0` by all
agents to `k`, is not envy-free up to any good.

Source: G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender and A. A. Voudouris, Maximum Nash
welfare and other stories about EFX, Theoretical Computer Science 863 (2021), 69–85; numbering of
arXiv:2001.09838v2 (the version read): the example of Section 3 with a good valued `0` by all
agents, p. 7. -/
theorem exists_not_isEFX_of_zeroGoods_to_larger :
    ∃ (v : Fin 3 → Fin 4 → ℝ) (B : {g : Fin 4 // ∃ i, 0 < v i g} → Fin 3) (k : Fin 3),
      (∀ i g, v i g = 0 ∨ v i g = 1) ∧
      IsMaxNashWelfare (fun i (g : {g : Fin 4 // ∃ i, 0 < v i g}) => v i g) B ∧
      (∃ i, value (fun i (g : {g : Fin 4 // ∃ i, 0 < v i g}) => v i g) B i <
        value (fun i (g : {g : Fin 4 // ∃ i, 0 < v i g}) => v i g) B k) ∧
      ¬ IsEFX v (fun g => if h : ∃ i, 0 < v i g then B ⟨g, h⟩ else k) := by
  have hpos {g : Fin 4} : (∃ i, 0 < exValues i g) ↔ g ≠ 3 := by
    fin_cases g <;> simp [exValues, Fin.exists_fin_succ]
  have hzero (m g) (hg : ¬ ∃ i, 0 < exValues i g) : exValues m g = 0 :=
    (exValues_binary m g).resolve_right fun h => hg ⟨m, h ▸ one_pos⟩
  set w : Fin 3 → {g : Fin 4 // ∃ i, 0 < exValues i g} → ℝ := fun i g => exValues i g
  -- the completion of an allocation of the positively valued goods that gives good `3` to agent `0`
  let E (B : {g : Fin 4 // ∃ i, 0 < exValues i g} → Fin 3) (g : Fin 4) : Fin 3 :=
    if h : ∃ i, 0 < exValues i g then B ⟨g, h⟩ else 0
  have hE (B i) : value w B i = value exValues (E B) i := (bundleValue_extend hzero B 0 i i).symm
  have hval (B) : value w B 0 = (if E B 0 = 0 then 1 else 0) ∧
      value w B 1 = (if E B 0 = 1 then 1 else 0) ∧
      value w B 2 = (if E B 1 = 2 then 1 else 0) + (if E B 2 = 2 then 1 else 0) := by
    rw [hE, hE, hE]
    simp [value, bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_four, exValues]
  let B : {g : Fin 4 // ∃ i, 0 < exValues i g} → Fin 3 := fun g => if g.1 = 0 then 0 else 2
  have hB0 : E B 0 = 0 := dite_eq_left (hpos.2 (by decide))
  have hB1 : E B 1 = 2 := dite_eq_left (hpos.2 (by decide))
  have hB2 : E B 2 = 2 := dite_eq_left (hpos.2 (by decide))
  have hB3 : E B 3 = 0 := dite_eq_right (hpos.not_left.2 rfl)
  have hw0 : value w B 0 = 1 := by rw [(hval B).1, hB0, ite_eq_left rfl]
  have hw1 : value w B 1 = 0 := by rw [(hval B).2.1, hB0, ite_eq_right (by decide)]
  have hw2 : value w B 2 = 2 := by
    rw [(hval B).2.2, hB1, hB2, ite_eq_left rfl, one_add_one_eq_two]
  have hcard (B) : (positiveAgents w B).card = (if 0 < value w B 0 then 1 else 0) +
      ((if 0 < value w B 1 then 1 else 0) + if 0 < value w B 2 then 1 else 0) := by
    rw [positiveAgents, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    rfl
  have hprod (B) : positiveWelfare w B = (if 0 < value w B 0 then value w B 0 else 1) *
      (if 0 < value w B 1 then value w B 1 else 1) *
      if 0 < value w B 2 then value w B 2 else 1 := by
    rw [positiveWelfare, positiveAgents, Finset.prod_filter, Fin.prod_univ_three]
  refine ⟨exValues, B, 0, exValues_binary, fun B' => ?_, ⟨1, ?_⟩, fun hefx => ?_⟩
  · -- `B` is a maximum Nash welfare allocation
    rw [hcard, hcard B, hprod, hprod B, hw0, hw1, hw2]
    obtain ⟨h0, h1, h2⟩ := hval B'
    have h01 : value w B' 0 = 1 ∧ value w B' 1 = 0 ∨
        value w B' 0 = 0 ∧ (value w B' 1 = 0 ∨ value w B' 1 = 1) := by
      rw [h0, h1]
      by_cases h : E B' 0 = 0
      · exact .inl ⟨ite_eq_left h, ite_eq_right (by rw [h]; decide)⟩
      · exact .inr ⟨ite_eq_right h, (ite_eq_or_eq ..).symm⟩
    have h2' : value w B' 2 = 0 ∨ value w B' 2 = 1 ∨ value w B' 2 = 2 := by
      rw [h2]
      split_ifs <;> norm_num
    generalize value w B' 0 = x at *
    generalize value w B' 1 = y at *
    generalize value w B' 2 = z at *
    clear * - h01 h2'
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ := h01 <;> obtain rfl | rfl | rfl := h2' <;> norm_num
  · exact (hw1.trans_lt one_pos).trans_eq hw0.symm
  · -- the completion that gives good `3` to agent `0` is not EFX
    have h := hefx 1 0 3 (mem_bundle_iff.2 hB3)
    rw [bundleValue_erase' _ _ (mem_bundle_iff.2 hB3)] at h
    change _ ≤ value exValues (E B) 1 at h
    rw [← hE, hw1, bundleValue, bundle, Finset.sum_filter, Fin.sum_univ_four] at h
    norm_num [exValues, hB0] at h

end Counterexample

end

end MathlibExt.GameTheory.FairDivision.Indivisible
