/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.WorkListCostedRun
public import Mathlib.Order.Height
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Running time of the simple work-list algorithm

This module proves the $O(n \cdot h \cdot k)$ running-time bound and strong normalization
(`Relation.SN`) of the simple work-list static analysis algorithm of Møller and Schwartzbach
(*Static Program Analysis*, §5.3), for arbitrary removal orders and bounded dependency degree $c$.

The proof assigns each lattice element $a \in L$ its chain-height rank
$r(a) = \mathrm{chainHeight}(\{x \mid x \le a\}) \in \{1, \dots, h + 1\}$ and tracks the amortized
potential $\Phi(x, W) = 3k\,|W| + (4 + 5c)k \sum_{i} (h + 1 - r(x_i)) + k$, which absorbs every
keep and update iteration cost along any `CostedRun`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.StaticAnalysis.WorkList

open scoped NNReal BigOperators

/-- Chain-height rank of an element `a : L`, taking values in `1 .. h + 1` when `L` has
chain height `h + 1`. -/
private noncomputable def latticeRank {L : Type*} [PartialOrder L] (a : L) : ℕ :=
  ((Set.Iic a).chainHeight (· ≤ ·)).toNat

private lemma latticeRank_bounds {L : Type*} [PartialOrder L] {h : ℕ}
    (hheight : (Set.univ : Set L).chainHeight (· ≤ ·) = (h + 1 : ℕ)) (a : L) :
    1 ≤ latticeRank a ∧ latticeRank a ≤ h + 1 := by
  have hle_univ : (Set.Iic a).chainHeight (· ≤ ·) ≤ ((h + 1 : ℕ) : ENat) := by
    rw [← hheight]
    exact Set.chainHeight_mono (· ≤ ·) (Set.Iic a) Set.univ (Set.subset_univ _)
  have hne_top : (Set.Iic a).chainHeight (· ≤ ·) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_univ
  have h1 : (1 : ENat) ≤ (Set.Iic a).chainHeight (· ≤ ·) := by
    have hsing := Set.encard_le_chainHeight_of_isChain (r := (· ≤ ·))
      (Set.Iic a) {a} (Set.singleton_subset_iff.mpr le_rfl) Set.subsingleton_singleton.isChain
    simpa only [Set.encard_singleton] using hsing
  refine ⟨?_, ?_⟩
  · have := ENat.toNat_le_toNat h1 hne_top
    simpa [latticeRank] using this
  · have := ENat.toNat_le_toNat hle_univ (ENat.natCast_ne_top _)
    rw [ENat.toNat_natCast] at this
    exact this

private lemma latticeRank_strictMono {L : Type*} [PartialOrder L] {h : ℕ}
    (hheight : (Set.univ : Set L).chainHeight (· ≤ ·) = (h + 1 : ℕ)) {a b : L} (hab : a < b) :
    latticeRank a < latticeRank b := by
  have hle_a : (Set.Iic a).chainHeight (· ≤ ·) ≤ ((h + 1 : ℕ) : ENat) := by
    rw [← hheight]; exact Set.chainHeight_mono (· ≤ ·) _ _ (Set.subset_univ _)
  have hle_b : (Set.Iic b).chainHeight (· ≤ ·) ≤ ((h + 1 : ℕ) : ENat) := by
    rw [← hheight]; exact Set.chainHeight_mono (· ≤ ·) _ _ (Set.subset_univ _)
  have hne_a : (Set.Iic a).chainHeight (· ≤ ·) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_a
  have hne_b : (Set.Iic b).chainHeight (· ≤ ·) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_b
  obtain ⟨t, ht_sub, ht_card, ht_chain⟩ :=
    Set.exists_eq_chainHeight_of_chainHeight_ne_top (r := (· ≤ ·)) (Set.Iic a) hne_a
  have hb_not_mem : b ∉ t := fun hb => not_le_of_gt hab (ht_sub hb)
  have hsub_b : insert b t ⊆ Set.Iic b := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxt
    · exact le_rfl
    · exact (ht_sub hxt).trans hab.le
  have hchain_b : IsChain (· ≤ ·) (insert b t) := by
    intro x hx y hy hne
    rcases Set.mem_insert_iff.mp hx with rfl | hxt <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyt
    · exact absurd rfl hne
    · exact Or.inr ((ht_sub hyt).trans hab.le)
    · exact Or.inl ((ht_sub hxt).trans hab.le)
    · exact ht_chain hxt hyt hne
  have hstep : (Set.Iic a).chainHeight (· ≤ ·) + 1 ≤ (Set.Iic b).chainHeight (· ≤ ·) := by
    rw [← ht_card, ← Set.encard_insert_of_notMem hb_not_mem]
    exact Set.encard_le_chainHeight_of_isChain (Set.Iic b) (insert b t) hsub_b hchain_b
  have htoNat := ENat.toNat_le_toNat hstep hne_b
  rw [ENat.toNat_add hne_a (by simp)] at htoNat
  simpa [latticeRank] using htoNat

/-- Post-fixpoint invariant `x ≤ f x` is preserved by `Step f dep`. -/
private lemma postFix_nextState {ι L : Type*} [DecidableEq ι] [PartialOrder L]
    {f : (ι → L) →o (ι → L)} {dep : ι → Finset ι} {s : (ι → L) × Finset ι} {i : ι}
    (hx : s.1 ≤ f s.1) :
    (nextState f dep s i).1 ≤ f (nextState f dep s i).1 := by
  classical
  dsimp only [nextState]
  split_ifs with h
  · exact hx
  · have hle : s.1 ≤ Function.update s.1 i (f s.1 i) := by
      intro j
      rcases eq_or_ne j i with rfl | hji
      · simpa using hx j
      · simp [Function.update_of_ne hji]
    intro j
    rcases eq_or_ne j i with rfl | hji
    · simpa using f.monotone hle j
    · simpa [Function.update_of_ne hji] using (hx j).trans (f.monotone hle j)

/-- Remaining lattice rises across all nodes: $\sum_j (h + 1 - r(x_j))$. -/
private noncomputable def remainingRises {ι L : Type*} [Fintype ι] [PartialOrder L]
    (h : ℕ) (x : ι → L) : ℕ :=
  ∑ j : ι, (h + 1 - latticeRank (x j))

/-- Amortized potential of state `(x, W)`:
$\Phi(x, W) = 3k\,|W| + (4 + 5c)k\,\mathrm{remainingRises}(h, x) + k$. -/
private noncomputable def worklistPotential {ι L : Type*} [Fintype ι] [PartialOrder L]
    (c h : ℕ) (k : ℝ≥0) (s : (ι → L) × Finset ι) : ℝ≥0 :=
  (3 * k) * (s.2.card : ℝ≥0) + ((4 + 5 * c : ℕ) : ℝ≥0) * k * (remainingRises h s.1 : ℝ≥0) + k

set_option linter.unusedVariables false in
/-- **The simple work-list algorithm runs in time `O(n * h * k)`, for every removal order.**
For each dependency-degree bound `c` there is a positive constant `C`, independent of the
lattice, nodes, functions, height, operation charges and scheduling. The complete lattice
has height `h ≥ 1` in strict transitions: `Set.chainHeight` counts `h + 1` elements.
There are `n = Fintype.card ι ≥ 1` nodes. The combined constraint function is monotone
for the pointwise order. The sets `dep` contain every dependency, including self-dependencies;
both outgoing and incoming dependency degrees are at most `c`.

In this cost model, initialization, work-list tests, additions and removals have unit
upper bounds; dependency retrieval and enumeration together have upper bound
`1 + |dep i|`, and constraint evaluation, comparison and assignment together have
uniform upper bound `k ≥ 1`, even when their charges depend on the node and valuation.
Every run terminates, and initialization plus every finite execution has charge at most
`C * n * h * k`. The finite-prefix convention of this model includes the next emptiness
test, whether or not the prefix ends with an empty work-list. Initialization includes
setting all nodes to bottom and adding all nodes to the work-list.
Dependency-set construction is excluded.

Source: A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes,
version of October 15, 2026, §5.3, pp. 60–61, SimpleWorkListAlgorithm and Exercise 5.20,
https://cs.au.dk/~amoeller/spa/spa.pdf. -/
theorem running_time (c : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι L : Type*} [Fintype ι] [DecidableEq ι] [CompleteLattice L]
      (h : ℕ) (k : ℝ≥0) (f : (ι → L) →o (ι → L)) (dep : ι → Finset ι)
      (cost : OperationCosts ι L)
      (hn : 1 ≤ Fintype.card ι) (hh : 1 ≤ h) (hk : 1 ≤ k)
      (hheight : (Set.univ : Set L).chainHeight (· ≤ ·) = (h + 1 : ℕ))
      (hdep : ∀ i j, j ∉ dep i → ∀ x a, f (Function.update x i a) j = f x j)
      (hout : ∀ i, (dep i).card ≤ c)
      (hin : ∀ j, (Finset.univ.filter fun i => j ∈ dep i).card ≤ c)
      (hinit : ∀ i, cost.bottomInit i ≤ 1) (htest : cost.emptyTest ≤ 1)
      (hadd : ∀ i, cost.add i ≤ 1) (hremove : ∀ i, cost.remove i ≤ 1)
      (henumerate : ∀ i, cost.enumerate i ≤ 1 + ((dep i).card : ℝ≥0))
      (hconstraint : ∀ i x, cost.constraint i x ≤ k),
      Relation.SN (Step f dep) (⊥, Finset.univ) ∧
        ∀ (s : (ι → L) × Finset ι) (time : ℝ≥0),
          CostedRun f dep cost (⊥, Finset.univ) s time →
          (∑ i, (cost.bottomInit i + cost.add i)) + time ≤
            (C : ℝ≥0) * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by
  refine ⟨10 + 5 * c, by omega, ?_⟩
  intro ι L _ _ _ h k f dep cost hn hh hk hheight hdep hout _hin
    hinit htest hadd hremove henumerate hconstraint
  have hwf : WellFoundedGT L := by
    constructor
    exact (Subrelation.wf (q := (· > ·))
      (r := InvImage (· < ·) (fun a : L => h + 1 - latticeRank a))
      (fun {b a} hab => by
        have hlt := latticeRank_strictMono hheight hab
        have hb_le := (latticeRank_bounds hheight b).2
        change h + 1 - latticeRank b < h + 1 - latticeRank a
        omega)
      (InvImage.wf _ wellFounded_lt)).apply
  refine ⟨(sn_and_isLeast_fixedPoints f dep hdep).1, ?_⟩
  -- Potential decrease lemma for any `CostedRun` starting from a post-fixpoint state `s.1 ≤ f s.1`.
  have hpot_run : ∀ (s t : (ι → L) × Finset ι) (time : ℝ≥0),
      CostedRun f dep cost s t time → s.1 ≤ f s.1 →
      time ≤ worklistPotential c h k s := by
    intro s t time hrun
    induction hrun with
    | refl s =>
      intro _
      calc cost.emptyTest ≤ 1 := htest
        _ ≤ k := hk
        _ ≤ worklistPotential c h k s := le_add_self
    | @cons s t time i hi _ rest ih =>
      intro hs
      have hs' : (nextState f dep s i).1 ≤ f (nextState f dep s i).1 := postFix_nextState hs
      have hrest := ih hs'
      classical
      by_cases heq : f s.1 i = s.1 i
      · -- Keep step: `x` unchanged, `|W'| + 1 = |W|`, `iterationCost ≤ 3 * k`.
        have hnext : nextState f dep s i = (s.1, s.2.erase i) := by simp [nextState, heq]
        have hcost : iterationCost f dep cost s i ≤ 3 * k := by
          unfold iterationCost
          simp only [heq, ite_true, add_zero]
          calc cost.emptyTest + cost.remove i + cost.constraint i s.1
              ≤ 1 + 1 + k := add_le_add (add_le_add htest (hremove i)) (hconstraint i s.1)
            _ ≤ k + k + k := add_le_add (add_le_add hk hk) le_rfl
            _ = 3 * k := by ring
        have hcard : (s.2.erase i).card + 1 = s.2.card := Finset.card_erase_add_one hi
        have hpot_eq : 3 * k + worklistPotential c h k (nextState f dep s i) =
            worklistPotential c h k s := by
          rw [hnext]
          unfold worklistPotential
          have hcard_r : ((s.2.erase i).card : ℝ≥0) + 1 = (s.2.card : ℝ≥0) := by
            exact_mod_cast hcard
          rw [← hcard_r]
          ring
        calc iterationCost f dep cost s i + time
            ≤ 3 * k + worklistPotential c h k (nextState f dep s i) := add_le_add hcost hrest
          _ = worklistPotential c h k s := hpot_eq
      · -- Update step: `x i < f x i`, so `remainingRises` drops by ≥ 1 and `|W'| ≤ |W| + c`.
        have hnext : nextState f dep s i =
            (Function.update s.1 i (f s.1 i), s.2.erase i ∪ dep i) := by
          simp [nextState, heq]
        have hdep_r : ((dep i).card : ℝ≥0) ≤ (c : ℝ≥0) := by exact_mod_cast hout i
        have hsum_add : ∑ j ∈ dep i, cost.add j ≤ (c : ℝ≥0) := by
          calc ∑ j ∈ dep i, cost.add j ≤ ∑ _j ∈ dep i, (1 : ℝ≥0) :=
                Finset.sum_le_sum fun j _ => hadd j
            _ = ((dep i).card : ℝ≥0) := by simp
            _ ≤ (c : ℝ≥0) := hdep_r
        have hcost : iterationCost f dep cost s i ≤ ((4 + 2 * c : ℕ) : ℝ≥0) * k := by
          unfold iterationCost
          simp only [heq, ite_false]
          have h1 : cost.emptyTest + cost.remove i + cost.constraint i s.1 +
              (cost.enumerate i + ∑ j ∈ dep i, cost.add j) ≤
              1 + 1 + k + ((1 + (c : ℝ≥0)) + (c : ℝ≥0)) := by
            refine add_le_add (add_le_add (add_le_add htest (hremove i)) (hconstraint i s.1))
              (add_le_add ((henumerate i).trans (add_le_add le_rfl hdep_r)) hsum_add)
          have h2 : 1 + 1 + k + ((1 + (c : ℝ≥0)) + (c : ℝ≥0)) ≤
              ((4 + 2 * c : ℕ) : ℝ≥0) * k := by
            have hmul : (3 + 2 * (c : ℝ≥0)) * 1 ≤ (3 + 2 * (c : ℝ≥0)) * k :=
              mul_le_mul_of_nonneg_left hk zero_le
            have h3 : 1 + 1 + k + ((1 + (c : ℝ≥0)) + (c : ℝ≥0)) =
                (3 + 2 * (c : ℝ≥0)) * 1 + k := by ring
            have h4 : ((4 + 2 * c : ℕ) : ℝ≥0) * k = (3 + 2 * (c : ℝ≥0)) * k + k := by
              push_cast; ring
            rw [h3, h4]
            exact add_le_add hmul le_rfl
          exact h1.trans h2
        have hW_le : (s.2.erase i ∪ dep i).card ≤ s.2.card + c := by
          calc (s.2.erase i ∪ dep i).card
              ≤ (s.2.erase i).card + (dep i).card := Finset.card_union_le _ _
            _ ≤ s.2.card + c := add_le_add (Finset.card_erase_le) (hout i)
        have hlt_i : s.1 i < f s.1 i := lt_of_le_of_ne (hs i) (Ne.symm heq)
        have hrk_lt : latticeRank (s.1 i) < latticeRank (f s.1 i) :=
          latticeRank_strictMono hheight hlt_i
        have hrk_le : latticeRank (f s.1 i) ≤ h + 1 := (latticeRank_bounds hheight (f s.1 i)).2
        have hU_drop : remainingRises h (Function.update s.1 i (f s.1 i)) + 1 ≤
            remainingRises h s.1 := by
          unfold remainingRises
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hrest_eq : ∑ j ∈ Finset.univ.erase i,
                (h + 1 - latticeRank (Function.update s.1 i (f s.1 i) j)) =
              ∑ j ∈ Finset.univ.erase i, (h + 1 - latticeRank (s.1 j)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [Function.update_self, hrest_eq]
          omega
        have hW_r : ((s.2.erase i ∪ dep i).card : ℝ≥0) ≤ (s.2.card : ℝ≥0) + (c : ℝ≥0) := by
          exact_mod_cast hW_le
        have hU_r : (remainingRises h (Function.update s.1 i (f s.1 i)) : ℝ≥0) + 1 ≤
            (remainingRises h s.1 : ℝ≥0) := by
          exact_mod_cast hU_drop
        have hpot_le :
            ((4 + 2 * c : ℕ) : ℝ≥0) * k + worklistPotential c h k (nextState f dep s i) ≤
              worklistPotential c h k s := by
          rw [hnext]
          unfold worklistPotential
          have h1 : (3 * k) * ((s.2.erase i ∪ dep i).card : ℝ≥0) ≤
              (3 * k) * ((s.2.card : ℝ≥0) + (c : ℝ≥0)) :=
            mul_le_mul_of_nonneg_left hW_r zero_le
          have h2 : ((4 + 5 * c : ℕ) : ℝ≥0) * k *
                ((remainingRises h (Function.update s.1 i (f s.1 i)) : ℝ≥0) + 1) ≤
              ((4 + 5 * c : ℕ) : ℝ≥0) * k * (remainingRises h s.1 : ℝ≥0) :=
            mul_le_mul_of_nonneg_left hU_r zero_le
          have h3 : ((4 + 2 * c : ℕ) : ℝ≥0) * k +
                ((3 * k) * ((s.2.card : ℝ≥0) + (c : ℝ≥0)) +
                  ((4 + 5 * c : ℕ) : ℝ≥0) * k *
                    (remainingRises h (Function.update s.1 i (f s.1 i)) : ℝ≥0) + k) =
              (3 * k) * (s.2.card : ℝ≥0) +
                ((4 + 5 * c : ℕ) : ℝ≥0) * k *
                  ((remainingRises h (Function.update s.1 i (f s.1 i)) : ℝ≥0) + 1) + k := by
            push_cast; ring
          calc ((4 + 2 * c : ℕ) : ℝ≥0) * k +
                ((3 * k) * ((s.2.erase i ∪ dep i).card : ℝ≥0) +
                  ((4 + 5 * c : ℕ) : ℝ≥0) * k *
                    (remainingRises h (Function.update s.1 i (f s.1 i)) : ℝ≥0) + k)
              ≤ ((4 + 2 * c : ℕ) : ℝ≥0) * k +
                ((3 * k) * ((s.2.card : ℝ≥0) + (c : ℝ≥0)) +
                  ((4 + 5 * c : ℕ) : ℝ≥0) * k *
                    (remainingRises h (Function.update s.1 i (f s.1 i)) : ℝ≥0) + k) :=
                add_le_add le_rfl (add_le_add (add_le_add h1 le_rfl) le_rfl)
            _ = (3 * k) * (s.2.card : ℝ≥0) +
                ((4 + 5 * c : ℕ) : ℝ≥0) * k *
                  ((remainingRises h (Function.update s.1 i (f s.1 i)) : ℝ≥0) + 1) + k := h3
            _ ≤ (3 * k) * (s.2.card : ℝ≥0) +
                ((4 + 5 * c : ℕ) : ℝ≥0) * k * (remainingRises h s.1 : ℝ≥0) + k :=
                add_le_add (add_le_add le_rfl h2) le_rfl
        calc iterationCost f dep cost s i + time
            ≤ ((4 + 2 * c : ℕ) : ℝ≥0) * k + worklistPotential c h k (nextState f dep s i) :=
              add_le_add hcost hrest
          _ ≤ worklistPotential c h k s := hpot_le
  -- Combine initialization cost with `worklistPotential c h k (⊥, Finset.univ)`.
  intro s time hrun
  have htime : time ≤ worklistPotential c h k (⊥, Finset.univ) := hpot_run _ _ _ hrun bot_le
  have hinit_le : ∑ i : ι, (cost.bottomInit i + cost.add i) ≤ 2 * (Fintype.card ι : ℝ≥0) := by
    calc ∑ i : ι, (cost.bottomInit i + cost.add i)
        ≤ ∑ _i : ι, ((1 : ℝ≥0) + 1) := Finset.sum_le_sum fun i _ => add_le_add (hinit i) (hadd i)
      _ = 2 * (Fintype.card ι : ℝ≥0) := by simp; ring
  have hU_bot : remainingRises h (⊥ : ι → L) ≤ Fintype.card ι * h := by
    unfold remainingRises
    calc ∑ j : ι, (h + 1 - latticeRank ((⊥ : ι → L) j))
        ≤ ∑ _j : ι, h := Finset.sum_le_sum fun j _ => by
          have h1 := (latticeRank_bounds hheight ((⊥ : ι → L) j)).1
          omega
      _ = Fintype.card ι * h := by simp
  have hn_r : (1 : ℝ≥0) ≤ (Fintype.card ι : ℝ≥0) := by exact_mod_cast hn
  have hh_r : (1 : ℝ≥0) ≤ (h : ℝ≥0) := by exact_mod_cast hh
  have hU_r : (remainingRises h (⊥ : ι → L) : ℝ≥0) ≤ (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) := by
    exact_mod_cast hU_bot
  have h1_le_nh : (1 : ℝ≥0) ≤ (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) := by
    simpa using mul_le_mul' hn_r hh_r
  have hn_le_nh : (Fintype.card ι : ℝ≥0) ≤ (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) := by
    simpa using mul_le_mul_of_nonneg_left hh_r (zero_le : (0 : ℝ≥0) ≤ Fintype.card ι)
  have hinit_nhk : 2 * (Fintype.card ι : ℝ≥0) ≤
      2 * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by
    calc 2 * (Fintype.card ι : ℝ≥0)
        ≤ 2 * ((Fintype.card ι : ℝ≥0) * (h : ℝ≥0)) :=
          mul_le_mul_of_nonneg_left hn_le_nh zero_le
      _ = 2 * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * 1 := by ring
      _ ≤ 2 * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k :=
          mul_le_mul_of_nonneg_left hk zero_le
  have hpot_bot : worklistPotential c h k ((⊥ : ι → L), (Finset.univ : Finset ι)) ≤
      ((8 + 5 * c : ℕ) : ℝ≥0) * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by
    unfold worklistPotential
    simp only [Finset.card_univ]
    have ht1 : (3 * k) * (Fintype.card ι : ℝ≥0) ≤
        3 * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by
      have h1 := mul_le_mul_of_nonneg_left hn_le_nh (zero_le : (0 : ℝ≥0) ≤ 3 * k)
      calc (3 * k) * (Fintype.card ι : ℝ≥0)
          ≤ (3 * k) * ((Fintype.card ι : ℝ≥0) * (h : ℝ≥0)) := h1
        _ = 3 * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by ring
    have ht2 : ((4 + 5 * c : ℕ) : ℝ≥0) * k * (remainingRises h (⊥ : ι → L) : ℝ≥0) ≤
        ((4 + 5 * c : ℕ) : ℝ≥0) * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by
      have h2 := mul_le_mul_of_nonneg_left hU_r (zero_le : (0 : ℝ≥0) ≤ ((4 + 5 * c : ℕ) : ℝ≥0) * k)
      calc ((4 + 5 * c : ℕ) : ℝ≥0) * k * (remainingRises h (⊥ : ι → L) : ℝ≥0)
          ≤ ((4 + 5 * c : ℕ) : ℝ≥0) * k * ((Fintype.card ι : ℝ≥0) * (h : ℝ≥0)) := h2
        _ = ((4 + 5 * c : ℕ) : ℝ≥0) * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by ring
    have ht3 : k ≤ 1 * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by
      have h3 := mul_le_mul_of_nonneg_right h1_le_nh (zero_le : (0 : ℝ≥0) ≤ k)
      simpa [mul_assoc] using h3
    calc (3 * k) * (Fintype.card ι : ℝ≥0) +
          ((4 + 5 * c : ℕ) : ℝ≥0) * k * (remainingRises h (⊥ : ι → L) : ℝ≥0) + k
        ≤ 3 * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k +
          ((4 + 5 * c : ℕ) : ℝ≥0) * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k +
          1 * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = ((8 + 5 * c : ℕ) : ℝ≥0) * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by
          push_cast; ring
  have hsum_final := add_le_add (hinit_le.trans hinit_nhk) (htime.trans hpot_bot)
  have hcoef :
      2 * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k +
        ((8 + 5 * c : ℕ) : ℝ≥0) * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k =
      ((10 + 5 * c : ℕ) : ℝ≥0) * (Fintype.card ι : ℝ≥0) * (h : ℝ≥0) * k := by
    push_cast; ring
  exact hsum_final.trans_eq hcoef

end Cslib.StaticAnalysis.WorkList
