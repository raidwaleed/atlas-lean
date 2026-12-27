/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.LeafLabellings
public import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics.Scales
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General phylogenetic networks with a fixed number of reticulations

Two errors control the counts: a pair of marks that fails separation, and a repetition
among the marks. The first is negligible by the one-reticulation normal count, the second
by the asymptotics of falling factorials. The leaf labelling comparison costs only a
fixed factor on the exceptional class.
-/

open Filter Asymptotics
open Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics

namespace WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted

noncomputable section

private abbrev order (k ℓ : ℕ) := 2 * ℓ + 2 * k - 1
private abbrev total (k ℓ : ℕ) := Nat.card (Regular k (order k ℓ))
private abbrev bad (k ℓ : ℕ) := Nat.card (Bad (Fin (order k ℓ)) (Index k))
private abbrev repeated (k ℓ : ℕ) := Nat.card (Collision (Fin (order k ℓ)) (Index k) ℓ)
private abbrev weight (k : ℕ) := 2 ^ k * (k.factorial : ℝ)
private abbrev mainTerm (k ℓ : ℕ) := regularScale ℓ (2 * k) / weight k
private abbrev labels (k ℓ : ℕ) := (ℓ.factorial : ℝ) / (order k ℓ).factorial

private theorem codes_scale {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) :
    (totalCodes ℓ r : ℝ) = regularScale ℓ r := by
  have h := codes_factorial (I := Fin r) (n := 2 * ℓ + r - 1) hℓ (by rw [Fintype.card_fin]; omega)
  unfold regularScale totalCodes
  dsimp only
  rw [eq_div_iff (by positivity)]
  exact_mod_cast h

private theorem total_scale (k : ℕ) :
    (fun ℓ => (total k ℓ : ℝ)) =ᶠ[atTop] fun ℓ => regularScale ℓ (2 * k) := by
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hc : Fintype.card (Index k) = 2 * k := by simp [Index, two_mul]
  have hn : order k ℓ + 1 = 2 * ℓ + Fintype.card (Index k) := by unfold order; omega
  unfold total Regular
  rw [codes_eq hℓ hn, hc, codes_scale hℓ]

private theorem negligible {x r u v b : ℕ → ℕ}
    (hp : ∀ᶠ i in atTop, 0 < b i)
    (hs : (fun i => (v i : ℝ) - u i) =o[atTop] (fun i => (b i : ℝ)))
    (hx : ∀ᶠ i in atTop, x i * b i ≤ r i * (u i - v i)) :
    (fun i => (x i : ℝ)) =o[atTop] (fun i => (r i : ℝ)) := by
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [hp, hs.bound hε, hx] with i hi he hb
  rw [Real.norm_natCast] at he
  rw [Real.norm_natCast, Real.norm_natCast]
  have hd : ((u i - v i : ℕ) : ℝ) ≤ ε * b i := by
    by_cases hv : v i ≤ u i
    · rw [Nat.cast_sub hv, ← neg_sub, ← abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hv))]
      exact he
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
      positivity
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hi : (0 : ℝ) < b i)
  calc
    _ ≤ (r i : ℝ) * (↑(u i - v i) : ℝ) := by exact_mod_cast hb
    _ ≤ (r i : ℝ) * (ε * b i) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

private theorem bad_small (k : ℕ) :
    (fun ℓ => (bad k ℓ : ℝ)) =o[atTop] (fun ℓ => (total k ℓ : ℝ)) := by
  have he : (fun ℓ => (pairLower ℓ : ℝ)) ~[atTop] (fun ℓ => (totalCodes ℓ 2 : ℝ)) := by
    apply (normal_equiv.congr_left (Eventually.of_forall fun ℓ => by simp [pairLower])).congr_right
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact (codes_scale hℓ).symm
  have h : (fun ℓ => (bad k ℓ : ℝ)) =o[atTop] (fun ℓ => (((2 * k) ^ 2 * total k ℓ : ℕ) : ℝ)) := by
    refine negligible (u := fun ℓ => totalCodes ℓ 2) (v := pairLower) (b := fun ℓ => totalCodes ℓ 2)
      ?_ he.isLittleO ?_
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ using total_pos hℓ 2
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hc : Fintype.card (Index k) = 2 * k := by simp [Index, two_mul]
      have b := bad_bound (I := Index k) (n := order k ℓ) hℓ (by unfold order; omega)
      rw [hc] at b
      exact b
  simp only [Nat.cast_mul] at h
  exact h.of_const_mul_right

private theorem repeated_ratio (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let b := order k ℓ - ℓ
    repeated k ℓ * b.descFactorial (2 * k) ≤
      total k ℓ * (b ^ (2 * k) - b.descFactorial (2 * k)) := by
  intro b
  have hc : Fintype.card (Index k) = 2 * k := by simp [Index, two_mul]
  have hn : Fintype.card (Fin (order k ℓ)) + 1 = 2 * ℓ + Fintype.card (Index k) := by
    rw [Fintype.card_fin, hc]
    unfold order
    omega
  have a := card_codes hn
  have d := card_collision_le (Fin (order k ℓ)) (Index k) ℓ
  rw [Fintype.card_fin, hc] at a d
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (ℓ - 1) by positivity)
  rw [mul_right_comm, mul_right_comm (total k ℓ)]
  change total k ℓ * 2 ^ (ℓ - 1) = _ at a
  rw [a]
  refine (Nat.mul_le_mul_right _ d).trans_eq ?_
  unfold b
  ring

private theorem repeated_small (k : ℕ) :
    (fun ℓ => (repeated k ℓ : ℝ)) =o[atTop] (fun ℓ => (total k ℓ : ℝ)) := by
  let b := fun ℓ => order k ℓ - ℓ
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with ℓ hℓ
    unfold b order
    omega
  have he := (isEquivalent_descFactorial (2 * k)).comp_tendsto hb
  refine negligible (u := fun ℓ => b ℓ ^ (2 * k)) (v := fun ℓ => (b ℓ).descFactorial (2 * k))
    (b := fun ℓ => (b ℓ).descFactorial (2 * k)) ?_ ?_ ?_
  · filter_upwards [hb.eventually (eventually_ge_atTop (2 * k))] with ℓ hℓ
    exact Nat.descFactorial_pos.mpr hℓ
  · simp only [Nat.cast_pow]
    exact he.isLittleO.trans_isEquivalent he.symm
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ using repeated_ratio k ℓ hℓ

private theorem tc_main {k : ℕ} (hk : 1 ≤ k) :
    (fun ℓ => (vertexCount k (order k ℓ) TreeChild : ℝ)) ~[atTop] mainTerm k := by
  have he : (fun ℓ => (vertexCount k (order k ℓ) TreeChild : ℝ) * weight k) ~[atTop]
      (fun ℓ => (total k ℓ : ℝ)) := by
    apply IsLittleO.isEquivalent
    refine IsBigO.trans_isLittleO (isBigO_of_le _ ?_) (bad_small k)
    intro ℓ
    obtain ⟨h₁, h₂⟩ := tree_child_bounds hk (order k ℓ)
    have hu : (vertexCount k (order k ℓ) TreeChild : ℝ) * weight k ≤ total k ℓ := by
      unfold weight
      exact_mod_cast h₁
    have hl : (total k ℓ : ℝ) ≤ (vertexCount k (order k ℓ) TreeChild : ℝ) * weight k + bad k ℓ := by
      unfold weight
      exact_mod_cast h₂
    rw [Pi.sub_apply, Real.norm_natCast, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith
  have h := (he.congr_right (total_scale k)).div (IsEquivalent.refl (u := fun _ => weight k))
  have hw : weight k ≠ 0 := by unfold weight; positivity
  exact h.congr_left (Eventually.of_forall fun ℓ => mul_div_cancel_right₀ _ hw)

private theorem exceptional_small {k : ℕ} (hk : 1 ≤ k) :
    (fun ℓ => (vertexCount k (order k ℓ) Exceptional : ℝ)) =o[atTop] mainTerm k := by
  have e := ((bad_small k).add (repeated_small k)).trans_isEquivalent
    (total_scale k).isEquivalent
  have hw : (weight k)⁻¹ ≠ 0 := by unfold weight; positivity
  have h := IsLittleO.const_mul_right hw e
  rw [show mainTerm k = (fun ℓ => (weight k)⁻¹ * regularScale ℓ (2 * k)) by
    funext ℓ; rw [mainTerm, div_eq_mul_inv, mul_comm]]
  refine (isBigO_of_le _ ?_).trans_isLittleO h
  intro ℓ
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast exceptional_bound hk (show order k ℓ + 1 = 2 * ℓ + 2 * k by unfold order; omega)

private theorem leaf_main {k : ℕ} (hk : 1 ≤ k) :
    (fun ℓ => (leafCount k ℓ TreeChild : ℝ)) ~[atTop] leafScale k (coeff k) := by
  refine (((IsEquivalent.refl (u := labels k)).mul (tc_main hk)).trans
    (leaf_equiv k hk)).congr_left ?_
  refine Eventually.of_forall fun ℓ => ?_
  rw [Pi.mul_apply, labels, div_mul_eq_mul_div, div_eq_iff (by positivity), mul_comm]
  dsimp only
  exact_mod_cast (leaf_tree k ℓ).symm

private theorem leaf_small {k : ℕ} (hk : 1 ≤ k) :
    (fun ℓ => (leafCount k ℓ Exceptional : ℝ)) =o[atTop] leafScale k (coeff k) := by
  have he := ((isBigO_refl (labels k) atTop).mul_isLittleO (exceptional_small hk))
    |>.trans_isEquivalent (leaf_equiv k hk)
  refine (isBigO_of_le _ ?_).trans_isLittleO (he.const_mul_left ((2 * k).factorial : ℝ))
  intro ℓ
  unfold labels
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_comm ((↑(2 * k).factorial) : ℝ), mul_comm (ℓ.factorial : ℝ)]
  exact_mod_cast leaf_exceptional k ℓ

private theorem all_sizes (k : ℕ) {f g : ℕ → ℝ}
    (he : ∀ n, Even n → f n = 0 ∧ g n = 0)
    (ho : (fun ℓ => f (order k ℓ)) =o[atTop] (fun ℓ => g (order k ℓ))) :
    f =o[atTop] g := by
  refine IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨m, hm⟩ := eventually_atTop.mp (ho.bound hε)
  filter_upwards [eventually_ge_atTop (2 * m + 2 * k)] with n hn
  rcases Nat.even_or_odd n with h | h
  · rw [(he n h).1, (he n h).2, norm_zero, mul_zero]
  · have hodd := Nat.odd_iff.mp h
    have eq : order k (n / 2 + 1 - k) = n := by unfold order; omega
    simpa only [eq] using hm (n / 2 + 1 - k) (by omega)

private theorem vertex_main {k : ℕ} (hk : 1 ≤ k) :
    (fun n => (vertexCount k n TreeChild : ℝ)) ~[atTop] vertexScale k (coeff k) := by
  apply IsLittleO.isEquivalent
  refine all_sizes k (fun n hn => ?_) ((tc_main hk).trans (vertex_equiv k hk)).isLittleO
  simp [vertex_even _ _ hn, vertexScale, hn.neg_one_pow]

private theorem vertex_small {k : ℕ} (hk : 1 ≤ k) :
    (fun n => (vertexCount k n Exceptional : ℝ)) =o[atTop] vertexScale k (coeff k) := by
  refine all_sizes k (fun n hn => ?_)
    ((exceptional_small hk).trans_isEquivalent (vertex_equiv k hk))
  simp [vertex_even _ _ hn, vertexScale, hn.neg_one_pow]

/-- For each fixed `k ≥ 1`, the general vertex-labelled and leaf-labelled binary rooted
phylogenetic network counts have the stated asymptotics with shared positive constants `d k`,
where `d 1 = sqrt 2 / 4`, `d 2 = sqrt 2 / 32` and `d 3 = sqrt 2 / 384`.
General networks impose no tree-child or simplicity restriction. Both counts have the same
leading terms, including their exponential and polynomial orders, as tree-child networks;
networks failing tree-child or having parallel edges are negligible on these scales.
The vertex-labelled parity factor is retained on all natural sizes using `IsEquivalent`,
rather than dividing by a term that vanishes at even sizes.

Sources: M. Mansouri, "Counting general phylogenetic networks", Australasian Journal of
Combinatorics 83 (2022), 40–86, https://ajc.maths.uq.edu.au/v83.p040;
arXiv:2005.14547 (2020), Section 1, Theorems 1–2 and the skeleton-decomposition and
singularity-analysis sections, https://doi.org/10.48550/arXiv.2005.14547. -/
public theorem generalNetworkCount_isEquivalent :
    ∃ d : ℕ → ℝ,
      d 1 = Real.sqrt 2 / 4 ∧ d 2 = Real.sqrt 2 / 32 ∧ d 3 = Real.sqrt 2 / 384 ∧
      ∀ k : ℕ, 1 ≤ k →
        0 < d k ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ => (vertexCount k n (fun _ => True) : ℝ)) (vertexScale k (d k)) ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun ℓ : ℕ => (leafCount k ℓ (fun _ => True) : ℝ)) (leafScale k (d k)) ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ => (vertexCount k n TreeChild : ℝ)) (vertexScale k (d k)) ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun ℓ : ℕ => (leafCount k ℓ TreeChild : ℝ)) (leafScale k (d k)) ∧
        Asymptotics.IsLittleO Filter.atTop
          (fun n : ℕ => (vertexCount k n Exceptional : ℝ)) (vertexScale k (d k)) ∧
        Asymptotics.IsLittleO Filter.atTop
          (fun ℓ : ℕ => (leafCount k ℓ Exceptional : ℝ)) (leafScale k (d k)) := by
  refine ⟨coeff, by norm_num [coeff, Nat.factorial], by norm_num [coeff, Nat.factorial],
    by norm_num [coeff, Nat.factorial], fun k hk => ?_⟩
  refine ⟨by unfold coeff; positivity, ?_, ?_, vertex_main hk, leaf_main hk, vertex_small hk,
    leaf_small hk⟩
  · apply ((vertex_main hk).add_isLittleO (vertex_small hk)).congr_left
    exact Eventually.of_forall fun n => by simp [vertex_split]
  · apply ((leaf_main hk).add_isLittleO (leaf_small hk)).congr_left
    exact Eventually.of_forall fun ℓ => by simp [leaf_split]

end
end WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted
