/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.Basic
public import MathlibExt.LinearAlgebra.BoundedMatrix.BoundedUnits
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-!
# Bounded integer units over Euclidean spaces

The iterated products of the line are bi-Lipschitz equivalent to Euclidean spaces. So for a locally
finite family of points of a Euclidean space of positive dimension every bounded integer matrix with
a bounded two-sided inverse is a product of bounded elementary matrices, after adding an identity
block and up to a bounded permutation.
-/

@[expose] public section

open Set Filter Topology Module Function

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

variable {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] {R : Type}

-- Bounded matrices under a Lipschitz map.
private theorem IsBoundedMatrix.lipschitz [Ring R] {ι κ : Type*} {p : ι → X} {q : κ → X}
    {A : Matrix ι κ R}
    (h : IsBoundedMatrix p q A) {f : X → Y} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x x', dist (f x) (f x') ≤ K * dist x x') :
    IsBoundedMatrix (f ∘ p) (f ∘ q) A := by
  obtain ⟨d, hd⟩ := h
  exact ⟨K * d, fun i k hik => (hf _ _).trans (mul_le_mul_of_nonneg_left (hd i k hik) hK)⟩

-- Products of bounded elementary matrices under a Lipschitz map.
private theorem IsElementaryProduct.lipschitz [Ring R] {ι : Type*} [DecidableEq ι] {p : ι → X}
    {A : Matrix ι ι R}
    (h : IsElementaryProduct p A) {f : X → Y} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x x', dist (f x) (f x') ≤ K * dist x x') :
    IsElementaryProduct (f ∘ p) A := by
  induction h with
  | one => exact .one
  | mul h1 _ ih => exact .mul ⟨IsBoundedMatrix.lipschitz h1.1 hK hf, h1.2⟩ ih

-- The algebraic hypothesis is invariant under bi-Lipschitz bijections.
private theorem UnitsStablyMonomial.of_equiv [Ring R] (h : UnitsStablyMonomial X R)
    (e : X ≃ Y) {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ x x', dist (e x) (e x') ≤ K * dist x x')
    (he' : ∀ y y', dist (e.symm y) (e.symm y') ≤ K * dist y y') :
    UnitsStablyMonomial Y R := by
  classical
  intro ι p A hp hA
  obtain ⟨hA1, B, hB, h1, h2⟩ := hA
  have hp' : LocallyFiniteFamily (e.symm ∘ p) := fun x r => (hp (e x) (K * r)).subset fun i hi => by
    have h3 := he (e.symm (p i)) x
    rw [e.apply_symm_apply] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hi hK)
  obtain ⟨κ, q, σ, d, hq, hd, hE⟩ := h ι (e.symm ∘ p) A hp'
    ⟨IsBoundedMatrix.lipschitz hA1 hK he', B, IsBoundedMatrix.lipschitz hB hK he', h1, h2⟩
  have hs : e ∘ Sum.elim (e.symm ∘ p) q = Sum.elim p (e ∘ q) := by
    funext x
    rcases x with i | k
    · exact e.apply_symm_apply _
    · rfl
  refine ⟨κ, e ∘ q, σ, K * d, fun y r => (hq (e.symm y) (K * r)).subset fun k hk => ?_, fun x =>
    ?_, ?_⟩
  · have h3 := he' (e (q k)) y
    rw [e.symm_apply_apply] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hk hK)
  · rw [← hs]
    exact (he _ _).trans (mul_le_mul_of_nonneg_left (hd x) hK)
  · rw [← hs]
    exact IsElementaryProduct.lipschitz hE hK he

-- The iterated products of the line are Euclidean spaces.
theorem exists_lineTower_equiv (n : ℕ) : let _ := (LineTower n).2
    ∃ (e : (LineTower n).1 ≃ Amb n) (K : ℝ), 0 ≤ K ∧ (∀ x x', dist (e x) (e x') ≤ K * dist x x') ∧
      ∀ y y', dist (e.symm y) (e.symm y') ≤ K * dist y y' := by
  induction n with
  | zero =>
    intro _
    refine ⟨⟨fun _ => 0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩, 0, le_rfl,
      fun x x' => ?_, fun y y' => ?_⟩
    · rw [zero_mul]
      exact (dist_self _).le
    · rw [zero_mul]
      exact (dist_self _).le
  | succ n ih =>
    let _ := (LineTower n).2
    obtain ⟨e, K, hK, h1, h2⟩ := ih
    have hdim : finrank ℝ (Amb n × ℝ) = finrank ℝ (Amb (n + 1)) := by simp
    let L : (Amb n × ℝ) ≃L[ℝ] Amb (n + 1) := ContinuousLinearEquiv.ofFinrankEq hdim
    let K₁ : ℝ := max K 1
    let K₂ : ℝ := max ‖(L : Amb n × ℝ →L[ℝ] Amb (n + 1))‖ ‖(L.symm : Amb (n + 1) →L[ℝ] Amb n × ℝ)‖
    have hK₁ : 0 ≤ K₁ := hK.trans (le_max_left _ _)
    have hK₂ : 0 ≤ K₂ := (norm_nonneg _).trans (le_max_left _ _)
    have h3 : ∀ x x', dist (L x) (L x') ≤ K₂ * dist x x' := fun x x' => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((L : Amb n × ℝ →L[ℝ] Amb (n + 1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h4 : ∀ x x', dist (L.symm x) (L.symm x') ≤ K₂ * dist x x' := fun x x' => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((L.symm : Amb (n + 1) →L[ℝ] Amb n × ℝ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    let e' : (LineTower n).1 × ℝ ≃ Amb n × ℝ := e.prodCongr (Equiv.refl ℝ)
    have h5 : ∀ x x', dist (e' x) (e' x') ≤ K₁ * dist x x' := fun x x' => by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le ?_ ?_
      · exact (h1 _ _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg hK₁)
      · exact (one_mul (dist x.2 x'.2)).symm.le.trans
          (mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg hK₁)
    have h6 : ∀ x x', dist (e'.symm x) (e'.symm x') ≤ K₁ * dist x x' := fun x x' => by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le ?_ ?_
      · exact (h2 _ _).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg hK₁)
      · exact (one_mul (dist x.2 x'.2)).symm.le.trans
          (mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg hK₁)
    refine ⟨e'.trans L.toEquiv, K₂ * K₁, mul_nonneg hK₂ hK₁, fun x x' => ?_, fun y y' => ?_⟩
    · refine (h3 (e' x) (e' x')).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h5 x x') hK₂
    · refine (h6 (L.symm y) (L.symm y')).trans ?_
      rw [mul_comm K₂ K₁, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h4 y y') hK₁

-- Bounded integer units over Euclidean spaces of positive dimension are products of bounded
-- elementary matrices, stably and up to a bounded permutation.
theorem unitsStablyMonomial_euc (n : ℕ) (hn : 0 < n) : UnitsStablyMonomial (Amb n) ℤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add]
  let _ := (LineTower (k + 1)).2
  obtain ⟨e, K, hK, h1, h2⟩ := exists_lineTower_equiv (k + 1)
  exact UnitsStablyMonomial.of_equiv (units_tower k) e hK h1 h2

end MathlibExt.Topology.Annulus.Internal
