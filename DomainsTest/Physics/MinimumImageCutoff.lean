/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.MinimumImageCutoff

/-!
# Tests for `minimumImage_cutoffRestriction`

1. **Positive nonzero test**: on a 2D rectangular simulation box with edge lengths
   $L = (4, 6)$, `minimumImage_cutoffRestriction` computes $\lambda_1(\Lambda) = \min(4, 6) = 4$,
   and for $r_c = 1 < 4/2$ verifies that the periodic image $y + (4, 0)$ of $y = (-3, 0)$ lies
   at distance $1/2 \le r_c$ from $x = (1/2, 0)$ and is strictly closer than $y + 0$.
2. **Genuine negative boundary test**: dropping only `r_c < sInf (Set.range L) / 2` by taking
   the boundary value $r_c = 2 = \lambda_1(\Lambda)/2$ on the same valid box $L = (4, 6)$,
   both images $y + 0$ and $y + (4, 0)$ lie at distance $2 \le r_c$ from $x = (2, 0)$ with
   $y = (0, 0)$, so the uniqueness and strict nearest-image conclusions fail.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Physics.MinimumImageCutoff

open WantedExt.Physics

/-- Rectangular box edge lengths $L = (4, 6)$ in $\mathbb{R}^2$. -/
def boxEdges : Fin 2 → ℝ := ![4, 6]

private lemma boxEdges_pos : ∀ i : Fin 2, 0 < boxEdges i := by
  intro i
  fin_cases i <;> simp [boxEdges]

private lemma boxEdges_sInf : sInf (Set.range boxEdges) = 4 := by
  have hne : (Set.range boxEdges).Nonempty := ⟨4, 0, by simp [boxEdges]⟩
  have hbdd : BddBelow (Set.range boxEdges) := ⟨4, by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp [boxEdges]
    · simp [boxEdges]; norm_num⟩
  apply le_antisymm
  · exact csInf_le hbdd ⟨0, by simp [boxEdges]⟩
  · refine le_csInf hne ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp [boxEdges]
    · simp [boxEdges]; norm_num

/-- Positive nonzero test: for the 2D rectangular box $L = (4, 6)$, the first minimum is $4$,
and for $r_c = 1 < 4 / 2$ the unique periodic image of $y = (-3, 0)$ within distance $1$ of
$x = (1/2, 0)$ is $y + (4, 0)$ (at distance $1/2$), strictly closer than $y + 0$. -/
theorem minimumImage_rectBox_positive :
    let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℤ (Set.range (fun i : Fin 2 => WithLp.toLp 2 (Pi.single i (boxEdges i))))
    ZLattice.firstMinimum Λ = 4 ∧
    dist (WithLp.toLp 2 (![(1 / 2 : ℝ), 0]))
        (WithLp.toLp 2 (![(-3 : ℝ), 0]) + WithLp.toLp 2 (Pi.single (0 : Fin 2) (4 : ℝ))) <
      dist (WithLp.toLp 2 (![(1 / 2 : ℝ), 0])) (WithLp.toLp 2 (![(-3 : ℝ), 0]) + 0) := by
  intro Λ
  have hthm := (minimumImage_cutoffRestriction 2 (by norm_num)).2 boxEdges boxEdges_pos
  have hfm : ZLattice.firstMinimum Λ = 4 := by
    rw [hthm.1, boxEdges_sInf]
  refine ⟨hfm, ?_⟩
  have hcut := hthm.2 1 (by norm_num) (by rw [boxEdges_sInf]; norm_num)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 / 2 : ℝ), 0])
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(-3 : ℝ), 0])
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single (0 : Fin 2) (4 : ℝ))
  have hv_mem : v ∈ Λ := Submodule.subset_span ⟨0, by simp [v, boxEdges]⟩
  have hv_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ v := by
    intro h0
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u.ofLp 0) h0
    simp [v] at h
  have hdist_v : dist x (y + v) ≤ 1 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(x - (y + v)).ofLp i‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp [x, y, v]
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  exact (hcut x y).2 v hv_mem hdist_v 0 Λ.zero_mem hv_ne

/-- Genuine negative boundary test: at the boundary cut-off $r_c = 2 = \lambda_1(\Lambda) / 2$
for the same valid box $L = (4, 6)$, the distinct lattice vectors $0$ and $(4, 0)$ both place
images of $y = (0, 0)$ at distance $2 \le r_c$ from $x = (2, 0)$, so the uniqueness conclusion
of `minimumImage_cutoffRestriction` fails. -/
theorem minimumImage_boundary_cutoff_fails :
    let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℤ (Set.range (fun i : Fin 2 => WithLp.toLp 2 (Pi.single i (boxEdges i))))
    ¬ (∀ x y : EuclideanSpace ℝ (Fin 2),
        ∀ v ∈ Λ, ∀ w ∈ Λ,
          dist x (y + v) ≤ sInf (Set.range boxEdges) / 2 →
          dist x (y + w) ≤ sInf (Set.range boxEdges) / 2 →
          v = w) := by
  intro Λ huniq
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(2 : ℝ), 0])
  let y : EuclideanSpace ℝ (Fin 2) := 0
  let v : EuclideanSpace ℝ (Fin 2) := 0
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single (0 : Fin 2) (4 : ℝ))
  have hw_mem : w ∈ Λ := Submodule.subset_span ⟨0, by simp [w, boxEdges]⟩
  have hdv : dist x (y + v) ≤ sInf (Set.range boxEdges) / 2 := by
    rw [boxEdges_sInf, dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(x - (y + v)).ofLp i‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp [x, y, v]
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  have hdw : dist x (y + w) ≤ sInf (Set.range boxEdges) / 2 := by
    rw [boxEdges_sInf, dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖(x - (y + w)).ofLp i‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp [x, y, w]
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  have heq : v = w := huniq x y v Λ.zero_mem w hw_mem hdv hdw
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u.ofLp 0) heq
  simp [v, w] at h0

end DomainsTest.Physics.MinimumImageCutoff
