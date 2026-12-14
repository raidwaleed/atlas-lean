/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.ZLattice.FirstAndLastMinimum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Cut-off restriction of the minimum image convention

This module proves `minimumImage_cutoffRestriction`, establishing the lattice cut-off restriction
for the minimum image convention in molecular dynamics and bounded-distance decoding:

1. For any discrete full-rank lattice $\Lambda \subset \mathbb{R}^d$ ($d \ge 1$), the first
   minimum $\lambda_1(\Lambda) = \inf\{\|v\| : v \in \Lambda \setminus \{0\}\}$ is strictly
   positive and attained by a nonzero lattice vector.
2. Whenever $0 < r_c < \lambda_1(\Lambda)/2$, the relative decoding radius satisfies
   $r_c / \lambda_1(\Lambda) < 1/2$, at most one periodic image $y + v$ ($v \in \Lambda$) lies
   in the closed ball $\overline{B}(x, r_c)$, and any image in that ball is strictly closer to
   $x$ than every other periodic image (excluding distance ties).
3. For a rectangular simulation box with positive edge lengths $L_1, \dots, L_d > 0$, the box
   lattice $\Lambda = \operatorname{span}_{\mathbb{Z}}\{L_i e_i\}$ has
   $\lambda_1(\Lambda) = \min_i L_i = \inf \operatorname{range} L$, so the same unique
   minimum-image property holds whenever $0 < r_c < (\min_i L_i)/2$.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Physics

private lemma cutoffImages_of_lower_bound {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    {lam r_c : ℝ} (hlam_lb : ∀ u ∈ Λ, u ≠ 0 → lam ≤ ‖u‖)
    (hr_lt : r_c < lam / 2) :
    ∀ x y : EuclideanSpace ℝ (Fin d),
      (∀ v ∈ Λ, ∀ w ∈ Λ,
        dist x (y + v) ≤ r_c → dist x (y + w) ≤ r_c → v = w) ∧
      (∀ v ∈ Λ, dist x (y + v) ≤ r_c → ∀ w ∈ Λ, w ≠ v →
        dist x (y + v) < dist x (y + w)) := by
  intro x y
  have htri_lam : ∀ v ∈ Λ, ∀ w ∈ Λ, w ≠ v →
      lam ≤ dist x (y + v) + dist x (y + w) := by
    intro v hv w hw hwv
    have hdiff_mem : w - v ∈ Λ := Λ.sub_mem hw hv
    have hdiff_ne : w - v ≠ 0 := sub_ne_zero.mpr hwv
    have h1 : lam ≤ ‖w - v‖ := hlam_lb (w - v) hdiff_mem hdiff_ne
    have h2 : ‖w - v‖ = dist (y + w) (y + v) := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub]
    have h3 : dist (y + w) (y + v) ≤ dist (y + w) x + dist x (y + v) := dist_triangle _ _ _
    rw [dist_comm (y + w) x] at h3
    linarith
  refine ⟨fun v hv w hw hdv hdw => ?_, fun v hv hdv w hw hwv => ?_⟩
  · by_contra hne
    have h := htri_lam v hv w hw (Ne.symm hne)
    linarith
  · have h := htri_lam v hv w hw hwv
    linarith

private lemma firstMinimum_pos_and_attained {d : ℕ} (hd : 0 < d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    0 < ZLattice.firstMinimum Λ ∧
      ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = ZLattice.firstMinimum Λ := by
  -- Since `d > 0` and `Λ` is a full-rank `ℤ`-lattice, `Λ` contains a nonzero vector `v₀`.
  have hrank : Module.finrank ℤ Λ = d := by
    rw [ZLattice.rank ℝ Λ]
    simp
  have hnt : Nontrivial Λ :=
    Module.nontrivial_of_finrank_pos (R := ℤ) (M := Λ) (by omega)
  obtain ⟨v₀_sub, hv₀_ne⟩ := exists_ne (0 : Λ)
  let v₀ : EuclideanSpace ℝ (Fin d) := v₀_sub.1
  have hv₀_mem : v₀ ∈ Λ := v₀_sub.2
  have hv₀_ne0 : v₀ ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
  -- Discreteness of `Λ` yields an isolating radius `ε > 0` around `0`.
  have hopen0 : IsOpen ({(0 : Λ)} : Set Λ) := isOpen_discrete _
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hopen0 0 rfl
  have hlb_eps : ∀ u ∈ Λ, u ≠ 0 → ε ≤ ‖u‖ := by
    intro u hu hu0
    by_contra hlt
    push Not at hlt
    have hmem : (⟨u, hu⟩ : Λ) ∈ Metric.ball (0 : Λ) ε := by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_zero_right] using hlt
    have heq : (⟨u, hu⟩ : Λ) = 0 := hε_ball hmem
    exact hu0 (congrArg Subtype.val heq)
  -- `Λ \ {0}` is closed in `EuclideanSpace ℝ (Fin d)`.
  have hΛ_closed : IsClosed (Λ : Set (EuclideanSpace ℝ (Fin d))) :=
    Λ.toAddSubgroup.isClosed_of_discreteTopology
  have hS_closed : IsClosed {u : EuclideanSpace ℝ (Fin d) | u ∈ Λ ∧ u ≠ 0} := by
    have heq : {u : EuclideanSpace ℝ (Fin d) | u ∈ Λ ∧ u ≠ 0} =
        (Λ : Set (EuclideanSpace ℝ (Fin d))) ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_compl_iff,
        Metric.mem_ball, dist_zero_right, not_lt]
      constructor
      · rintro ⟨hu, hu0⟩
        exact ⟨hu, hlb_eps u hu hu0⟩
      · rintro ⟨hu, hge⟩
        refine ⟨hu, fun h0 => ?_⟩
        rw [h0, norm_zero] at hge
        linarith
    rw [heq]
    exact hΛ_closed.inter Metric.isOpen_ball.isClosed_compl
  -- Intersecting with the compact closed ball of radius `‖v₀‖` gives a nonempty compact set.
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    {u | u ∈ Λ ∧ u ≠ 0} ∩ Metric.closedBall 0 ‖v₀‖
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖v₀‖).inter_left hS_closed
  have hK_nonempty : K.Nonempty :=
    ⟨v₀, ⟨hv₀_mem, hv₀_ne0⟩, by simp [Metric.mem_closedBall]⟩
  obtain ⟨v_min, hv_min_K, hv_min_isMin⟩ :=
    hK_compact.exists_isMinOn hK_nonempty continuous_norm.continuousOn
  have hv_min_le_all : ∀ u ∈ Λ, u ≠ 0 → ‖v_min‖ ≤ ‖u‖ := by
    intro u hu hu0
    by_cases hle : ‖u‖ ≤ ‖v₀‖
    · exact hv_min_isMin ⟨⟨hu, hu0⟩, by simpa [Metric.mem_closedBall] using hle⟩
    · push Not at hle
      have hv_le_v0 : ‖v_min‖ ≤ ‖v₀‖ := by
        simpa [Metric.mem_closedBall] using hv_min_K.2
      exact le_trans hv_le_v0 hle.le
  have hfm_eq : ZLattice.firstMinimum Λ = ‖v_min‖ := by
    unfold ZLattice.firstMinimum
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg u⟩
        ⟨v_min, hv_min_K.1, rfl⟩
    · refine le_csInf ⟨‖v_min‖, v_min, hv_min_K.1, rfl⟩ ?_
      rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
      exact hv_min_le_all u hu hu0
  have hfm_pos : 0 < ZLattice.firstMinimum Λ := by
    rw [hfm_eq]
    exact norm_pos_iff.mpr hv_min_K.1.2
  exact ⟨hfm_pos, v_min, hv_min_K.1.1, hv_min_K.1.2, hfm_eq.symm⟩

private lemma rect_firstMinimum_eq {d : ℕ} (hd : 0 < d) (L : Fin d → ℝ) (hL : ∀ i, 0 < L i) :
    let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℤ (Set.range (fun i : Fin d => WithLp.toLp 2 (Pi.single i (L i))))
    ZLattice.firstMinimum Λ = sInf (Set.range L) := by
  intro Λ
  let b : Fin d → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (Pi.single i (L i))
  have hb_norm : ∀ i : Fin d, ‖b i‖ = L i := by
    intro i
    have h1 : ‖b i‖ = ‖L i‖ := by
      simp [b]
    rw [h1, Real.norm_eq_abs, abs_of_pos (hL i)]
  have hrange_ne : (Set.range L).Nonempty := ⟨L ⟨0, hd⟩, ⟨0, hd⟩, rfl⟩
  have hrange_bdd : BddBelow (Set.range L) := ⟨0, by rintro _ ⟨i, rfl⟩; exact (hL i).le⟩
  have hΛ_lb : ∀ u ∈ Λ, u ≠ 0 → sInf (Set.range L) ≤ ‖u‖ := by
    intro u hu hu0
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨c, rfl⟩ := hu
    have hex : ∃ i : Fin d, c i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (by simp [hall])
    obtain ⟨i₀, hi₀⟩ := hex
    have hcoord : (∑ i : Fin d, c i • b i).ofLp i₀ = (c i₀ : ℝ) * L i₀ := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin d, (c i • b i).ofLp i₀ = if i = i₀ then (c i₀ : ℝ) * L i₀ else 0 := by
        intro i
        rw [WithLp.ofLp_smul, Pi.smul_apply, zsmul_eq_mul]
        by_cases h : i = i₀
        · subst h; simp [b]
        · simp [b, h]
      simp [hterm]
    have h1 : sInf (Set.range L) ≤ L i₀ := csInf_le hrange_bdd ⟨i₀, rfl⟩
    have h2 : L i₀ ≤ |(c i₀ : ℝ) * L i₀| := by
      rw [abs_mul, abs_of_pos (hL i₀)]
      have hc1 : (1 : ℝ) ≤ |(c i₀ : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hi₀
      nlinarith [hL i₀]
    have h3 : |(c i₀ : ℝ) * L i₀| ≤ ‖∑ i : Fin d, c i • b i‖ := by
      rw [← hcoord, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (∑ i : Fin d, c i • b i) i₀
    exact le_trans h1 (le_trans h2 h3)
  have hne_nz : ((fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) '' {x | x ∈ Λ ∧ x ≠ 0}).Nonempty := by
    let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨‖b i₀‖, b i₀, ⟨Submodule.subset_span ⟨i₀, rfl⟩, ?_⟩, rfl⟩
    intro h0
    have := hb_norm i₀
    rw [h0, norm_zero] at this
    linarith [hL i₀]
  unfold ZLattice.firstMinimum
  apply le_antisymm
  · refine le_csInf hrange_ne ?_
    rintro _ ⟨i, rfl⟩
    have hb_mem : b i ∈ Λ := Submodule.subset_span ⟨i, rfl⟩
    have hb_ne : b i ≠ 0 := by
      intro h0
      have := hb_norm i
      rw [h0, norm_zero] at this
      linarith [hL i]
    calc
      sInf ((fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) '' {x | x ∈ Λ ∧ x ≠ 0})
        ≤ ‖b i‖ := csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact norm_nonneg u⟩
            ⟨b i, ⟨hb_mem, hb_ne⟩, rfl⟩
      _ = L i := hb_norm i
  · refine le_csInf hne_nz ?_
    rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩
    exact hΛ_lb u hu hu0

/-- **Cut-off restriction of the minimum image convention.** Let `Λ` be a discrete,
full-rank lattice in Euclidean `d`-space, where `d ≥ 1`, and write `λ = ZLattice.firstMinimum Λ`.
The first minimum is positive and is attained by a nonzero lattice vector. For `r_c > 0` and
`r_c < λ / 2`, at most one periodic image `y + v`, with `v ∈ Λ`, lies in the closed ball of
radius `r_c` about `x`. If an image lies in that ball, it is strictly closer than every other
image, so it is the unique nearest image, including exclusion of distance ties.

The relative decoding radius `r_c / λ` is less than `1 / 2`; translating by `-y` gives the
bounded-distance problem with target `x - y`. For a rectangular box with positive edge lengths
`L i`, the lattice is the integer span of the coordinate vectors `L i • eᵢ`, its first minimum
is `minᵢ L i`, and the same conclusions hold when `r_c < (minᵢ L i) / 2`. The finite minimum
is written `sInf (Set.range L)`.

Sources: H. Bennett and C. Peikert, *Hardness of Bounded Distance Decoding on Lattices in
ℓₚ Norms*, CCC 2020, LIPIcs 169, Article 36, Section 1, p. 36:2,
doi:10.4230/LIPIcs.CCC.2020.36; GROMACS development team, *GROMACS Reference Manual*,
version 2026.4, Algorithms, “Periodic boundary conditions”, “Cut-off restrictions”. -/
public theorem minimumImage_cutoffRestriction (d : ℕ) (hd : 0 < d) :
    let cutoffImages : Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ → Prop := fun Λ r_c =>
      ∀ x y : EuclideanSpace ℝ (Fin d),
        (∀ v ∈ Λ, ∀ w ∈ Λ,
          dist x (y + v) ≤ r_c → dist x (y + w) ≤ r_c → v = w) ∧
        (∀ v ∈ Λ, dist x (y + v) ≤ r_c → ∀ w ∈ Λ, w ≠ v →
          dist x (y + v) < dist x (y + w))
    (∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
        [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      0 < ZLattice.firstMinimum Λ ∧
      (∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = ZLattice.firstMinimum Λ) ∧
      ∀ r_c : ℝ, 0 < r_c → r_c < ZLattice.firstMinimum Λ / 2 →
        r_c / ZLattice.firstMinimum Λ < 1 / 2 ∧ cutoffImages Λ r_c) ∧
    ∀ (L : Fin d → ℝ), (∀ i, 0 < L i) →
      let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
        Submodule.span ℤ (Set.range (fun i : Fin d => WithLp.toLp 2 (Pi.single i (L i))))
      ZLattice.firstMinimum Λ = sInf (Set.range L) ∧
      ∀ r_c : ℝ, 0 < r_c → r_c < sInf (Set.range L) / 2 → cutoffImages Λ r_c := by
  intro cutoffImages
  constructor
  · intro Λ _ _
    obtain ⟨hpos, hatt⟩ := firstMinimum_pos_and_attained hd Λ
    refine ⟨hpos, hatt, fun r_c _ hr_lt => ⟨?_, ?_⟩⟩
    · rw [div_lt_iff₀ hpos]
      linarith
    · refine cutoffImages_of_lower_bound Λ (fun u hu hu0 => ?_) hr_lt
      exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg w⟩ ⟨u, ⟨hu, hu0⟩, rfl⟩
  · intro L hL Λ
    have hfm : ZLattice.firstMinimum Λ = sInf (Set.range L) := rect_firstMinimum_eq hd L hL
    refine ⟨hfm, fun r_c _ hr_lt => ?_⟩
    refine cutoffImages_of_lower_bound Λ (fun u hu hu0 => ?_) hr_lt
    rw [← hfm]
    exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg w⟩ ⟨u, ⟨hu, hu0⟩, rfl⟩

end WantedExt.Physics
