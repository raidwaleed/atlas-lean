/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.CochranIndependence
public import MathlibExt.Probability.Distributions.CochranTheorem
public import MathlibExt.Probability.Distributions.SnedecorF

/-!
# One-way analysis of variance: chi-square laws and the `F` test

For i.i.d. `N(μ, v)` observations labelled by groups (all groups nonempty, `v ≠ 0`), under the
null hypothesis of equal group means:

* `ProbabilityTheory.hasLaw_sumSqBetween_div`: `SSB / v ~ χ²_{G-1}` when `G ≥ 2`;
* `ProbabilityTheory.hasLaw_sumSqWithin_div`: `SSW / v ~ χ²_{n-G}` when `n > G`;
* `ProbabilityTheory.hasLaw_oneWay_ANOVA_F`: `((SSB / v) / (G - 1)) / ((SSW / v) / (n - G))
  ~ F(G-1, n-G)`, the standardized ratio;
* `ProbabilityTheory.hasLaw_oneWay_ANOVA_F_varianceFree`: the observable statistic
  `(SSB / (G - 1)) / (SSW / (n - G)) ~ F(G-1, n-G)`, free of the unknown variance `v`.

The sums of squares are quadratic forms `Zᵀ P_B Z` and `Zᵀ P_W Z` of the standardized vector in
the symmetric idempotents built from group averaging and grand-mean centering; their ranks are
`G - 1` and `n - G`. Independence is `indepFun_sumSqBetween_sumSqWithin`, and the ratio law is
`map_div_chiSquare_eq_snedecorF`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

@[expose] public section

open MeasureTheory Matrix Finset

private theorem hasLaw_std {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => fun i => (X ω i - m0) / Real.sqrt (v : ℝ))
      (Measure.pi fun _ : ι => gaussianReal 0 1) μ := by
  have h : HasLaw (fun x : ℝ => (x - m0) / √(v : ℝ)) (gaussianReal 0 1) (gaussianReal m0 v) := by
    convert gaussianReal_div_const (gaussianReal_sub_const .fun_id m0) √(v : ℝ) using 2
    · simp
    · ext
      simp [hv]
  exact (measurePreserving_pi _ _ fun _ => h.measurePreserving (by fun_prop)).fun_comp_hasLaw hX

/-- For a grouping `grp : ι → G` with finite index type `ι` and decidable equality on `G`, if
every group is nonempty, then the cardinality of the fiber over `g`, cast to `ℝ`, is nonzero. -/
private theorem card_fiber_ne_zero {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (g : G) :
    ((#{i | grp i = g} : ℕ) : ℝ) ≠ 0 := by
  obtain ⟨i0, hi0⟩ := hne g
  exact_mod_cast Finset.card_ne_zero.mpr ⟨i0, by simp [hi0]⟩

/-- For a grouping `grp : ι → G` with finite index type `ι` and decidable equality on `G`, if
every group is nonempty, then the mean over the group `g` of a quantity `c (grp i)` that depends
only on the group is `c g`. -/
private theorem groupMean_comp {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (c : G → ℝ) (g : G) :
    groupMean grp (fun i => c (grp i)) g = c g := by
  rw [groupMean, Finset.sum_congr rfl (g := fun _ => c g) (by simp +contextual), Finset.sum_const,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (card_fiber_ne_zero grp hne g)]

private noncomputable def cellMat {ι G : Type*} [Fintype ι] [DecidableEq G] (grp : ι → G) :
    Matrix ι ι ℝ :=
  fun i j => if grp j = grp i then ((#{k | grp k = grp i} : ℕ) : ℝ)⁻¹ else 0

private theorem cellMat_mulVec {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (x : ι → ℝ) (i : ι) :
    (cellMat grp *ᵥ x) i = groupMean grp x (grp i) := by
  simp only [Matrix.mulVec, dotProduct, cellMat, ite_mul, zero_mul, ← Finset.sum_filter,
    ← Finset.mul_sum, groupMean, div_eq_inv_mul]

/-- For a grouping `grp : ι → G` with finite index type `ι` and decidable equality on `G`, if
every group is nonempty, then the group-averaging matrix fixes the all-ones vector. -/
private theorem cellMat_mulVec_one {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) : cellMat grp *ᵥ 1 = 1 :=
  funext fun i => (cellMat_mulVec grp 1 i).trans (groupMean_comp grp hne (fun _ => 1) (grp i))

/-- For a grouping `grp : ι → G` with finite index type `ι` and decidable equality on `G`, if
every group is nonempty, then the group-averaging matrix is symmetric and idempotent. -/
private theorem isStarProjection_cellMat {ι G : Type*} [Fintype ι] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) : IsStarProjection (cellMat grp) where
  isIdempotentElem := Matrix.ext fun i j => (cellMat_mulVec grp _ i).trans <|
    groupMean_comp grp hne (fun g => if grp j = g then ((#{k | grp k = g} : ℕ) : ℝ)⁻¹ else 0) _
  isSelfAdjoint := by
    ext i j
    by_cases h : grp i = grp j <;> simp [Matrix.star_apply, cellMat, h, Ne.symm]

open LinearMap in
private theorem rank_eq_of_idem_of_trace {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hAA : A * A = A) {n : ℕ} (htr : A.trace = n) : A.rank = n := by
  classical
  have h : IsIdempotentElem A.mulVecLin := (mulVecLin_mul A A).symm.trans (congrArg mulVecLin hAA)
  have hr : (A.rank : ℝ) = A.trace := by
    rw [← Matrix.finrank_range_mulVecLin]
    exact h.isProj_range.trace.symm.trans (trace_toLin'_eq A)
  exact Nat.cast_injective (hr.trans htr)

private theorem trace_cellMat {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) : (cellMat grp).trace = (Fintype.card G : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, cellMat, ↓reduceIte]
  rw [← Finset.sum_fiberwise' Finset.univ grp fun g => ((#{k | grp k = g} : ℕ) : ℝ)⁻¹]
  simp [card_fiber_ne_zero grp hne]

/-- Let `X` be a random vector indexed by a finite type, with i.i.d. `N(m₀, v)` coordinates under
`μ`, where `v ≠ 0`. If the real matrix `M` is symmetric and idempotent, maps the all-ones vector
to `0` and has trace `n`, where `n` is a positive integer, then `‖M X‖² / v ~ χ²_n`. -/
private theorem hasLaw_sum_sq_mulVec_div {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ)
    {M : Matrix ι ι ℝ} (hM : IsStarProjection M) (hM1 : M *ᵥ 1 = 0)
    {n : ℕ} (hn : 0 < n) (htr : M.trace = n) :
    HasLaw (fun ω => (∑ i, (M *ᵥ X ω) i ^ 2) / (v : ℝ)) (chiSquareMeasure n) μ := by
  have hrank : M.rank = n := rank_eq_of_idem_of_trace hM.isIdempotentElem htr
  have hT : Mᵀ = M := hM.isSelfAdjoint
  have hlaw : HasLaw (fun z : ι → ℝ => z ⬝ᵥ M *ᵥ z) (chiSquareMeasure M.rank)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    ⟨by fun_prop, pi_gaussianReal_map_dotProduct_mulVec hM.isSelfAdjoint hM.isIdempotentElem
      (hrank ▸ hn)⟩
  rw [← hrank]
  convert hlaw.fun_comp (hasLaw_std hv hX) using 2 with ω
  have hZ : (fun i => (X ω i - m0) / √(v : ℝ)) = (√(v : ℝ))⁻¹ • (X ω - m0 • 1) := by
    ext i
    simp [div_eq_inv_mul]
  conv_rhs => rw [← hM.isIdempotentElem.eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hT, hZ, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
    hM1, smul_zero, sub_zero, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt v.coe_nonneg]
  simp [dotProduct, pow_two, div_eq_inv_mul]

end

end ProbabilityTheory

namespace ProbabilityTheory

@[expose] public section


open MeasureTheory

/-- Between-group sum of squares `SSB = ∑ᵢ (x̄_{grp i} - x̄)²`. -/
noncomputable def sumSqBetween {ι G : Type*} [Fintype ι] [DecidableEq G] (grp : ι → G)
    (x : ι → ℝ) : ℝ :=
  ∑ i, (groupMean grp x (grp i) - (∑ j, x j) / Fintype.card ι) ^ 2

/-- Within-group sum of squares `SSW = ∑ᵢ (xᵢ - x̄_{grp i})²`. -/
noncomputable def sumSqWithin {ι G : Type*} [Fintype ι] [DecidableEq G] (grp : ι → G)
    (x : ι → ℝ) : ℝ :=
  ∑ i, (x i - groupMean grp x (grp i)) ^ 2

/-- **Between-group chi-square law**: under `H₀` (all group means equal) with i.i.d. `N(μ, v)`
observations, `v ≠ 0`, and all groups nonempty, `SSB / v ~ χ²_{G-1}`. -/
theorem hasLaw_sumSqBetween_div {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hG : 2 ≤ Fintype.card G)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => sumSqBetween grp (X ω) / (v : ℝ))
      (chiSquareMeasure (Fintype.card G - 1)) μ := by
  have hle : Fintype.card G ≤ Fintype.card ι := Fintype.card_le_of_surjective grp hne
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hne' (g : Unit) : ∃ _ : ι, () = g := ⟨Classical.arbitrary ι, rfl⟩
  have hM : IsStarProjection (cellMat grp - cellMat fun _ => ()) :=
    (isStarProjection_cellMat _ hne').sub_of_mul_eq_right (isStarProjection_cellMat grp hne) <|
      Matrix.ext fun i _ => (cellMat_mulVec grp _ i).trans (groupMean_comp grp hne (fun _ => _) _)
  have h := hasLaw_sum_sq_mulVec_div hv hX hM
    (by rw [Matrix.sub_mulVec, cellMat_mulVec_one grp hne, cellMat_mulVec_one _ hne', sub_self])
    (n := Fintype.card G - 1) (by omega)
    (by rw [Matrix.trace_sub, trace_cellMat grp hne, trace_cellMat _ hne', Nat.cast_sub (by omega),
      Fintype.card_unit])
  unfold sumSqBetween
  simpa [Matrix.sub_mulVec, cellMat_mulVec, groupMean] using h

/-- **Within-group chi-square law**: under the same hypotheses with `n > G`,
`SSW / v ~ χ²_{n-G}`. -/
theorem hasLaw_sumSqWithin_div {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hι : Fintype.card G < Fintype.card ι)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => sumSqWithin grp (X ω) / (v : ℝ))
      (chiSquareMeasure (Fintype.card ι - Fintype.card G)) μ := by
  classical
  have h := hasLaw_sum_sq_mulVec_div hv hX (isStarProjection_cellMat grp hne).one_sub
    (by rw [Matrix.sub_mulVec, cellMat_mulVec_one grp hne, Matrix.one_mulVec, sub_self])
    (n := Fintype.card ι - Fintype.card G) (by omega)
    (by rw [Matrix.trace_sub, Matrix.trace_one, trace_cellMat grp hne, Nat.cast_sub hι.le])
  unfold sumSqWithin
  simpa [Matrix.sub_mulVec, cellMat_mulVec] using h

/-- **One-way ANOVA `F` test**: under `H₀`, with the `n` observations i.i.d. `N(m₀, v)` for
`v ≠ 0` and split into `G ≥ 2` nonempty groups with `n > G`, the standardized ratio
`((SSB / v) / (G - 1)) / ((SSW / v) / (n - G)) ~ F(G - 1, n - G)`. -/
theorem hasLaw_oneWay_ANOVA_F {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hG : 2 ≤ Fintype.card G)
    (hι : Fintype.card G < Fintype.card ι)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => (sumSqBetween grp (X ω) / (v : ℝ) / ((Fintype.card G - 1 : ℕ) : ℝ)) /
        (sumSqWithin grp (X ω) / (v : ℝ) / ((Fintype.card ι - Fintype.card G : ℕ) : ℝ)))
      (snedecorFMeasure (Fintype.card G - 1) (Fintype.card ι - Fintype.card G)) μ := by
  have := hX.isProbabilityMeasure
  have hV1 := hasLaw_sumSqBetween_div grp hne hG hv hX
  have hV2 := hasLaw_sumSqWithin_div grp hne hι hv hX
  have hS : Measurable fun x : ι → ℝ => (sumSqBetween grp x, sumSqWithin grp x) := by
    unfold sumSqBetween sumSqWithin groupMean
    fun_prop
  have hind : IndepFun (fun ω => sumSqBetween grp (X ω)) (fun ω => sumSqWithin grp (X ω)) μ :=
    indepFun_of_identDistrib_pair (indepFun_sumSqBetween_sumSqWithin grp m0 v)
      ⟨hS.aemeasurable, hS.comp_aemeasurable hX.aemeasurable,
        ((hasLaw_map hS.aemeasurable).fun_comp hX).map_eq.symm⟩
  exact ⟨(hV1.aemeasurable.div_const _).div (hV2.aemeasurable.div_const _),
    map_div_chiSquare_eq_snedecorF (by omega) (by omega) hV1 hV2
      (hind.comp (measurable_id.div_const (v : ℝ)) (measurable_id.div_const (v : ℝ)))⟩

/-- **One-way ANOVA `F` test, observable form**: under the hypotheses of
`hasLaw_oneWay_ANOVA_F`, the variance-free statistic `(SSB / (G - 1)) / (SSW / (n - G))` has law
`F(G - 1, n - G)`. The unknown variance `v` cancels from the standardized ratio. -/
theorem hasLaw_oneWay_ANOVA_F_varianceFree {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G]
    (grp : ι → G) (hne : ∀ g, ∃ i, grp i = g) (hG : 2 ≤ Fintype.card G)
    (hι : Fintype.card G < Fintype.card ι)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ} {m0 : ℝ} {v : NNReal}
    (hv : v ≠ 0) (hX : HasLaw X (Measure.pi fun _ : ι => gaussianReal m0 v) μ) :
    HasLaw (fun ω => (sumSqBetween grp (X ω) / ((Fintype.card G - 1 : ℕ) : ℝ)) /
        (sumSqWithin grp (X ω) / ((Fintype.card ι - Fintype.card G : ℕ) : ℝ)))
      (snedecorFMeasure (Fintype.card G - 1) (Fintype.card ι - Fintype.card G)) μ := by
  convert hasLaw_oneWay_ANOVA_F grp hne hG hι hv hX using 2
  rw [div_div_div_comm (_ / (v : ℝ)), div_div_div_cancel_right₀ (NNReal.coe_ne_zero.mpr hv),
    div_div_div_comm]

end

end ProbabilityTheory
