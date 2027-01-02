/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.Complex.AdmissibleGrid
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# Riesz contour integration in complex normed algebras

For an element `a` of a unital complex normed algebra, the Riesz integrand is `f(z) •
(z·1-a)⁻¹`, using Mathlib's resolvent and its total inverse. The integrand definition requires
no completeness. In a complete complex normed algebra the Riesz integral over a rectilinear
cycle is this contour integral multiplied by `(2πi)⁻¹`. Multiplication need not commute, and the
zero algebra is allowed.

A finite grid filling has positive scale `t` and counterclockwise cell boundaries. Its reduced
boundary integral is additive and complex-linear for integrands continuous on the reduced trace,
is continuous under joint continuous parameter variation, and obeys Fubini without interchanging
the order of algebra factors. A uniform real bound `C` gives the norm bound
`number_of_surviving_edges / t * C`. Empty fillings have length and integral zero. Every
Banach-valued statement has the displayed complete complex normed target hypotheses.

Complex derivatives integrate to zero when the derivative relation and continuity hold on the
reduced trace. Cauchy's formula additionally assumes an open analytic domain containing the
filled region, a point in that domain off the trace, and analytic index one. The first resolvent
identity needs two resolvent points that are distinct; no completeness is needed for that
identity, and the distinctness condition protects the total scalar inverse.

Two cycles give equal Riesz integrals when their difference is filled by rectangles in the
analytic resolvent domain. In particular, admissible grid fillings around the spectrum give a
representative-independent value. The constant function one integrates to the algebra identity,
and the coordinate function integrates to `a`. Scalar values on the reduced trace determine a
fixed contour integral.

## References

John B. Conway, *A Course in Functional Analysis*, second edition, Graduate Texts in Mathematics
96, Springer, 1990, Chapter VII §4, pp. 199–204. Definition 4.5 introduces the normalized Riesz
contour integral and Proposition 4.6 gives its contour independence. The finite rectilinear-grid
integration lemmas here supply the contour calculations for that calculus; they do not assert
existence of arbitrary smooth or rectifiable contour systems.
-/

@[expose] public section


open Set Filter

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **Resolvent-weighted scalar integrand.** Let `A` be a unital complex normed algebra with
its given norm and `a∈A`. For `f:ℂ→ℂ`, the integrand is `z↦f(z) • (z·1-a)⁻¹`, with
Mathlib's total inverse. Completeness and commutative multiplication are not required; the
zero algebra is allowed. -/
noncomputable def rieszIntegrand (a : A) (f : ℂ → ℂ) (z : ℂ) : A :=
  f z • resolvent a z

variable [CompleteSpace A]

/-- **Normalized Riesz contour integral.** Let `A` be a complete unital complex normed algebra
with its given norm and `a∈A`. For a rectilinear cycle `Γ` and `f:ℂ→ℂ`, Write
`R_Γ(a,f)=(2πi)⁻¹ • ∮_Γ f(z) • (z·1-a)⁻¹ dz`, with total inverse. The definition imposes
no regularity condition on `f`. Multiplication may be noncommutative and `A` may be zero. -/
noncomputable def rieszIntegral (Γ : RectilinearCycle) (a : A) (f : ℂ → ℂ) : A :=
  ((2 * Real.pi : ℂ) * Complex.I)⁻¹ • Γ.integral (rieszIntegrand a f)

namespace GridFilling

/-- **Zero integrand on a finite grid contour.** Let `E` be a complete complex normed vector
space and `D` a finite grid filling with positive scale `t`. Write `∮_D f` for the complex
contour integral around its counterclockwise cell boundary cycle, with internal edges
cancelled. Then `∮_D 0=0`. The filling may be empty. -/
@[simp]
theorem toCycle_integral_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (D : GridFilling) :
    D.toCycle.integral (0 : ℂ → E) = 0 := by
  rw [D.toCycle_integral_eq_reducedIntegral]
  unfold reducedIntegral
  apply Finset.sum_eq_zero
  intro e he
  cases e <;> simp [edgeIntegral]

-- Both orientations admit a unit-speed parametrization of length 1 / D.scale.
private theorem exists_edgeIntegral_param (D : GridFilling) (e : GridEdge)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    ∃ (a b : ℝ) (p : ℝ → ℂ) (c : ℂ),
      (∀ f : ℂ → E, D.edgeIntegral e f = c • ∫ x in a..b, f (p x)) ∧
      MapsTo p (uIcc a b) (D.edgeTrace e) ∧ Continuous p ∧
      (b - a = 1 / D.scale ∧ ‖c‖ = 1) ∧
      (∀ x, HasDerivAt p c x) ∧ p a = D.edgeStart e ∧ p b = D.edgeEnd e := by
  have hlen (i : ℤ) : ((i : ℝ) + 1) / D.scale - i / D.scale = 1 / D.scale := by
    rw [← sub_div, add_sub_cancel_left]
  have hle (i : ℤ) : (i : ℝ) / D.scale ≤ ((i : ℝ) + 1) / D.scale := by
    rw [← sub_nonneg, hlen]
    exact (one_div_pos.mpr D.scale_pos).le
  cases e with
  | horizontal v =>
      refine ⟨(v 0 : ℝ) / D.scale, ((v 0 : ℝ) + 1) / D.scale,
        fun x ↦ (x : ℂ) + ((v 1 : ℝ) / D.scale : ℂ) * Complex.I, 1,
        fun f ↦ (one_smul ℂ _).symm, ?_, by fun_prop, ⟨hlen _, norm_one⟩, ?_, ?_, ?_⟩
      · rw [uIcc_of_le (hle _)]
        exact fun _ hx ↦ D.horizontal_point_mem_edgeTrace v hx
      · intro x
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const
          (((v 1 : ℝ) / D.scale : ℂ) * Complex.I)
      · simp [edgeStart, point, gridPoint]
      · simp [edgeEnd, point, gridPoint, GridIndex.succ]
  | vertical v =>
      refine ⟨(v 1 : ℝ) / D.scale, ((v 1 : ℝ) + 1) / D.scale,
        fun y ↦ ((v 0 : ℝ) / D.scale : ℂ) + (y : ℂ) * Complex.I, Complex.I,
        fun _ ↦ rfl, ?_, by fun_prop, ⟨hlen _, Complex.norm_I⟩, ?_, ?_, ?_⟩
      · rw [uIcc_of_le (hle _)]
        exact fun _ hy ↦ D.vertical_point_mem_edgeTrace v hy
      · intro y
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
          ((v 0 : ℝ) / D.scale : ℂ)
      · simp [edgeStart, point, gridPoint]
      · simp [edgeEnd, point, gridPoint, GridIndex.succ]

private theorem edgeTrace_subset_reducedTrace (D : GridFilling) {e : GridEdge}
    (he : e ∈ D.boundaryEdges) : D.edgeTrace e ⊆ D.reducedTrace :=
  fun _ hz ↦ mem_iUnion_of_mem e (mem_iUnion_of_mem he hz)

/-- **Addition of continuous grid-contour integrands.** Let `E` be a complete complex normed
vector space and `D` a finite grid filling with positive scale `t`. Write `∮_D f` for the
complex contour integral around its counterclockwise cell boundary cycle, with internal
edges cancelled. If `f,g:ℂ→E` are continuous on the reduced trace of `D`, then
`∮_D(f+g)=∮_D f+∮_D g`. No differentiability or condition in the filled interior is
required. -/
theorem toCycle_integral_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (D : GridFilling)
    {f g : ℂ → E} (hf : ContinuousOn f D.reducedTrace)
    (hg : ContinuousOn g D.reducedTrace) :
    D.toCycle.integral (f + g) =
      D.toCycle.integral f + D.toCycle.integral g := by
  simp only [D.toCycle_integral_eq_reducedIntegral, reducedIntegral, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun e he ↦ congrArg _ ?_
  obtain ⟨a, b, p, c, heq, hmem, hp, -⟩ := D.exists_edgeIntegral_param e E
  have hmem := hmem.mono_right (D.edgeTrace_subset_reducedTrace he)
  simp only [heq, Pi.add_apply, ← smul_add]
  rw [intervalIntegral.integral_add (f := fun x ↦ f (p x)) (g := fun x ↦ g (p x))
    (hf.comp hp.continuousOn hmem).intervalIntegrable
    (hg.comp hp.continuousOn hmem).intervalIntegrable]

/-- **Complex scaling of a grid-contour integral.** Let `E` be a complete complex normed
vector space and `D` a finite grid filling with positive scale `t`. Write `∮_D f` for the
complex contour integral around its counterclockwise cell boundary cycle, with internal
edges cancelled. For `c∈ℂ` and `f:ℂ→E` continuous on the reduced trace, `∮_D(c • f)=c •
∮_D f`. This includes `c=0` and the empty filling. -/
theorem toCycle_integral_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (D : GridFilling) (c : ℂ)
    (f : ℂ → E) (hf : ContinuousOn f D.reducedTrace) :
    D.toCycle.integral (c • f) = c • D.toCycle.integral f := by
  rw [D.toCycle_integral_eq_reducedIntegral, D.toCycle_integral_eq_reducedIntegral]
  exact D.reducedIntegral_comp_comm (c • ContinuousLinearMap.id ℂ E) f (fun _ hz ↦ hz) hf

private theorem continuousOn_edgeIntegral_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : GridFilling) (e : GridEdge) {S : Set ℂ} (F : ℂ → ℂ → E)
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ D.edgeTrace e)) :
    ContinuousOn (fun z ↦ D.edgeIntegral e (F z)) S := by
  obtain ⟨a, b, p, c, heq, hmem, hp, -⟩ := D.exists_edgeIntegral_param e E
  simp only [heq]
  apply ContinuousOn.const_smul
  rw [continuousOn_iff_continuous_domRestrict] at hF ⊢
  let q := Set.projIcc (min a b) (max a b) min_le_max
  have hjoint : Continuous (Function.uncurry fun (z : S) (x : ℝ) ↦ F z (p (q x))) := by
    apply hF.comp (f := fun z : S × ℝ ↦
      ⟨((z.1 : ℂ), p (q z.2)), ⟨z.1.property, hmem (q z.2).property⟩⟩)
    fun_prop
  convert intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hjoint a b using 1
  funext z
  apply intervalIntegral.integral_congr
  intro x hx
  change F z (p x) = F z (p (q x))
  simp [q, Set.projIcc_of_mem min_le_max hx]

private theorem continuousOn_boundaryCoeff_smul_edgeIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : GridFilling) {S : Set ℂ} {F : ℂ → ℂ → E}
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ D.reducedTrace))
    (e : GridEdge) (he : e ∈ D.boundaryEdges) :
    ContinuousOn (fun z ↦ D.boundaryCoeff e • D.edgeIntegral e (F z)) S :=
  (D.continuousOn_edgeIntegral_param e F (hF.mono (Set.prod_mono Subset.rfl
    (D.edgeTrace_subset_reducedTrace he)))).const_smul (D.boundaryCoeff e)

/-- **Continuity of a grid integral in a complex parameter.** Let `E` be a complete complex
normed vector space and `D` a finite grid filling with positive scale `t`. Write `∮_D f`
for the complex contour integral around its counterclockwise cell boundary cycle, with
internal edges cancelled. For any `S⊆ℂ` and `F:ℂ×ℂ→E` continuous on `S×trace(D)`, the
function `z↦∮_D F(z,ζ) dζ` is continuous on `S`. Continuity is relative to these sets;
they need not be open. -/
theorem continuousOn_toCycle_integral_param
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : GridFilling) {S : Set ℂ} (F : ℂ → ℂ → E)
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ D.reducedTrace)) :
    ContinuousOn (fun z ↦ D.toCycle.integral (F z)) S := by
  simp only [D.toCycle_integral_eq_reducedIntegral, reducedIntegral]
  exact continuousOn_finsetSum _ (D.continuousOn_boundaryCoeff_smul_edgeIntegral hF)

private theorem edgeIntegral_zsmul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : GridFilling) (e : GridEdge) (n : ℤ) (f : ℂ → E) :
    D.edgeIntegral e (fun z ↦ n • f z) = n • D.edgeIntegral e f := by
  simp only [← Int.cast_smul_eq_zsmul ℂ]
  cases e <;> simp [edgeIntegral, smul_smul, mul_comm]

private theorem reducedIntegral_reducedIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D H : GridFilling) (F : ℂ → ℂ → E)
    (hF : ContinuousOn (Function.uncurry F) (D.reducedTrace ×ˢ H.reducedTrace)) :
    D.reducedIntegral (fun z ↦ H.reducedIntegral (F z)) =
      ∑ e ∈ D.boundaryEdges, ∑ d ∈ H.boundaryEdges, D.boundaryCoeff e • H.boundaryCoeff d •
        D.edgeIntegral e (fun z ↦ H.edgeIntegral d (F z)) := by
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.smul_sum]
  congr 1
  obtain ⟨a, b, p, c, heq, hmem, hp, -⟩ := D.exists_edgeIntegral_param e E
  have hint (d : GridEdge) (hd : d ∈ H.boundaryEdges) : IntervalIntegrable
      (fun x ↦ H.boundaryCoeff d • H.edgeIntegral d (F (p x))) MeasureTheory.volume a b :=
    ((H.continuousOn_boundaryCoeff_smul_edgeIntegral hF d hd).comp hp.continuousOn
      (hmem.mono_right (D.edgeTrace_subset_reducedTrace he))).intervalIntegrable
  simp only [← edgeIntegral_zsmul D e]
  simp only [heq, reducedIntegral, intervalIntegral.integral_finsetSum hint, Finset.smul_sum]

private theorem intervalIntegral_intervalIntegral_swap_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℝ → ℝ → E} {a b c d : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.uIcc a b ×ˢ Set.uIcc c d)) :
    (∫ x : ℝ in a..b, ∫ y : ℝ in c..d, F x y) =
      ∫ y : ℝ in c..d, ∫ x : ℝ in a..b, F x y := by
  apply MeasureTheory.intervalIntegral_intervalIntegral_swap
  exact (hF.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private theorem edgeIntegral_edgeIntegral_swap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D H : GridFilling) (e e' : GridEdge) (F : ℂ → ℂ → E)
    (hF : ContinuousOn (Function.uncurry F) (D.edgeTrace e ×ˢ H.edgeTrace e')) :
    D.edgeIntegral e (fun z ↦ H.edgeIntegral e' (F z)) =
      H.edgeIntegral e' (fun ζ ↦ D.edgeIntegral e (fun z ↦ F z ζ)) := by
  obtain ⟨a, b, p, u, heq, hpmem, hpcont, -⟩ := D.exists_edgeIntegral_param e E
  obtain ⟨c, d, q, v, heq', hqmem, hqcont, -⟩ := H.exists_edgeIntegral_param e' E
  simp only [heq, heq', intervalIntegral.integral_smul]
  rw [smul_comm u v]
  apply congrArg (fun x : E ↦ v • u • x)
  apply intervalIntegral_intervalIntegral_swap_of_continuousOn
  exact hF.comp ((hpcont.comp continuous_fst).prodMk (hqcont.comp continuous_snd)).continuousOn
    fun _ hx ↦ ⟨hpmem hx.1, hqmem hx.2⟩

/-- **Fubini equality for two finite grid contours.** Let `E` be a complete complex normed
vector space and `D` a finite grid filling with positive scale `t`. Let `H` be another
finite grid filling. If `F:ℂ×ℂ→E` is jointly continuous on `trace(D)×trace(H)`, then `∮_D
[∮_H F(z,ζ) dζ] dz=∮_H [∮_D F(z,ζ) dz] dζ`. The arguments of `F` retain their order; no
algebra product is exchanged. -/
theorem toCycle_integral_swap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D H : GridFilling) (F : ℂ → ℂ → E)
    (hF : ContinuousOn (Function.uncurry F)
      (D.reducedTrace ×ˢ H.reducedTrace)) :
    D.toCycle.integral (fun z ↦ H.toCycle.integral (F z)) =
      H.toCycle.integral (fun ζ ↦ D.toCycle.integral (fun z ↦ F z ζ)) := by
  simp only [GridFilling.toCycle_integral_eq_reducedIntegral]
  rw [reducedIntegral_reducedIntegral D H F hF, reducedIntegral_reducedIntegral H D
    (fun ζ z ↦ F z ζ) (hF.comp continuous_swap.continuousOn fun x hx ↦ ⟨hx.2, hx.1⟩),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ ?_
  rw [smul_comm, edgeIntegral_edgeIntegral_swap D H e d F (hF.mono (Set.prod_mono
    (D.edgeTrace_subset_reducedTrace he) (H.edgeTrace_subset_reducedTrace hd)))]

/-- **Length bound for a grid-contour integral.** Let `E` be a complete complex normed vector
space and `D` a finite grid filling with positive scale `t`. Write `∮_D f` for the complex
contour integral around its counterclockwise cell boundary cycle, with internal edges
cancelled. Let `b` be the number of surviving boundary edges. If `C∈ℝ` and `‖f(z)‖≤C` on
the reduced trace, then `‖∮_D f‖≤(b/t)C`. No continuity premise is required by this bound.
For an empty filling, both the integral and `b/t` are zero; no separate `C≥0` assumption
is made. -/
theorem norm_toCycle_integral_le_of_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : GridFilling) {f : ℂ → E} {C : ℝ}
    (hf : ∀ z ∈ D.reducedTrace, ‖f z‖ ≤ C) :
    ‖D.toCycle.integral f‖ ≤
      ((D.boundaryEdges.card : ℝ) / D.scale) * C := by
  rw [D.toCycle_integral_eq_reducedIntegral, div_mul_eq_mul_div, mul_div_assoc, ← nsmul_eq_mul]
  refine norm_sum_le_of_le _ (fun e he ↦ ?_) |>.trans_eq (Finset.sum_const _)
  obtain ⟨a, b, p, c, heq, hmem, -, ⟨hlen, hc⟩, -⟩ := D.exists_edgeIntegral_param e E
  have hnorm : ‖D.boundaryCoeff e • D.edgeIntegral e f‖ = ‖D.edgeIntegral e f‖ := by
    rcases D.boundaryCoeff_eq_one_or_neg_one_of_mem he with h | h <;> simp [h]
  rw [hnorm, heq, norm_smul, hc, one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
    hf _ (D.edgeTrace_subset_reducedTrace he (hmem (uIoc_subset_uIcc hx)))).trans_eq ?_
  rw [hlen, abs_of_pos (one_div_pos.mpr D.scale_pos), mul_one_div]

/-- **A complex derivative has zero grid-contour integral.** Let `E` be a complete complex
normed vector space and `D` a finite grid filling with positive scale `t`. Write `∮_D f`
for the complex contour integral around its counterclockwise cell boundary cycle, with
internal edges cancelled. Let `F,f:ℂ→E`. If `f` is continuous on the reduced trace and `F`
has complex derivative `f(z)` at every point `z` of that trace, then `∮_D f=0`. No
derivative hypothesis is imposed in the interior. -/
theorem toCycle_integral_eq_zero_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : GridFilling) {F f : ℂ → E}
    (hf : ContinuousOn f D.reducedTrace)
    (hF : ∀ z ∈ D.reducedTrace, HasDerivAt F (f z) z) :
    D.toCycle.integral f = 0 := by
  have hedge (e : GridEdge) (he : e ∈ D.boundaryEdges) :
      D.edgeIntegral e f = F (D.edgeEnd e) - F (D.edgeStart e) := by
    obtain ⟨a, b, p, c, heq, hmem, hcont, -, hp, ha, hb⟩ := D.exists_edgeIntegral_param e E
    have hmem := hmem.mono_right (D.edgeTrace_subset_reducedTrace he)
    rw [heq, ← intervalIntegral.integral_smul, ← hb, ← ha]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ (hF (p x) (hmem hx)).scomp x (hp x))
      ((hf.comp hcont.continuousOn hmem).const_smul c).intervalIntegrable
  let φ : (GridEdge →₀ ℤ) →+ E := Finsupp.liftAddHom fun e ↦
    (smulAddHom ℤ E).flip (F (D.edgeEnd e) - F (D.edgeStart e))
  have hcell (v : GridIndex) : φ (cellBoundaryChain v) = 0 := by
    have hsucc : (v.succ 1).succ 0 = (v.succ 0).succ 1 := by
      funext i
      fin_cases i <;> simp [GridIndex.succ]
    rw [cellBoundaryChain, map_sub, map_add, map_sub]
    simp [φ, edgeStart, edgeEnd, hsucc]
    abel
  have hsum : D.reducedIntegral f = φ D.boundaryChain := by
    rw [reducedIntegral, D.boundaryEdges_eq_boundaryChain_support]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hedge e (D.boundaryEdges_eq_boundaryChain_support ▸ he)]
    cases e <;> simp [smul_sub]
  rw [D.toCycle_integral_eq_reducedIntegral, hsum, boundaryChain, map_sum]
  exact Finset.sum_eq_zero fun v _ ↦ hcell v

/-- **Scalar Cauchy theorem on a filled grid region.** Let `D` be a positive-scale finite grid
filling and `f:ℂ→ℂ` complex differentiable on its entire filled region. Then
`D.toCycle.integral f=0`. The hypothesis is differentiability on the region, including its
boundary; no larger open domain is a premise. -/
theorem toCycle_integral_eq_zero_of_differentiableOn_region
    (D : GridFilling) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D.region) :
    D.toCycle.integral f = 0 := by
  rw [D.toCycle_integral]
  apply Finset.sum_eq_zero
  intro v hv
  apply (D.cell v).boundaryIntegral_eq_zero
  exact hf.mono fun z hz ↦
    Set.mem_iUnion_of_mem v (Set.mem_iUnion_of_mem hv hz)

/-- **Cauchy evaluation formula for a grid contour.** Let `D` be a positive-scale finite grid
filling, `G⊆ℂ` open with `D.region⊆G`, and `f:ℂ→ℂ` complex differentiable on `G`. If `z∈G`
is off the reduced trace and `D.toCycle.index z=1`, then `(2πi)⁻¹∮_D f(ζ)(ζ-z)⁻¹ dζ=f(z)`.
The contour index specifies the positive orientation. -/
theorem toCycle_cauchy_formula
    (D : GridFilling) {G : Set ℂ} (hG : IsOpen G) (hDG : D.region ⊆ G)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f G) {z : ℂ}
    (hzG : z ∈ G) (hztrace : z ∉ D.reducedTrace)
    (hindex : D.toCycle.index z = 1) :
    ((2 * Real.pi : ℂ) * Complex.I)⁻¹ *
        D.toCycle.integral (fun ζ ↦ f ζ * (ζ - z)⁻¹) = f z := by
  have hq : DifferentiableOn ℂ (dslope f z) G :=
    (Complex.differentiableOn_dslope (hG.mem_nhds hzG)).2 hf
  have hk : ContinuousOn (fun ζ ↦ (ζ - z)⁻¹) D.reducedTrace :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ ↦
      sub_ne_zero.mpr (ne_of_mem_of_not_mem hζ hztrace)
  have hdecomp : D.toCycle.integral (fun ζ ↦ f ζ * (ζ - z)⁻¹) =
      D.toCycle.integral (dslope f z + f z • fun ζ ↦ (ζ - z)⁻¹) := by
    simp only [D.toCycle_integral_eq_reducedIntegral]
    refine D.reducedIntegral_congr fun ζ hζ ↦ ?_
    rw [Pi.add_apply, dslope_of_ne f (ne_of_mem_of_not_mem hζ hztrace), slope_def_field,
      div_eq_mul_inv, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp, D.toCycle_integral_add
    (hq.continuousOn.mono (D.reducedTrace_subset_region.trans hDG)) (hk.const_smul _),
    D.toCycle_integral_eq_zero_of_differentiableOn_region (hq.mono hDG),
    D.toCycle_integral_smul _ _ hk, zero_add, smul_eq_mul, mul_left_comm]
  exact (congrArg (f z * ·) hindex).trans (mul_one _)

/-- **Vanishing integral of a nonresidual Laurent monomial.** For a positive-scale finite grid
filling `D` whose reduced trace avoids zero and an integer `m≠-1`, `∮_D z^m dz=0`.
Negative powers use the total complex inverse; avoidance of zero gives the derivative
relation on the contour. -/
private theorem toCycle_integral_zpow_eq_zero (D : GridFilling) {m : ℤ}
    (hm : m ≠ -1) (hzero : (0 : ℂ) ∉ D.reducedTrace) :
    D.toCycle.integral (fun z : ℂ ↦ z ^ m) = 0 := by
  have hz_ne (z : ℂ) (hz : z ∈ D.reducedTrace) : z ≠ 0 := by
    intro hz0
    exact hzero (hz0 ▸ hz)
  have hcont : ContinuousOn (fun z : ℂ ↦ z ^ m) D.reducedTrace :=
    (continuousOn_zpow₀ m).mono fun z hz ↦ by
      simpa only [mem_compl_iff, mem_singleton_iff] using hz_ne z hz
  refine D.toCycle_integral_eq_zero_of_hasDerivAt
    (F := fun z : ℂ ↦ z ^ (m + 1) / (m + 1)) hcont ?_
  intro z hz
  convert! (hasDerivAt_zpow (m + 1) z (Or.inl (hz_ne z hz))).div_const
    (m + 1) using 1
  have hm1 : (m + 1 : ℂ) ≠ 0 := by
    rwa [Ne, ← eq_neg_iff_add_eq_zero, ← Int.cast_one, ← Int.cast_neg,
      Int.cast_inj]
  simp [mul_div_cancel_left₀ _ hm1]

end GridFilling

private theorem toCycle_integral_smul_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : GridFilling) (f : ℂ → ℂ) (x : E)
    (hf : ContinuousOn f D.reducedTrace) :
    D.toCycle.integral (fun z ↦ f z • x) = D.toCycle.integral f • x := by
  rw [D.toCycle_integral_eq_reducedIntegral,
    D.toCycle_integral_eq_reducedIntegral]
  simpa using D.reducedIntegral_comp_comm
    (ContinuousLinearMap.toSpanSingleton ℂ x) f (fun _ hz ↦ hz) hf

private theorem toCycle_integral_inv_eq_two_pi_I
    (D : GridFilling) {K G : Set ℂ}
    (hD : D.IsAdmissibleFor K G) (hzero : (0 : ℂ) ∈ K) :
    D.toCycle.integral (fun z : ℂ ↦ z⁻¹) =
      (2 * Real.pi : ℂ) * Complex.I := by
  have hindex := hD.2.1 0 hzero
  simp only [RectilinearCycle.index, sub_zero] at hindex
  simpa using (inv_mul_eq_iff_eq_mul₀ Complex.two_pi_I_ne_zero).mp hindex

omit [CompleteSpace A] in
/-- **Resolvent equation.** Let `A` be a unital complex normed algebra and `a∈A`. If
`z∈resolventSet ℂ a`, then `z • (z·1-a)⁻¹=1+a*(z·1-a)⁻¹`. No completeness is needed. -/
private theorem smul_resolvent_eq {a : A} {z : ℂ} (hz : z ∈ resolventSet ℂ a) :
    z • resolvent a z = 1 + a * resolvent a z := by
  have h : (algebraMap ℂ A z - a) * resolvent a z = 1 := Ring.mul_inverse_cancel _ hz
  rw [← h, sub_mul, sub_add_cancel, Algebra.smul_def]

omit [CompleteSpace A] in
/-- **Ordered first resolvent identity.** Let `A` be a unital complex normed algebra with its
given norm and `a∈A`. If `z,ζ∈resolventSet ℂ a` and `z≠ζ`, then `(z·1-a)⁻¹ *
(ζ·1-a)⁻¹=(ζ-z)⁻¹ • [(z·1-a)⁻¹-(ζ·1-a)⁻¹]`. The two resolvent factors retain their
displayed order. No completeness or nonzero-algebra assumption is needed. -/
theorem resolvent_mul_resolvent {a : A} {z ζ : ℂ}
    (hz : z ∈ resolventSet ℂ a) (hζ : ζ ∈ resolventSet ℂ a)
    (hzζ : z ≠ ζ) :
    resolvent a z * resolvent a ζ =
      (ζ - z)⁻¹ • (resolvent a z - resolvent a ζ) := by
  have hx : (algebraMap ℂ A ζ - a) * resolvent a ζ = 1 := Ring.mul_inverse_cancel _ hζ
  have hy : resolvent a z * (algebraMap ℂ A z - a) = 1 := Ring.inverse_mul_cancel _ hz
  rw [eq_inv_smul_iff₀ (sub_ne_zero.mpr hzζ.symm)]
  calc (ζ - z) • (resolvent a z * resolvent a ζ)
    _ = resolvent a z * ((algebraMap ℂ A ζ - a) * resolvent a ζ) -
        resolvent a z * (algebraMap ℂ A z - a) * resolvent a ζ := by
      simp only [sub_smul, sub_mul, mul_sub, mul_assoc, ← Algebra.smul_def, mul_smul_comm]
      abel
    _ = _ := by rw [hx, hy, mul_one, one_mul]

/-- **Riesz integral on the zero cycle.** Let `A` be a complete unital complex normed algebra
with its given norm and `a∈A`. Write `R_Γ(a,f)=(2πi)⁻¹ • ∮_Γ f(z) • (z·1-a)⁻¹ dz`, with
total inverse. For every scalar function `f`, `R_0(a,f)=0`. There is no regularity premise
on `f` and the algebra may be zero. -/
@[simp]
theorem rieszIntegral_zero (a : A) (f : ℂ → ℂ) :
    rieszIntegral (0 : RectilinearCycle) a f = 0 := by
  simp [rieszIntegral]

/-- **Differentiability of the Riesz integrand off the spectrum.** Let `A` be a complete
unital complex normed algebra with its given norm and `a∈A`. If `f:ℂ→ℂ` is complex
differentiable on `G⊆ℂ`, then `z↦f(z) • (z·1-a)⁻¹` is complex differentiable on
`G∖spectrum ℂ a`. Neither openness of `G` nor a nonzero algebra is an additional premise. -/
theorem differentiableOn_rieszIntegrand {a : A} {f : ℂ → ℂ} {G : Set ℂ}
    (hf : DifferentiableOn ℂ f G) :
    DifferentiableOn ℂ (rieszIntegrand a f) (G \ spectrum ℂ a) := by
  intro z hz
  have hzres : z ∈ resolventSet ℂ a := by
    exact spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp hz.2)
  exact (hf.mono sdiff_subset z hz).smul
    (spectrum.hasDerivAt_resolvent_const_left hzres).differentiableAt.differentiableWithinAt

/-- **Riesz integral invariance under rectangular homology.** Let `A` be a complete unital
complex normed algebra with its given norm and `a∈A`. Write `R_Γ(a,f)=(2πi)⁻¹ • ∮_Γ f(z) •
(z·1-a)⁻¹ dz`, with total inverse. Let `f` be complex differentiable on `G⊆ℂ`. If every
rectangle with nonzero coefficient in `Γ-Λ` has its closed carrier contained in
`G∖spectrum ℂ a`, so that the cycles are homologous there, then `R_Γ(a,f)=R_Λ(a,f)`. The
homology relation is the finite rectangular filling relation. -/
theorem rieszIntegral_eq_of_homologousIn {Γ Λ : RectilinearCycle} {a : A}
    {f : ℂ → ℂ} {G : Set ℂ} (hΓΛ : Γ.HomologousIn Λ (G \ spectrum ℂ a))
    (hf : DifferentiableOn ℂ f G) :
    rieszIntegral Γ a f = rieszIntegral Λ a f := by
  apply congrArg (((2 * Real.pi : ℂ) * Complex.I)⁻¹ • ·)
  exact Γ.integral_eq_of_homologousIn hΓΛ (differentiableOn_rieszIntegrand hf)

/-- **Contour independence for admissible spectrum grids.** Let `A` be a complete unital
complex normed algebra with its given norm and `a∈A`. Write `R_Γ(a,f)=(2πi)⁻¹ • ∮_Γ f(z) •
(z·1-a)⁻¹ dz`, with total inverse. A filling is admissible for `S=spectrum ℂ a` in `G⊆ℂ`
when its reduced trace lies in `G∖S`, its cycle index is one on `S`, and its index is zero
outside `G`. If `D` and `H` are both admissible for `S` in `G` and `f` is complex
differentiable on `G`, then `R_{D.toCycle}(a,f)=R_{H.toCycle}(a,f)`. Filled-region
containment in `G` is not part of the admissibility predicate. -/
theorem rieszIntegral_eq_of_isAdmissibleFor {D E : GridFilling} {a : A}
    {f : ℂ → ℂ} {G : Set ℂ}
    (hD : D.IsAdmissibleFor (spectrum ℂ a) G)
    (hE : E.IsAdmissibleFor (spectrum ℂ a) G)
    (hf : DifferentiableOn ℂ f G) :
    rieszIntegral D.toCycle a f = rieszIntegral E.toCycle a f := by
  apply congrArg (((2 * Real.pi : ℂ) * Complex.I)⁻¹ • ·)
  exact GridFilling.integral_eq_of_isAdmissibleFor hD hE
    (differentiableOn_rieszIntegrand hf)

omit [CompleteSpace A] in
private theorem rieszIntegrand_one (a : A) :
    rieszIntegrand a (fun _ : ℂ ↦ 1) = resolvent a := by
  funext z
  simp [rieszIntegrand]

private theorem continuousOn_resolvent_reducedTrace {D : GridFilling} {a : A} {G : Set ℂ}
    (hD : D.IsAdmissibleFor (spectrum ℂ a) G) :
    ContinuousOn (resolvent a) D.reducedTrace := by
  rw [← rieszIntegrand_one a]
  exact (differentiableOn_rieszIntegrand (differentiableOn_const (1 : ℂ))).continuousOn.mono hD.1

/-- **The constant-one Riesz value on a spectrum contour.** Let `A` be a complete unital
complex normed algebra with its given norm and `a∈A`. Write `R_Γ(a,f)=(2πi)⁻¹ • ∮_Γ f(z) •
(z·1-a)⁻¹ dz`, with total inverse. A filling is admissible for `S=spectrum ℂ a` in `G⊆ℂ`
when its reduced trace lies in `G∖S`, its cycle index is one on `S`, and its index is zero
outside `G`. For every admissible `D`, `R_{D.toCycle}(a,z↦1)=1_A`. No openness assumption
on `G` is needed; the zero algebra is included. -/
theorem rieszIntegral_one_of_isAdmissibleFor
    {D : GridFilling} {a : A} {G : Set ℂ}
    (hD : D.IsAdmissibleFor (spectrum ℂ a) G) :
    rieszIntegral D.toCycle a (fun _ : ℂ ↦ 1) = 1 := by
  -- compare with a filling `E` of a large disc, on whose trace `‖z⁻¹ • a‖ ≤ ‖a‖ / R < 1`
  set R : ℝ := ‖a‖ * ‖(1 : A)‖ + ‖a‖ + 1 with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨E, hE⟩ := GridFilling.exists_isAdmissibleFor
    (isCompact_closedBall (0 : ℂ) R) isOpen_univ (subset_univ _)
  have hσ : spectrum ℂ a ⊆ Metric.closedBall 0 R := (spectrum.subset_closedBall_norm_mul a).trans
    (Metric.closedBall_subset_closedBall (by rw [hRdef, add_assoc]; linarith [norm_nonneg a]))
  have hEσ : E.IsAdmissibleFor (spectrum ℂ a) univ :=
    ⟨fun z hz ↦ ⟨mem_univ z, fun h ↦ (hE.1 hz).2 (hσ h)⟩, fun z hz ↦ hE.2.1 z (hσ hz),
      fun z hz ↦ (hz (mem_univ z)).elim⟩
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := Metric.mem_closedBall_self hR.le
  have hnorm (z : ℂ) (hz : z ∈ E.reducedTrace) : R < ‖z‖ := by simpa using (hE.1 hz).2
  have hne (z : ℂ) (hz : z ∈ E.reducedTrace) : z ≠ 0 := norm_pos_iff.1 (hR.trans (hnorm z hz))
  have hq : ‖a‖ / R < 1 := (div_lt_one hR).2 (by
    have : 0 ≤ ‖a‖ * ‖(1 : A)‖ := by positivity
    linarith)
  have hinv : ContinuousOn (fun z : ℂ ↦ z⁻¹) E.reducedTrace := continuousOn_id.inv₀ hne
  have hres := continuousOn_resolvent_reducedTrace hEσ
  obtain ⟨B, hB⟩ := (E.isCompact_region.of_isClosed_subset E.isClosed_reducedTrace
    E.reducedTrace_subset_region).exists_bound_of_continuousOn hres
  -- by the resolvent equation, `J N = (∮ z ^ (-N - 1)) • a ^ N + J (N + 1)`
  let J (N : ℕ) : A := E.toCycle.integral fun z ↦ (z⁻¹ • a) ^ N * resolvent a z
  have hstep (N : ℕ) : J N =
      E.toCycle.integral (fun z : ℂ ↦ z ^ Int.negSucc N) • a ^ N + J (N + 1) := by
    have hpow : ContinuousOn (fun z : ℂ ↦ z ^ Int.negSucc N) E.reducedTrace :=
      continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl (hne z hz)
    have hrem : ContinuousOn (fun z ↦ (z⁻¹ • a) ^ (N + 1) * resolvent a z) E.reducedTrace :=
      ((hinv.smul continuousOn_const).pow _).mul hres
    have hterm : ContinuousOn (fun z : ℂ ↦ z ^ Int.negSucc N • a ^ N) E.reducedTrace :=
      hpow.smul continuousOn_const
    rw [← toCycle_integral_smul_const E _ _ hpow, ← E.toCycle_integral_add hterm hrem]
    simp only [J, E.toCycle_integral_eq_reducedIntegral]
    refine E.reducedIntegral_congr fun z hz ↦ ?_
    have h := smul_resolvent_eq (spectrum.notMem_iff.mp (hEσ.1 hz).2)
    rw [← eq_inv_smul_iff₀ (hne z hz), smul_add, ← smul_mul_assoc] at h
    rw [Pi.add_apply, pow_succ, mul_assoc]
    nth_rw 1 [h]
    rw [mul_add, mul_smul_comm, mul_one, smul_pow, smul_smul, zpow_negSucc, ← inv_pow, pow_succ']
  have hzero (N : ℕ) : J (N + 1) = J (N + 2) := by
    rw [hstep, GridFilling.toCycle_integral_zpow_eq_zero E (by omega) fun h ↦ hne 0 h rfl,
      zero_smul, zero_add]
  have hconst (N : ℕ) : J (N + 1) = J 1 := by
    induction N with
    | zero => rfl
    | succ N ih => rw [← hzero, ih]
  have hJ : J 1 = 0 := by
    have hbound (N : ℕ) : ‖J 1‖ ≤
        E.boundaryEdges.card / E.scale * ((‖a‖ / R) ^ (N + 1) * B) := by
      rw [← hconst N]
      refine E.norm_toCycle_integral_le_of_norm_le fun z hz ↦ (norm_mul_le _ _).trans ?_
      have h : ‖z⁻¹ • a‖ ≤ ‖a‖ / R := by
        rw [norm_smul, norm_inv, inv_mul_eq_div]
        gcongr
        exact (hnorm z hz).le
      gcongr
      · exact (norm_pow_le' _ N.succ_pos).trans (by gcongr)
      · exact hB z hz
    have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).comp
      (tendsto_add_atTop_nat 1)).mul_const B).const_mul (E.boundaryEdges.card / E.scale : ℝ)
    rw [zero_mul, mul_zero] at hlim
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hbound)
  have hJ0 := hstep 0
  rw [zero_add, hJ] at hJ0
  simp only [J, pow_zero, one_mul, add_zero, Int.negSucc_eq, Nat.cast_zero, zero_add,
    zpow_neg_one, toCycle_integral_inv_eq_two_pi_I E hE h0] at hJ0
  rw [rieszIntegral_eq_of_isAdmissibleFor (hD.mono_right (subset_univ _)) hEσ
    (differentiableOn_const (1 : ℂ)), rieszIntegral, rieszIntegrand_one, hJ0, smul_smul,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

/-- **The coordinate Riesz value on a spectrum contour.** Let `A` be a complete unital complex
normed algebra with its given norm and `a∈A`. Write `R_Γ(a,f)=(2πi)⁻¹ • ∮_Γ f(z) •
(z·1-a)⁻¹ dz`, with total inverse. A filling is admissible for `S=spectrum ℂ a` in `G⊆ℂ`
when its reduced trace lies in `G∖S`, its cycle index is one on `S`, and its index is zero
outside `G`. For every admissible `D`, `R_{D.toCycle}(a,z↦z)=a`. No openness assumption on
`G` is needed, and the formula includes the zero algebra. -/
theorem rieszIntegral_id_of_isAdmissibleFor
    {D : GridFilling} {a : A} {G : Set ℂ}
    (hD : D.IsAdmissibleFor (spectrum ℂ a) G) :
    rieszIntegral D.toCycle a id = a := by
  have hres := continuousOn_resolvent_reducedTrace hD
  have hone : D.toCycle.integral (fun _ : ℂ ↦ (1 : A)) = 0 :=
    D.toCycle_integral_eq_zero_of_hasDerivAt (F := fun z : ℂ ↦ z • (1 : A)) continuousOn_const
      fun z _ ↦ by simpa using (hasDerivAt_id (x := z)).smul_const (1 : A)
  have hmul : D.toCycle.integral (fun z ↦ a * resolvent a z) =
      a * D.toCycle.integral (resolvent a) := by
    simp only [D.toCycle_integral_eq_reducedIntegral]
    exact D.reducedIntegral_comp_comm (ContinuousLinearMap.mul ℂ A a) _ (fun _ hz ↦ hz) hres
  have hsplit : D.toCycle.integral (rieszIntegrand a id) =
      D.toCycle.integral ((fun _ : ℂ ↦ (1 : A)) + fun z ↦ a * resolvent a z) := by
    simp only [D.toCycle_integral_eq_reducedIntegral]
    exact D.reducedIntegral_congr fun z hz ↦
      smul_resolvent_eq (spectrum.notMem_iff.mp (hD.1 hz).2)
  have h := rieszIntegral_one_of_isAdmissibleFor hD
  rw [rieszIntegral, rieszIntegrand_one] at h
  have hcont : ContinuousOn (fun z ↦ a * resolvent a z) D.reducedTrace :=
    continuousOn_const.mul hres
  rw [rieszIntegral, hsplit, D.toCycle_integral_add continuousOn_const hcont, hone, zero_add, hmul,
    ← mul_smul_comm, h, mul_one]

/-- **Riesz integral depends on scalar values on the reduced trace.** Let `A` be a complete
unital complex normed algebra with its given norm and `a∈A`. Write `R_Γ(a,f)=(2πi)⁻¹ • ∮_Γ
f(z) • (z·1-a)⁻¹ dz`, with total inverse. Let `D` be a positive-scale finite grid filling
and `f,g:ℂ→ℂ` agree on its reduced trace. Then `R_{D.toCycle}(a,f)=R_{D.toCycle}(a,g)`. No
continuity, differentiability, or admissibility premise is required. -/
theorem rieszIntegral_congr_of_eqOn_reducedTrace (D : GridFilling) (a : A)
    {f g : ℂ → ℂ} (hfg : Set.EqOn f g D.reducedTrace) :
    rieszIntegral D.toCycle a f = rieszIntegral D.toCycle a g := by
  apply congrArg (((2 * Real.pi : ℂ) * Complex.I)⁻¹ • ·)
  rw [D.toCycle_integral_eq_reducedIntegral,
    D.toCycle_integral_eq_reducedIntegral]
  apply D.reducedIntegral_congr
  intro z hz
  simp [rieszIntegrand, hfg hz]
