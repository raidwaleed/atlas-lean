/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.LocalMassBound
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Nearly maximal subsolutions nearly solve the Monge-Ampère equation

On a nonempty compact Hausdorff complex manifold of dimension `n = k + 1`, take a closed positive
(1,1)-form `χ` and a top form `μ` of positive density. Assume `orientConst R k hk > 0` and a common
upper bound for all smooth subsolutions at a fixed `lam > 0`. For every `δ > 0` there are `κ` with
`0 < κ ≤ δ` and a smooth subsolution `v` such that `∫ χ ^ n` is at most
`orientConst R k hk * n * ∫ exp (lam * (v + 2 * κ)) μ + δ` (`global_mass`). The factor
`orientConst R k hk * n` is the one between the density of the top power of a positive form and its
determinant `formDet` (`formAt_wedgePower_top`, `mixedTop_orientConst`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] (𝒞 : ChartCover n M)

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
/-- For a chart cover `𝒞` of a compact Hausdorff manifold modelled on `ℂⁿ` that is smooth as a real
manifold, there are smooth functions `ψ a ≥ 0` which vanish wherever `𝒞.θ a < 1 / 2` and whose sum
over the centres `a ∈ 𝒞.t` is `1` at every point. -/
private theorem exists_partition [T2Space M] [CompactSpace M] : ∃ ψ : M → M → ℝ,
    (∀ a, Smooth n (ψ a)) ∧ (∀ a x, 0 ≤ ψ a x) ∧ (∀ a x, ψ a x ≠ 0 → 1 / 2 ≤ 𝒞.θ a x) ∧
      ∀ x, ∑ a ∈ 𝒞.t, ψ a x = 1 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, En n) isClosed_univ
    (fun a ↦ {x : M | a ∈ 𝒞.t ∧ 1 / 2 < 𝒞.θ a x})
    (fun a ↦ isOpen_const.inter (isOpen_lt continuous_const (𝒞.smooth a).continuous)) fun x _ ↦ by
      obtain ⟨a, ha, hax⟩ := 𝒞.cover x
      exact mem_iUnion.mpr ⟨a, ha, by rw [hax]; norm_num⟩
  have hs : ∀ a x, f a x ≠ 0 → a ∈ 𝒞.t ∧ 1 / 2 < 𝒞.θ a x := fun a x h ↦ hf a (subset_tsupport _ h)
  refine ⟨fun a ↦ f a, fun a ↦ (f a).contMDiff, f.nonneg, fun a x h ↦ (hs a x h).2.le, fun x ↦ ?_⟩
  rw [← f.sum_eq_one (mem_univ x), finsum_eq_sum_of_support_subset _ fun a h ↦ (hs a x h).1]

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

omit [WedgeTheory n M] in
/-- If the smooth functions `ψ a` sum to `1` at every point over the finite set `t`, then the
integrals of the top forms `ψ a • α` over `a ∈ t` sum to the integral of `α`. -/
private theorem topIntegral_partition {t : Finset M} {ψ : M → M → ℝ} (hψ : ∀ a, Smooth n (ψ a))
    (h1 : ∀ x, ∑ a ∈ t, ψ a x = 1) {p : ℕ} (h : p = n * 2) (α : Forms n M p) :
    ∑ a ∈ t, topIntegral R A h (mulForm (ψ a) (hψ a) α) = topIntegral R A h α := by
  rw [← topIntegral_sum]
  refine topIntegral_eq R A h h _ _ fun x ↦ ?_
  let e : Forms n M p →+ ℝ := ⟨⟨fun β ↦ formAt β.val x (topFrame h), rfl⟩, fun _ _ ↦ rfl⟩
  refine (map_sum e _ t).trans ?_
  rw [← one_mul (formAt α.val x _), ← h1 x, Finset.sum_mul]
  rfl

private theorem Pos.convex {A B : TwoForm n} (hA : Pos A) (hB : Pos B) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Pos ((1 - s) • A + s • B) := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0]; simpa using hA
  · have h1 := (hB.smul h0).add_psd (hA.psd.smul (sub_nonneg.mpr hs.2))
    rwa [add_comm] at h1

variable (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x)) (hχc : d ℝ (En n) M 2 χ = 0) {p : ℕ}
  (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x)

include hχ hχc hμ in
/-- Let `χ` be a closed positive `(1,1)`-form and `μ` a top form of positive density on a compact
Hausdorff complex manifold of dimension `n = k + 1`, with `0 < orientConst R k hk`, `0 < lam` and
`0 ≤ C0`. Let `ψ ≥ 0` be a smooth function which vanishes wherever `𝒞.θ a < 1 / 2`. For every
`δ > 0` there is `κ₀ > 0` such that, for `0 < κ ≤ κ₀` and every smooth subsolution `v` with
`|v| ≤ C0` and `w ≤ v + κ / 2` for all smooth subsolutions `w`, the integral
`∫ ψ (χ + d dᶜ v) ^ n` is at most
`orientConst R k hk * n * ∫ ψ exp (lam * (v + 2 * κ)) μ + δ`. -/
private theorem chart_mass [T2Space M] [CompactSpace M] {k : ℕ} (hk : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k hk) {lam : ℝ} (hlam : 0 < lam) {C0 : ℝ} (hC0 : 0 ≤ C0) (a : M)
    {ψ : M → ℝ} (hψ : Smooth n ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψs : ∀ x, ψ x ≠ 0 → 1 / 2 ≤ 𝒞.θ a x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ (v : M → ℝ) (hv : IsSubsolution χ h μ lam v),
      (∀ x, |v x| ≤ C0) →
      (∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ v x + κ / 2) →
      topIntegral R A (p := 2 * (k + 1)) hk (mulForm ψ hψ
          (wedgePower n M (χ + ddcForm v hv.1) (k + 1))) ≤ orientConst R k hk * n *
          topIntegral R A h (mulForm ψ hψ
              (mulForm (fun x ↦ Real.exp (lam * (v x + 2 * κ))) (smooth_exp_mul_add hv.1 lam _) μ))
            + δ := by
  obtain ⟨K', hK', hloc⟩ := local_mass 𝒞 R A χ hχ h μ hμ hk hor hlam hC0 a hψ hψ0 hψs
  obtain ⟨C, hC, hCb⟩ := exists_ddcAt_bound χ hχ hψ
  set W := topIntegral R A hk (mixedPower k ((1 + K') • χ) χ) with hW
  set δ' := δ / (1 + n * C * |W|) with hδ'
  have hδ0 : 0 < δ' := by positivity
  have hδ1 : δ' + n * (δ' * C) * W ≤ δ := by
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self W) (by positivity : 0 ≤ n * (δ' * C))
    have h2 : δ' * (1 + n * C * |W|) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨κ₀, hκ₀, -, hκb⟩ := hloc δ' hδ0
  refine ⟨κ₀, hκ₀, fun κ hκ hκ1 v hv hvb hmax ↦ ?_⟩
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := hκb κ hκ hκ1 v hv hvb hmax
  have hu : Smooth n fun x ↦ v x - b x := hv.1.sub hb
  have hdu : ∀ x, ddcAt (n := n) (fun x ↦ v x - b x) x =
      ddcAt (n := n) v x - ddcAt (n := n) b x := fun x ↦ by
    have c : ∀ {w : M → ℝ}, Smooth n w → ContDiffAt ℝ 2 (inChart n w x) (realChart n x x) :=
      fun hw ↦ (hw.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp)
    have c3 : ContDiffAt ℝ 2 ((-1 : ℝ) • inChart n b x) (realChart n x x) :=
      contDiffAt_const.smul (c hb)
    have e1 : inChart n (fun x ↦ v x - b x) x = inChart n v x + (-1 : ℝ) • inChart n b x := by
      funext y; simp [inChart]; ring
    rw [ddcAt, e1, ddcEuclid_add (c hv.1) c3, ddcEuclid_const_smul (-1) (c hb), ddcAt, ddcAt]
    module
  have hα : ∀ x, formAt (χ + ddcForm b hb).val x = formAt χ.val x + ddcAt (n := n) b x := fun x ↦ by
    rw [← formAt_ddcForm hb]; rfl
  have hvp : ∀ x, Pos (formAt χ.val x + ddcAt (n := n) v x) :=
    fun x ↦ mem_mongeAmpereSet_pos (hv.2 x)
  have hseg : ∀ (s : ℝ) x,
      formAt (χ + ddcForm b hb).val x + s • ddcAt (n := n) (fun x ↦ v x - b x) x =
        (1 - s) • (formAt χ.val x + ddcAt (n := n) b x) +
          s • (formAt χ.val x + ddcAt (n := n) v x) :=
    fun s x ↦ by rw [hα, hdu]; module
  have hEv : ∀ x, formAt (K' • χ).val x = K' • formAt χ.val x := fun x ↦ rfl
  have hsum : χ + ddcForm b hb + ddcForm (fun x ↦ v x - b x) hu = χ + ddcForm v hv.1 := by
    refine forms_ext fun x w ↦ ?_
    have e1 : formAt (χ + ddcForm b hb + ddcForm (fun x ↦ v x - b x) hu).val x =
        formAt χ.val x + formAt (ddcForm b hb).val x +
          formAt (ddcForm (fun x ↦ v x - b x) hu).val x := rfl
    have e2 : formAt (χ + ddcForm v hv.1).val x = formAt χ.val x + formAt (ddcForm v hv.1).val x :=
      rfl
    rw [e1, e2, formAt_ddcForm, formAt_ddcForm, formAt_ddcForm, hdu]
    congr 1; abel
  have hcmp := mass_compare R A k hk hor (α := χ + ddcForm b hb) (E := K' • χ) (χ := χ)
    (by rw [map_add, hχc, d_ddcForm hb, add_zero]) (by rw [map_smul, hχc, smul_zero]) hχc
    (fun x ↦ by rw [hα]; exact (hχ x).1.add (ddcAt_oneOne hb x))
    (fun x ↦ (hχ x).psd.smul hK') hχ hu hψ
    (fun s hs x hx ↦ by rw [hseg]; exact (h2 x hx).convex (hvp x) hs)
    (fun s hs x ↦ by
      rw [hseg, hEv]
      have k1 := (h3 x).smul (sub_nonneg.mpr hs.2)
      have k2 := (hχ x).psd.smul (c := s * K') (mul_nonneg hs.1 hK')
      have k3 := ((hχ x).convex (hvp x) hs).add_psd (k1.add k2)
      convert k3 using 1
      module)
    hδ0.le hC h1 hCb
  have hcoh : topIntegral R A hk (mixedPower k (χ + ddcForm b hb + K' • χ) χ) = W := by
    have e1 : χ + ddcForm b hb + K' • χ = (1 + K') • χ + d ℝ (En n) M 1 (dcForm b hb) := by
      change χ + ddcForm b hb + K' • χ = (1 + K') • χ + ddcForm b hb
      module
    rw [e1, topIntegral_mixedPower_add_exact R A (by rw [map_smul, hχc, smul_zero]) hχc]
  rw [hsum, hcoh] at hcmp
  linarith

include hχ hχc hμ in
theorem global_mass [T2Space M] [CompactSpace M] [Nonempty M] {k : ℕ} (hk : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k hk) {lam : ℝ} (hlam : 0 < lam) {B : ℝ}
    (hB : ∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : ℝ) (v : M → ℝ) (hv : IsSubsolution χ h μ lam v), 0 < κ ∧ κ ≤ δ ∧
      topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) ≤
        orientConst R k hk * n * topIntegral R A h
            (mulForm (fun x ↦ Real.exp (lam * (v x + 2 * κ))) (smooth_exp_mul_add hv.1 lam _) μ) +
          δ := by
  obtain ⟨𝒞⟩ := exists_chartCover (n := n) (M := M)
  obtain ⟨ψ, hψ, hψ0, hψs, hψ1⟩ := exists_partition 𝒞
  obtain ⟨C, hC, hCs⟩ := exists_isSubsolution_const R χ hχ h μ hμ hlam
  set C0 := |B| + C + 1 with hC0
  have hC00 : 0 ≤ C0 := by positivity
  set N : ℝ := ((𝒞.t.card : ℕ) : ℝ) with hN
  have hδN : 0 < δ / (N + 1) := by positivity
  choose κ₀ hκ₀ hκb using fun a ↦
    chart_mass 𝒞 R A χ hχ hχc h μ hμ hk hor hlam hC00 a (hψ a) (hψ0 a) (hψs a) hδN
  obtain ⟨κ, ⟨hκ, hκ1⟩, ⟨-, hκ2⟩, hκ3⟩ := Filter.nonempty_of_mem
    (inter_mem (Ioc_mem_nhdsGT hδ) (inter_mem (Ioc_mem_nhdsGT one_pos)
      ((biInter_finset_mem 𝒞.t).mpr fun a _ ↦ Ioc_mem_nhdsGT (hκ₀ a))))
  obtain ⟨v, hv, hvm⟩ := exists_near_max 𝒞 R χ hχ h μ hμ hlam hB (half_pos hκ)
  have hvb : ∀ x, |v x| ≤ C0 := fun x ↦ by
    have h1 := hB v hv x
    have h2 := hvm _ hCs x
    have h3 := le_abs_self B
    have h4 := abs_nonneg B
    rw [abs_le]
    constructor <;> linarith
  refine ⟨κ, v, hv, hκ, hκ1, ?_⟩
  have h1 : topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) =
      topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M (χ + ddcForm v hv.1) (k + 1)) :=
    (topIntegral_wedgePower_add_exact R A hχc (dcForm v hv.1) hk).symm
  rw [h1, ← topIntegral_partition R A hψ hψ1 (p := 2 * (k + 1)) hk,
    ← topIntegral_partition R A hψ hψ1 h, Finset.mul_sum]
  refine (Finset.sum_le_sum fun a ha ↦ hκb a κ hκ (mem_iInter₂.mp hκ3 a ha).2 v hv hvb hvm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hN]
  have h3 : N * (δ / (N + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hδ.le, (Nat.cast_nonneg _ : (0 : ℝ) ≤ 𝒞.t.card)]
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
