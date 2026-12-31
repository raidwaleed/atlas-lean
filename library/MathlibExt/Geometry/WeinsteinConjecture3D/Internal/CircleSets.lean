/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxIndex
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxPush
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleCompression
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# Min-max values over general parameter sets

All finite ambient sphere dimensions are allowed in the same min-max class. The Hausdorff
dimension of a parameter set is bounded in terms of its order. A fixed number of equivariant
coordinates suffices for the deformations used to bound the index.
-/

@[expose] public section

open Metric Set Filter Module MeasureTheory
open scoped Topology ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/- A parameter set of order `k`: a compact subset of the product of the unit ball of `U` and a unit
sphere, preserved by the circle, of Hausdorff dimension at most `dim U + 2 k + 1`, on which every
continuous equivariant map to `U × ℂᵏ` that is `(v, s) ↦ (v, 0)` for `‖v‖ = 1` has a zero. -/
structure IsParam [MeasurableSpace U] [BorelSpace U] (k : ℕ) {K : ℕ}
    (P : Set (U × EuclideanSpace ℂ (Fin K))) : Prop where
  /- The parameter set is compact. -/
  isCompact : IsCompact P
  /- The real component belongs to the closed unit ball and the complex component to the unit
  sphere. -/
  subset : P ⊆ closedBall 0 1 ×ˢ sphere 0 1
  /- The parameter set is invariant under unit complex scalars on its second coordinate. -/
  smul_mem : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → (q.1, z • q.2) ∈ P
  /- Every continuous equivariant test into `U × ℂᵏ` equal to `(v, 0)` on the real boundary has a
  zero on the set. -/
  exists_zero : ∀ g : U × EuclideanSpace ℂ (Fin K) → U × EuclideanSpace ℂ (Fin k),
    ContinuousOn g P →
    (∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → g (q.1, z • q.2) = ((g q).1, z • (g q).2)) →
    (∀ q ∈ P, ‖q.1‖ = 1 → g q = (q.1, 0)) → ∃ q ∈ P, g q = 0
  /- The Hausdorff dimension is at most `dim U + 2k + 1`. -/
  dimH_le : dimH P ≤ (finrank ℝ U + 2 * k + 1 : ℕ)

/- A family over `P`: continuous, commuting with the circle action, and `(v, s) ↦ (H v, 0)` for
`‖v‖ = 1`. -/
structure IsFamily (H : ℝ) {K : ℕ} (P : Set (U × EuclideanSpace ℂ (Fin K)))
    (g : U × EuclideanSpace ℂ (Fin K) → U × W) : Prop where
  /- The family is continuous on its parameter set. -/
  continuousOn : ContinuousOn g P
  /- Multiplying the complex parameter by a unit scalar multiplies only the second component of
  the image by that scalar. -/
  equivariant : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → g (q.1, z • q.2) = ((g q).1, z • (g q).2)
  /- On the real unit sphere the family returns the real parameter scaled by `H`, with complex
  component zero. -/
  boundary : ∀ q ∈ P, ‖q.1‖ = 1 → g q = (H • q.1, 0)

variable [MeasurableSpace U] [BorelSpace U]

/- The infimum of the upper bounds for `f` on families over parameter sets of order `k`. For a
continuous `f` with a lower bound as in `IsSetBound` it is the min-max value of `f`. -/
noncomputable def setValue (H : ℝ) (k : ℕ) (f : U × W → ℝ) : ℝ :=
  sInf {c | ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K)))
    (g : U × EuclideanSpace ℂ (Fin K) → U × W),
      IsParam k P ∧ IsFamily H P g ∧ ∀ q ∈ P, f (g q) ≤ c}

/- `β` bounds below the maximum on every family of order `k` over all ambient dimensions. -/
def IsSetBound (H : ℝ) (k : ℕ) (f : U × W → ℝ) (β : ℝ) : Prop :=
  ∀ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K)))
    (g : U × EuclideanSpace ℂ (Fin K) → U × W),
      IsParam k P → IsFamily H P g → ∃ q ∈ P, β ≤ f (g q)

omit [MeasurableSpace U] [BorelSpace U] in
private lemma paramSet_dim (k : ℕ) : dimH (paramSet U k) ≤ (finrank ℝ U + 2 * k + 1 : ℕ) := by
  let V := EuclideanSpace ℂ (Fin (k + 1))
  let L : U × EuclideanSpace ℂ (Fin (k + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun q => (q.2 0).im
      map_add' := by simp
      map_smul' := by simp }
  let e : EuclideanSpace ℂ (Fin (k + 1)) := EuclideanSpace.single 0 Complex.I
  have he : L (0, e) = 1 := by
    change (e 0).im = 1
    simp [e]
  have hker : L.ker ≠ ⊤ := by
    intro ht
    have h : (0, e) ∈ L.ker := by rw [ht]; trivial
    exact one_ne_zero (he.symm.trans h)
  have hd : dimH (L.ker : Set (U × V)) ≤ (finrank ℝ U + 2 * k + 1 : ℕ) := by
    have h := (isometry_subtype_coe (s := (L.ker : Set (U × V)))).dimH_image univ
    rw [Subtype.coe_image_univ] at h
    rw [h]
    apply le_trans (Real.dimH_univ_eq_finrank L.ker).le
    have hh := Submodule.finrank_lt hker
    rw [Module.finrank_prod, finrank_real_of_complex, finrank_euclideanSpace_fin] at hh
    exact_mod_cast (show finrank ℝ L.ker ≤ finrank ℝ U + 2 * k + 1 by omega)
  -- Translating the hyperplane by 0 and by either sign of e covers the unit sphere after
  -- radial projection. Allowing all integer translates avoids a separate equator chart.
  let a (n : ℤ) (q : U × V) := q.2 + (n : ℝ) • e
  let A (n : ℤ) := {q : U × V | q ∈ L.ker ∧ a n q ≠ 0}
  let F (n : ℤ) (q : U × V) := (q.1, ‖a n q‖⁻¹ • a n q)
  have hcov : paramSet U k ⊆ ⋃ n : ℤ, F n '' A n := by
    intro q hq
    have hq' := mem_sphere_zero_iff_norm.mp hq.2
    obtain ⟨r, hr, n, hn⟩ : ∃ r : ℝ, 0 < r ∧ ∃ n : ℤ, r * L q = n := by
      rcases lt_trichotomy (L q) 0 with h | h | h
      · refine ⟨(-L q)⁻¹, inv_pos.mpr (neg_pos.mpr h), -1, ?_⟩
        simp [inv_neg, neg_mul, inv_mul_cancel₀ h.ne]
      · exact ⟨1, one_pos, 0, by simp [h]⟩
      · exact ⟨(L q)⁻¹, inv_pos.mpr h, 1, by simp [inv_mul_cancel₀ h.ne']⟩
    let y : U × V := (q.1, r • q.2) - (n : ℝ) • ((0 : U), e)
    have hL : L (q.1, r • q.2) = r * L q := by
      change ((r • q.2) 0).im = r * (q.2 0).im
      simp
    have ha : a n y = r • q.2 := by simp [a, y]
    have hna : ‖a n y‖ = r := by rw [ha, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hq', mul_one]
    refine mem_iUnion.mpr ⟨n, y, ⟨?_, norm_ne_zero_iff.mp (hna.trans_ne hr.ne')⟩, ?_⟩
    · change L y = 0
      unfold y
      rw [map_sub, map_smul, hL, hn, he, smul_eq_mul, mul_one, sub_self]
    · refine Prod.ext (by simp [F, y]) ?_
      change ‖a n y‖⁻¹ • a n y = q.2
      rw [hna, ha, inv_smul_smul₀ hr.ne']
  refine (dimH_mono hcov).trans ?_
  rw [dimH_iUnion]
  apply iSup_le
  intro n
  have ha : DifferentiableOn ℝ (a n) (A n) := by unfold a; fun_prop
  have hn : ∀ q ∈ A n, a n q ≠ 0 := fun _ h => h.2
  have hne : ∀ q ∈ A n, ‖a n q‖ ≠ 0 := fun q hq => norm_ne_zero_iff.mpr (hn q hq)
  have hf : DifferentiableOn ℝ (F n) (A n) :=
    differentiableOn_fst.prodMk (((ha.norm ℂ hn).inv hne).smul ha)
  have hs : A n ⊆ L.ker := fun _ h => h.1
  exact hf.dimH_image_le.trans ((dimH_mono hs).trans hd)

/- The product of the ball and the unit sphere of `ℂᵏ⁺¹` is a parameter set of order `k`. -/
private theorem isParam_paramSet (k : ℕ) : IsParam k (paramSet U k) := by
  refine ⟨isCompact_paramSet _, Subset.rfl, ?_, ?_, paramSet_dim k⟩
  · intro q hq z hz
    exact ⟨hq.1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, hz, one_mul, mem_sphere_zero_iff_norm.mp hq.2])⟩
  · intro g hc he hb
    have hg : IsAdmissible 1 k g := ⟨hc, he, fun q hq h => by simpa using hb q hq h⟩
    obtain ⟨q, hq, hu, hw⟩ := hg.exists_mem one_pos ⊥ (by simp)
    exact ⟨q, hq, Prod.ext hu (by simpa using hw)⟩

private lemma project_complement {k : ℕ} (N : Submodule ℂ W)
    (hN : finrank ℂ W ≤ finrank ℂ N + k) :
    ∃ A : W →L[ℂ] EuclideanSpace ℂ (Fin k), ∀ w, A w = 0 → w ∈ N := by
  have hd : finrank ℂ Nᗮ ≤ k := by have := N.finrank_add_finrank_orthogonal; omega
  let B := (stdOrthonormalBasis ℂ Nᗮ).repr
  let T := Nᗮ.orthogonalProjectionOnto
  let A : W →ₗ[ℂ] EuclideanSpace ℂ (Fin k) :=
    { toFun := fun w => WithLp.toLp 2 fun i =>
        if h : i.val < finrank ℂ Nᗮ then B (T w) ⟨i.val, h⟩ else 0
      map_add' := by
        intro x y
        ext i
        by_cases h : i.val < finrank ℂ Nᗮ <;> simp [h]
      map_smul' := by
        intro z x
        ext i
        by_cases h : i.val < finrank ℂ Nᗮ <;> simp [h] }
  refine ⟨A.toContinuousLinearMap, ?_⟩
  intro w hw
  change A w = 0 at hw
  have h : B (T w) = 0 := by
    apply PiLp.ext
    intro i
    simpa [A, i.isLt] using congrArg (fun v : EuclideanSpace ℂ (Fin k) => v (Fin.castLE hd i)) hw
  have ht : T w = 0 := B.map_eq_zero_iff.mp h
  simpa using Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ht

omit [FiniteDimensional ℝ U] in
/- **Intersection.** For `H > 0`, a family of order `k` meets `{0} × N` when the complex
codimension of `N` is at most `k`. -/
theorem IsFamily.exists_mem {H : ℝ} (hH : 0 < H) {k K : ℕ}
    {P : Set (U × EuclideanSpace ℂ (Fin K))} (hP : IsParam k P)
    {g : U × EuclideanSpace ℂ (Fin K) → U × W} (hg : IsFamily H P g) (N : Submodule ℂ W)
    (hN : finrank ℂ W ≤ finrank ℂ N + k) : ∃ q ∈ P, (g q).1 = 0 ∧ (g q).2 ∈ N := by
  obtain ⟨A, hA⟩ := project_complement N hN
  obtain ⟨q, hq, hz⟩ := hP.exists_zero (fun q => (H⁻¹ • (g q).1, A (g q).2))
    ((hg.continuousOn.fst.const_smul H⁻¹).prodMk
      (A.continuous.comp_continuousOn hg.continuousOn.snd))
    (fun q hq z hz => by simp [hg.equivariant q hq z hz])
    (fun q hq hb => by simp [hg.boundary q hq hb, inv_smul_smul₀ hH.ne'])
  exact ⟨q, hq, by simpa [hH.ne'] using congrArg Prod.fst hz, hA _ (congrArg Prod.snd hz)⟩

/- For every `K ≥ k + 1` there is a parameter set of order `k` in the product of `U` and `ℂᴷ`. -/
theorem exists_param_of_le {k K : ℕ} (hK : k + 1 ≤ K) :
    ∃ P : Set (U × EuclideanSpace ℂ (Fin K)), IsParam k P := by
  induction K, hK using Nat.le_induction with
  | base => exact ⟨_, isParam_paramSet k⟩
  | succ K _ ih =>
    obtain ⟨P, hp⟩ := ih
    let A : EuclideanSpace ℂ (Fin K) →ₗ[ℂ] EuclideanSpace ℂ (Fin (K + 1)) :=
      { toFun := fun w => WithLp.toLp 2 (Fin.cons (α := fun _ => ℂ) 0 w.ofLp)
        map_add' := by
          intro x y
          apply PiLp.ext
          intro i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := by
          intro z x
          apply PiLp.ext
          intro i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    let e := fun q : U × EuclideanSpace ℂ (Fin K) => (q.1, A q.2)
    have hA : Continuous A := A.continuous_of_finiteDimensional
    have he : Continuous e := continuous_fst.prodMk (hA.comp continuous_snd)
    have hd : Differentiable ℝ e := by
      let h' := A.toContinuousLinearMap.restrictScalars ℝ
      change Differentiable ℝ (fun q : U × EuclideanSpace ℂ (Fin K) => (q.1, h' q.2))
      fun_prop
    refine ⟨e '' P, hp.isCompact.image he, ?_, ?_, ?_,
      hd.differentiableOn.dimH_image_le.trans hp.dimH_le⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(hp.subset hq).1, mem_sphere_zero_iff_norm.mpr ?_⟩
      have hn := mem_sphere_zero_iff_norm.mp (hp.subset hq).2
      have ha : ‖A q.2‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simpa [A] using (EuclideanSpace.norm_sq_eq q.2).symm.trans (by rw [hn, one_pow])
      change ‖A q.2‖ = 1
      nlinarith [norm_nonneg (A q.2)]
    · rintro _ ⟨q, hq, rfl⟩ z hz
      exact ⟨_, hp.smul_mem q hq z hz, Prod.ext rfl (map_smul A z q.2)⟩
    · intro g hc heq hb
      obtain ⟨q, hq, h⟩ := hp.exists_zero (g ∘ e)
        (hc.comp he.continuousOn (mapsTo_image _ _))
        (fun q hq z hz => by
          simp only [Function.comp_apply, e, map_smul]
          exact heq (e q) (mem_image_of_mem _ hq) z hz)
        (fun q hq hv => hb (e q) (mem_image_of_mem _ hq) hv)
      exact ⟨e q, mem_image_of_mem _ hq, h⟩

private def setLevels (H : ℝ) (k : ℕ) (f : U × W → ℝ) : Set ℝ :=
  {c | ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K)))
    (g : U × EuclideanSpace ℂ (Fin K) → U × W),
      IsParam k P ∧ IsFamily H P g ∧ ∀ q ∈ P, f (g q) ≤ c}

omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] in
private lemma IsSetBound.lower {H β : ℝ} {k : ℕ} {f : U × W → ℝ} (hb : IsSetBound H k f β) :
    BddBelow (setLevels H k f) := by
  refine ⟨β, ?_⟩
  rintro c ⟨K, P, g, hp, hg, hm⟩
  obtain ⟨q, hq, h⟩ := hb K P g hp hg
  exact h.trans (hm _ hq)

omit [FiniteDimensional ℂ W] in
private lemma setLevels_nonempty (H : ℝ) (k : ℕ) {f : U × W → ℝ}
    (hf : Continuous f) : (setLevels H k f).Nonempty := by
  let K := k + 1
  obtain ⟨P, hp⟩ := exists_param_of_le (U := U) (k := k) (K := K) le_rfl
  let g := fun q : U × EuclideanSpace ℂ (Fin K) => (H • q.1, (0 : W))
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨a, ha⟩ := (hp.isCompact.image (hf.comp hg)).bddAbove
  exact ⟨a, K, P, g, hp, ⟨hg.continuousOn, by simp [g], fun _ _ _ => rfl⟩,
    fun q hq => ha ⟨q, hq, rfl⟩⟩

omit [FiniteDimensional ℂ W] in
/- For a continuous function and `ε > 0`, some family of order `k` has all its values at
most `ε` above the min-max value. -/
theorem exists_family_near_setValue (H : ℝ) (k : ℕ) {f : U × W → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K))) (g : U × EuclideanSpace ℂ (Fin K) → U × W),
      IsParam k P ∧ IsFamily H P g ∧ ∀ q ∈ P, f (g q) ≤ setValue H k f + ε := by
  obtain ⟨a, ⟨K, P, g, hp, hg, ha⟩, hlt⟩ := exists_lt_of_csInf_lt
    (setLevels_nonempty H k hf) (lt_add_of_pos_right _ hε)
  exact ⟨K, P, g, hp, hg, fun q hq => (ha q hq).trans hlt.le⟩

private lemma lower_if_large_index {H : ℝ} {k : ℕ}
    {f : U × W → ℝ} (hf : Differentiable ℝ f) (hf' : LocallyLipschitz (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    (hbd : ∀ v : U, ‖v‖ = 1 → f (H • v, 0) < setValue H k f)
    (hC : IsCeramiAt f (setValue H k f))
    (hsm : ∀ x, fderiv ℝ f x = 0 → f x = setValue H k f → ContDiffAt ℝ ∞ f x)
    {O : Set (U × W)} (ho : IsOpen O) {ρ : ℝ} (hρ : 0 < ρ)
    (havoid : ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K)))
      (g : U × EuclideanSpace ℂ (Fin K) → U × W), IsParam k P ∧ IsFamily H P g ∧
      (∀ q ∈ P, f (g q) ≤ setValue H k f + ε) ∧ ∀ q ∈ P, ∀ y ∈ O, ρ ≤ dist (g q) y)
    (hbig : ∀ x, fderiv ℝ f x = 0 → f x = setValue H k f → x ∉ O →
      ∃ N : Submodule ℝ (U × W), (∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ f) x y y < 0) ∧
        finrank ℝ U + 2 * k + 1 < finrank ℝ N) :
    ∃ a ∈ setLevels H k f, a < setValue H k f := by
  let d := finrank ℝ U + 2 * k
  obtain ⟨ε, hε, hdrop⟩ := exists_level_lowering_away (k := k) d hf hf' hinv hbd hC hsm ho hρ hbig
  let c := setValue H k f
  obtain ⟨K, P, g, hP, hg, htop, hsep⟩ := havoid (ε / 4) (by positivity)
  let a := c + ε / 4
  have ha : a < c + ε / 2 := by unfold a; linarith
  have hd : dimH P < ((2 * (d + 1) : ℕ) : ENNReal) := by
    refine hP.dimH_le.trans_lt ?_
    exact_mod_cast (show finrank ℝ U + 2 * k + 1 < 2 * (d + 1) by unfold d; omega)
  obtain ⟨A, B, hA, hB, hBA, hA₁, hAe, hu⟩ := exists_tagged_graph hd
    (fun q hq => norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp (hP.subset hq).2).trans_ne
      one_ne_zero))
  let Q := A '' P
  have hdim (j : Fin (d + 1 + K)) : dimH (Q ∩ {q | (q.2 j).im = 0}) <
      (finrank ℝ U + 2 * k + 2 : ℕ) := by
    refine (dimH_mono inter_subset_left).trans_lt (hA.dimH_image_le.trans_lt
      (hP.dimH_le.trans_lt ?_))
    exact_mod_cast (show finrank ℝ U + 2 * k + 1 < finrank ℝ U + 2 * k + 2 by omega)
  have hi : ∀ q ∈ Q, ∀ z : ℂ, ‖z‖ = 1 → (q.1, z • q.2) ∈ Q := by
    rintro _ ⟨q, hq, rfl⟩ z hz
    exact ⟨_, hP.smul_mem q hq z hz, hAe q z hz⟩
  have hm : MapsTo B Q P := by
    rintro _ ⟨q, hq, rfl⟩
    rwa [hBA]
  obtain ⟨g', hc, he, hb, hl⟩ := hdrop (Fin.castAdd K) Q
    (hP.isCompact.image_of_continuousOn hA.continuousOn) (by
      rintro _ ⟨q, hq, rfl⟩
      exact exists_large_coord (hu q hq)) hi hdim (g ∘ B) a
    (hg.continuousOn.comp hB.continuousOn hm) (by
      rintro _ ⟨q, hq, rfl⟩ z hz
      change g (B (phaseMul z (A q))) = phaseMul z (g (B (A q)))
      rw [← hAe _ _ hz, hBA, hBA]
      exact hg.equivariant _ hq _ hz) (by
      rintro _ ⟨q, hq, rfl⟩ hv
      rw [hA₁] at hv
      rw [Function.comp_apply, hBA, hA₁, hg.boundary _ hq hv]) (fun _ hq => htop _ (hm hq)) ha
    (fun _ hq => hsep _ (hm hq))
  refine ⟨c - ε, ⟨K, P, g' ∘ A, hP, ⟨hc.comp hA.continuousOn (mapsTo_image _ _), ?_, ?_⟩,
    fun q hq => hl _ (mem_image_of_mem _ hq)⟩, sub_lt_self c hε⟩
  · intro q hq z hz
    change g' (A (phaseMul z q)) = phaseMul z (g' (A q))
    rw [hAe q z hz]
    exact he _ (mem_image_of_mem _ hq) z hz
  · intro q hq hv
    rw [Function.comp_apply, hb _ (mem_image_of_mem _ hq) (by rwa [hA₁]), hA₁]

/- If families approaching the min-max level keep a uniform positive distance from an open set, a
critical point with the index bound can be found outside that open set. The level is assumed to have
a lower bound as in `IsSetBound`, to satisfy Cerami compactness and to exceed the boundary values;
the invariant function has locally Lipschitz derivative and is smooth near the critical points
there. -/
theorem exists_critical_setValue_index_away {H : ℝ} {k : ℕ} {f : U × W → ℝ}
    (hf : Differentiable ℝ f) (hf' : LocallyLipschitz (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w)) {β : ℝ}
    (hβ : IsSetBound H k f β)
    (hbd : ∀ v : U, ‖v‖ = 1 → f (H • v, 0) < setValue H k f)
    (hC : IsCeramiAt f (setValue H k f))
    (hsm : ∀ x, fderiv ℝ f x = 0 → f x = setValue H k f → ContDiffAt ℝ ∞ f x)
    {O : Set (U × W)} (ho : IsOpen O) {ρ : ℝ} (hρ : 0 < ρ)
    (havoid : ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (P : Set (U × EuclideanSpace ℂ (Fin K)))
      (g : U × EuclideanSpace ℂ (Fin K) → U × W), IsParam k P ∧ IsFamily H P g ∧
      (∀ q ∈ P, f (g q) ≤ setValue H k f + ε) ∧ ∀ q ∈ P, ∀ y ∈ O, ρ ≤ dist (g q) y) :
    ∃ x, fderiv ℝ f x = 0 ∧ f x = setValue H k f ∧ x ∉ O ∧
      ∀ N : Submodule ℝ (U × W), (∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ f) x y y < 0) →
        finrank ℝ N ≤ finrank ℝ U + 2 * k + 1 := by
  by_contra! h
  obtain ⟨a, ha, hlt⟩ := lower_if_large_index hf hf' hinv hbd hC hsm ho hρ havoid h
  exact (not_le_of_gt hlt) (csInf_le hβ.lower ha)

/- **Critical points with bounded index** at the min-max values over parameter sets. -/
theorem exists_critical_setValue_index {H : ℝ} {k : ℕ} {f : U × W → ℝ}
    (hf : Differentiable ℝ f) (hf' : LocallyLipschitz (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w)) {β : ℝ}
    (hβ : IsSetBound H k f β)
    (hbd : ∀ v : U, ‖v‖ = 1 → f (H • v, 0) < setValue H k f)
    (hC : IsCeramiAt f (setValue H k f))
    (hsm : ∀ x, fderiv ℝ f x = 0 → f x = setValue H k f → ContDiffAt ℝ ∞ f x) :
    ∃ x, fderiv ℝ f x = 0 ∧ f x = setValue H k f ∧
      ∀ N : Submodule ℝ (U × W), (∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ f) x y y < 0) →
        finrank ℝ N ≤ finrank ℝ U + 2 * k + 1 := by
  obtain ⟨x, hx, hv, _, hind⟩ := exists_critical_setValue_index_away hf hf' hinv hβ hbd hC hsm
    isOpen_empty one_pos (by
      intro ε hε
      obtain ⟨K, P, g, hp, hg, ha⟩ := exists_family_near_setValue H k hf.continuous hε
      exact ⟨K, P, g, hp, hg, ha, fun _ _ _ hy => hy.elim⟩)
  exact ⟨x, hx, hv, hind⟩

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
