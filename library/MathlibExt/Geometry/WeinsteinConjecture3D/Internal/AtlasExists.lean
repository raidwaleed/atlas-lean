/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SeibergWitten

import MathlibExt.Geometry.Manifold.RiemannianMetricExistence
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.LocalFrames
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ToGlobal
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Existence of a finite atlas of contact frames

A closed contact three-manifold has a finite atlas of contact frames that differ by rotations,
together with a connection on the contact planes.
-/

@[expose] public section

open Bundle Filter Module Set
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {lam : OneForm I (M := M)} {dlam : TwoForm I (M := M)}

/- Real algebra of a change of frame that preserves orthogonality, equality of lengths and the
area form. -/
private theorem rotation_of_conformal {a b c d N : ℝ} (hN : N ≠ 0) (h1 : N * (a * c + b * d) = 0)
    (h2 : N * (a ^ 2 + b ^ 2) = N * (c ^ 2 + d ^ 2)) (h3 : a * d - b * c = 1) :
    a ^ 2 + b ^ 2 = 1 ∧ c = -b ∧ d = a := by
  have k1 : a * c + b * d = 0 := (mul_eq_zero.1 h1).resolve_left hN
  have k2 : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := mul_left_cancel₀ hN h2
  have k3 : (a ^ 2 + b ^ 2) ^ 2 = 1 := by
    have : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by ring
    rw [k1, h3, ← k2] at this
    linarith
  have k4 : a ^ 2 + b ^ 2 = 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have k5 : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by nlinarith
  have k6 : (a - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have k7 : (b + c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have k8 := pow_eq_zero_iff (two_ne_zero) |>.1 k6
  have k9 := pow_eq_zero_iff (two_ne_zero) |>.1 k7
  exact ⟨k4, by linarith, by linarith⟩

/- The function `(dλ(Y₁, X₂) + i dλ(X₁, Y₁)) / 2`. Where `(X₁, X₂)` and `(Y₁, Y₂)` are contact
frames adapted to one metric, it is the rotation from the first frame to the second one
(`rotS_spec`). -/
private noncomputable def rotS (dlam : TwoForm I (M := M))
    (X₁ X₂ Y₁ : SmoothVectorField I (M := M)) : Sm I M :=
  Sm.const I M (1 / 2) * ev₂ dlam Y₁ X₂ + Sm.const I M (Complex.I / 2) * ev₂ dlam X₁ Y₁

omit [FiniteDimensional ℝ E] in
private theorem rotS_apply (X₁ X₂ Y₁ : SmoothVectorField I (M := M)) (x : M) :
    (rotS dlam X₁ X₂ Y₁).1 x =
      ((dlam x (Y₁ x) (X₂ x) / 2 : ℝ) : ℂ) + ((dlam x (X₁ x) (Y₁ x) / 2 : ℝ) : ℂ) * Complex.I := by
  simp only [rotS, Sm.add_apply, Sm.mul_apply, Sm.const_apply, ev₂_apply]
  push_cast
  ring

omit [FiniteDimensional ℝ E] in
private theorem rotS_re (X₁ X₂ Y₁ : SmoothVectorField I (M := M)) (x : M) :
    ((rotS dlam X₁ X₂ Y₁).1 x).re = dlam x (Y₁ x) (X₂ x) / 2 := by
  rw [rotS_apply]
  simp

omit [FiniteDimensional ℝ E] in
private theorem rotS_im (X₁ X₂ Y₁ : SmoothVectorField I (M := M)) (x : M) :
    ((rotS dlam X₁ X₂ Y₁).1 x).im = dlam x (X₁ x) (Y₁ x) / 2 := by
  rw [rotS_apply]
  simp

/- Two contact frames adapted to the same metric differ by a rotation. -/
private theorem rotS_spec [T2Space M] {R : ∀ x : M, TangentSpace I x} (hE : finrank ℝ E = 3)
    (hc : IsContactForm3 I lam dlam) (hR : IsReebVectorField I lam dlam R)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {W W' : Set M}
    {X₁ X₂ Y₁ Y₂ : SmoothVectorField I (M := M)} (hF : IsContactFrameOn lam dlam W X₁ X₂)
    (hg : IsConformalOn g W X₁ X₂) (hF' : IsContactFrameOn lam dlam W' Y₁ Y₂)
    (hg' : IsConformalOn g W' Y₁ Y₂) {x : M} (hx : x ∈ W) (hx' : x ∈ W') :
    ‖(rotS dlam X₁ X₂ Y₁).1 x‖ = 1 ∧
      Y₁ x = ((rotS dlam X₁ X₂ Y₁).1 x).re • X₁ x + ((rotS dlam X₁ X₂ Y₁).1 x).im • X₂ x ∧
      Y₂ x = -((rotS dlam X₁ X₂ Y₁).1 x).im • X₁ x + ((rotS dlam X₁ X₂ Y₁).1 x).re • X₂ x := by
  have hs := apply_self_eq_zero hc.1 x
  rw [rotS_re, rotS_im]
  set a := dlam x (Y₁ x) (X₂ x) / 2 with ha
  set b := dlam x (X₁ x) (Y₁ x) / 2 with hb
  set c := dlam x (Y₂ x) (X₂ x) / 2 with hc'
  set d := dlam x (X₁ x) (Y₂ x) / 2 with hd
  have h1 : Y₁ x = a • X₁ x + b • X₂ x := by
    have := eq_frame_combination hE hc hR hF hx (Y₁ x)
    rwa [hF'.ker₁ x hx', zero_smul, zero_add] at this
  have h2 : Y₂ x = c • X₁ x + d • X₂ x := by
    have := eq_frame_combination hE hc hR hF hx (Y₂ x)
    rwa [hF'.ker₂ x hx', zero_smul, zero_add] at this
  obtain ⟨g1, g2⟩ := hg x hx
  obtain ⟨g3, g4⟩ := hg' x hx'
  have g5 : g.inner x (X₂ x) (X₁ x) = 0 := by rw [g.symm, g1]
  have hX₁ : X₁ x ≠ 0 := by
    intro h0
    have := hF.apply_eq_two x hx
    rw [h0, map_zero, zero_apply] at this
    norm_num at this
  have hN : g.inner x (X₁ x) (X₁ x) ≠ 0 := (g.pos x _ hX₁).ne'
  rw [h1, h2] at g3
  rw [h1, h2] at g4
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g1, g5, ← g2] at g3 g4
  have h3 := hF'.apply_eq_two x hx'
  rw [h1, h2] at h3
  have h4 := hF.apply_eq_two x hx
  have h5 : dlam x (X₂ x) (X₁ x) = -2 := by rw [apply_swap hc.1 x, h4]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs, h4, h5] at h3
  obtain ⟨k1, k2, k3⟩ := rotation_of_conformal (a := a) (b := b) (c := c) (d := d) hN
    (by linarith) (by linarith) (by linarith)
  refine ⟨?_, h1, ?_⟩
  · rw [rotS_apply, ← ha, ← hb]
    have : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
      exact k1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · rw [h2, k2, k3]

/- The imaginary part of `conj f` times the differential of `f`, as a covector. If `f` has absolute
value one near `x`, then `i` times this covector is the logarithmic derivative of `f` at `x`. -/
private noncomputable def logD (f : Sm I M) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (conj (f.1 x))).comp (mvfderiv I f.1 x))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem logD_apply (f : Sm I M) (x : M) (v : TangentSpace I x) :
    logD f x v = (conj (f.1 x) * mvfderiv I f.1 x v).im := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/- The derivative of a function of norm one near `x`. -/
private theorem mvfderiv_eq_logD {f : Sm I M} {V : Set M} (hV : IsOpen V) {x : M} (hx : x ∈ V)
    (hf : ∀ y ∈ V, ‖f.1 y‖ = 1) (v : TangentSpace I x) :
    mvfderiv I f.1 x v = Complex.I * ((logD f x v : ℝ) : ℂ) * f.1 x := by
  have h1 : (fun y ↦ (Sm.conj f).1 y * f.1 y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) :=
    eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ by
      change conj (f.1 y) * f.1 y = 1
      rw [Complex.conj_mul', hf y hy]
      norm_num
  have h2 : mvfderiv I (fun y ↦ (Sm.conj f).1 y * f.1 y) x v = 0 := by
    have h3 : mvfderiv I (fun y ↦ (Sm.conj f).1 y * f.1 y) x v =
        mvfderiv I (fun _ : M ↦ (1 : ℂ)) x v := by
      unfold mvfderiv
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1.mfderiv_eq]
      rfl
    rw [h3, mvfderiv_const]
    rfl
  rw [mvfderiv_mul_apply, mvfderiv_conj_apply, Sm.conj_apply] at h2
  set z := f.1 x with hz
  set d := mvfderiv I f.1 x v with hd
  have hz1 : z * conj z = 1 := by
    rw [Complex.mul_conj', hf x hx]
    norm_num
  -- `conj z * d` is purely imaginary
  have h4 : conj z * d = Complex.I * ((logD f x v : ℝ) : ℂ) := by
    have h5 : (conj z * d).re = 0 := by
      have h6 : conj z * d + conj (conj z * d) = 0 := by
        rw [map_mul, Complex.conj_conj]
        exact h2
      have h7 := congrArg Complex.re h6
      simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h7
      linarith
    apply Complex.ext
    · rw [h5]
      simp
    · rw [logD_apply, ← hz, ← hd]
      simp
  calc d = z * conj z * d := by rw [hz1, one_mul]
    _ = z * (conj z * d) := by ring
    _ = Complex.I * ((logD f x v : ℝ) : ℂ) * z := by rw [h4]; ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/- The logarithmic derivative of a product. -/
private theorem logD_mul {f f₁ f₂ : Sm I M} {V : Set M} (hV : IsOpen V) {x : M} (hx : x ∈ V)
    (h : ∀ y ∈ V, f.1 y = f₁.1 y * f₂.1 y) (h₁ : ‖f₁.1 x‖ = 1) (h₂ : ‖f₂.1 x‖ = 1)
    (v : TangentSpace I x) : logD f x v = logD f₁ x v + logD f₂ x v := by
  have e1 : mvfderiv I f.1 x v = mvfderiv I (fun y ↦ f₁.1 y * f₂.1 y) x v := by
    have h1 : f.1 =ᶠ[𝓝 x] fun y ↦ f₁.1 y * f₂.1 y := eventually_of_mem (hV.mem_nhds hx) h
    unfold mvfderiv
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1.mfderiv_eq]
    rfl
  rw [logD_apply, logD_apply, logD_apply, e1, mvfderiv_mul_apply, h x hx, ← Complex.add_im]
  congr 1
  have k1 : conj (f₁.1 x) * f₁.1 x = 1 := by rw [Complex.conj_mul', h₁]; norm_num
  have k2 : conj (f₂.1 x) * f₂.1 x = 1 := by rw [Complex.conj_mul', h₂]; norm_num
  rw [map_mul]
  linear_combination (conj (f₂.1 x) * mvfderiv I f₂.1 x v) * k1 +
    (conj (f₁.1 x) * mvfderiv I f₁.1 x v) * k2

/- **Existence of an atlas of contact frames.** On a compact Hausdorff contact three-manifold with
a Reeb field there are finitely many contact frames whose domains cover the manifold and which
differ by rotations on overlaps, together with a metric connection on the contact planes. -/
theorem exists_contactFrameAtlas [T2Space M] [CompactSpace M] {R : ∀ x : M, TangentSpace I x}
    (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    (hR : IsReebVectorField I lam dlam R) : Nonempty (ContactFrameAtlas lam dlam) := by
  classical
  have hRs := contMDiff_reeb hE hc hR
  obtain ⟨Rs, rfl⟩ : ∃ Rs : SmoothVectorField I (M := M), ⇑Rs = R := ⟨⟨R, hRs⟩, rfl⟩
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨g⟩ :=
    MathlibExt.Geometry.Manifold.RiemannianMetricExistenceWanted.riemannianMetricExistence
      (I := I) (M := M)
  choose W₀ hW₀ X₁₀ X₂₀ hF₀ hg₀ using exists_local_contactFrame hc hR g
  -- finitely many frames
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W₀ (fun x ↦ (hF₀ x).isOpen)
    (fun x _ ↦ mem_iUnion.2 ⟨x, hW₀ x⟩)
  let idx : Fin t.card → M := fun i ↦ (t.equivFin.symm i : M)
  let W := fun i ↦ W₀ (idx i)
  let X₁ := fun i ↦ X₁₀ (idx i)
  let X₂ := fun i ↦ X₂₀ (idx i)
  have hF : ∀ i, IsContactFrameOn lam dlam (W i) (X₁ i) (X₂ i) := fun i ↦ hF₀ _
  have hg : ∀ i, IsConformalOn g (W i) (X₁ i) (X₂ i) := fun i ↦ hg₀ _
  have hcov : ∀ x, ∃ i, x ∈ W i := by
    intro x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact ⟨t.equivFin ⟨y, hy⟩, by simpa [W, idx] using hxy⟩
  -- rotations
  let ρS : Fin t.card → Fin t.card → Sm I M := fun i j ↦ rotS dlam (X₁ i) (X₂ i) (X₁ j)
  have hspec : ∀ i j, ∀ x ∈ W i ∩ W j, _ := fun i j x hx ↦
    rotS_spec hE hc hR g (hF i) (hg i) (hF j) (hg j) hx.1 hx.2
  have hnorm : ∀ i j, ∀ x ∈ W i ∩ W j, ‖(ρS i j).1 x‖ = 1 := fun i j x hx ↦ (hspec i j x hx).1
  -- cocycle relation
  have hcoc : ∀ k i j, ∀ x ∈ W k ∩ (W i ∩ W j), (ρS k j).1 x = (ρS k i).1 x * (ρS i j).1 x := by
    intro k i j x hx
    obtain ⟨-, h1, h2⟩ := hspec k i x ⟨hx.1, hx.2.1⟩
    obtain ⟨-, h3, -⟩ := hspec i j x hx.2
    have hs := apply_self_eq_zero hc.1 x
    have h4 := (hF k).apply_eq_two x hx.1
    have h5 : dlam x (X₂ k x) (X₁ k x) = -2 := by rw [apply_swap hc.1 x, h4]
    have k1 : ((ρS k j).1 x).re = ((ρS k i).1 x * (ρS i j).1 x).re := by
      change ((rotS dlam (X₁ k) (X₂ k) (X₁ j)).1 x).re = _
      rw [rotS_re, h3, h1, h2, Complex.mul_re]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs, h4]
      ring
    have k2 : ((ρS k j).1 x).im = ((ρS k i).1 x * (ρS i j).1 x).im := by
      change ((rotS dlam (X₁ k) (X₂ k) (X₁ j)).1 x).im = _
      rw [rotS_im, h3, h1, h2, Complex.mul_im]
      simp only [map_add, map_smul, smul_eq_mul, hs, h4]
      ring
    exact Complex.ext k1 k2
  -- a partition of unity and the connection forms
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ W
    (fun i ↦ (hF i).isOpen) (fun x _ ↦ mem_iUnion.2 (hcov x))
  have hκ : ∀ i, ∃ a : OneForm I (M := M), ∀ x, a x = ∑ k, χ k x • logD (ρS k i) x := by
    intro i
    refine exists_oneForm_of_apply _ fun X ↦ ?_
    have h1 : (fun x ↦ (∑ k, χ k x • logD (ρS k i) x) (X x)) = fun x ↦
        ∑ k, χ k x * (conj ((ρS k i).1 x) * (der X (ρS k i)).1 x).im := by
      funext x
      rw [sum_apply]
      rfl
    rw [h1]
    refine ContMDiff.sum fun k _ ↦ (χ k).contMDiff.mul ?_
    exact Complex.imCLM.contDiff.contMDiff.comp (Sm.conj (ρS k i) * der X (ρS k i)).2
  choose κ hκ using hκ
  refine ⟨{ ι := Fin t.card
            W := W
            X₁ := X₁
            X₂ := X₂
            frame := hF
            cover := hcov
            rot := fun i j ↦ ⟨(ρS i j).1, (ρS i j).2⟩
            norm_rot := hnorm
            rot₁ := fun i j x hx ↦ (hspec i j x hx).2.1
            rot₂ := fun i j x hx ↦ (hspec i j x hx).2.2
            κ := κ
            trans_κ := fun i j x hx v ↦ ?_ }⟩
  have hij : IsOpen (W i ∩ W j) := (hF i).isOpen.inter (hF j).isOpen
  have h1 := mvfderiv_eq_logD hij hx (hnorm i j) v
  have h2 : κ j x v - κ i x v = logD (ρS i j) x v := by
    rw [hκ, hκ, sum_apply, sum_apply, ← Finset.sum_sub_distrib]
    have h3 : ∀ k, (χ k x • logD (ρS k j) x) v - (χ k x • logD (ρS k i) x) v =
        χ k x * logD (ρS i j) x v := by
      intro k
      by_cases hk : x ∈ W k
      · have h4 := logD_mul (f := ρS k j) (f₁ := ρS k i) (f₂ := ρS i j)
          ((hF k).isOpen.inter hij) ⟨hk, hx⟩ (hcoc k i j) (hnorm k i x ⟨hk, hx.1⟩)
          (hnorm i j x hx) v
        rw [smul_apply, smul_apply, h4, smul_eq_mul, smul_eq_mul]
        ring
      · have h4 : χ k x = 0 := by
          by_contra h0
          exact hk (hχ k (subset_tsupport _ h0))
        rw [h4]
        simp
    rw [Finset.sum_congr rfl fun k _ ↦ h3 k, ← Finset.sum_mul]
    have h5 : ∑ k, χ k x = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact χ.sum_eq_one (mem_univ x)
    rw [h5, one_mul]
  rw [h2]
  exact h1

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
