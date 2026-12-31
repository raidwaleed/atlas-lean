/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SeibergWitten
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.FrameCalculus
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SolutionSystem
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.Propagation

/-!
# The global system of a solution of the Seiberg-Witten equations

On a contact three-manifold a solution in the sense of `SWSolution` with parameter `r ≥ 0` gives a
`GlobalSystem`, with a bound that depends only on the atlas of contact frames, on the Reeb field and
on the lower-order terms of the equations.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/- A bundled smooth map to `ℂ` as an element of the algebra of smooth functions. -/
def Sm.ofMap (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : Sm I M := ⟨f, f.contMDiff⟩

@[simp] private theorem Sm.ofMap_apply (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (Sm.ofMap f).1 x = f x := rfl

/- A bundled smooth real map as an element of the algebra of smooth complex functions. -/
noncomputable def Sm.ofRealMap (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : Sm I M := Sm.ofReal f f.contMDiff

/- Converting a smooth real map to a smooth complex function takes each value to its complex
cast. -/
@[simp] theorem Sm.ofRealMap_apply (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    (Sm.ofRealMap f).1 x = (f x : ℂ) := rfl

section Gauge

/- The value at `x` of the covariant derivative of `f`, as a linear map of the tangent vector. -/
noncomputable def covD (f : Sm I M) (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x →ₗ[ℝ] ℂ where
  toFun v := mvfderiv I f.1 x v + Complex.I * ((α v : ℝ) : ℂ) * f.1 x
  map_add' v w := by
    rw [map_add, map_add]
    push_cast
    ring
  map_smul' c v := by
    rw [map_smul, map_smul]
    simp only [smul_eq_mul, RingHom.id_apply, Complex.real_smul]
    push_cast
    ring

/- The covariant derivative on a tangent vector is the ordinary derivative plus the imaginary
connection term. -/
theorem covD_apply (f : Sm I M) (x : M) (α : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    covD f x α v = mvfderiv I f.1 x v + Complex.I * ((α v : ℝ) : ℂ) * f.1 x := rfl

/- The differential of the product of smooth complex functions satisfies the product rule on
every tangent vector. -/
theorem mvfderiv_mul_apply (f g : Sm I M) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ f.1 y * g.1 y) x v =
      f.1 x * mvfderiv I g.1 x v + g.1 x * mvfderiv I f.1 x v := by
  classical
  have h := along_mul (X := Function.update (fun y : M ↦ (0 : TangentSpace I y)) x v)
    (Sm.mdiff f x) (Sm.mdiff g x)
  unfold along at h
  rwa [Function.update_self] at h

/- Complex conjugation commutes with the differential of a smooth complex function on a real
manifold. -/
theorem mvfderiv_conj_apply (f : Sm I M) (x : M) (v : TangentSpace I x) :
    mvfderiv I (Sm.conj f).1 x v = conj (mvfderiv I f.1 x v) := by
  classical
  have h := along_clm (X := Function.update (fun y : M ↦ (0 : TangentSpace I y)) x v)
    Complex.conjCLE.toContinuousLinearMap (Sm.mdiff f x)
  unfold along at h
  rwa [Function.update_self] at h

/- **Change of trivialization.** Let `f' = G f` on an open set, and let the differential of `G` at
the point `x` of this set be `i (α - α') G x`. Then the covariant derivative of `f'` at `x` for the
connection form `α'` is `G x` times that of `f` for `α`. -/
theorem covD_gauge {x : M} {V : Set M} (hV : IsOpen V) (hx : x ∈ V) {f f' G : Sm I M}
    (hf : ∀ y ∈ V, f'.1 y = G.1 y * f.1 y) (α α' : TangentSpace I x →L[ℝ] ℝ)
    (hG : ∀ v, mvfderiv I G.1 x v = Complex.I * ((α v - α' v : ℝ) : ℂ) * G.1 x)
    (v : TangentSpace I x) : covD f' x α' v = G.1 x * covD f x α v := by
  have h1 : mvfderiv I f'.1 x v = mvfderiv I (fun y ↦ G.1 y * f.1 y) x v := by
    have h : f'.1 =ᶠ[𝓝 x] fun y ↦ G.1 y * f.1 y := eventually_of_mem (hV.mem_nhds hx) hf
    unfold mvfderiv
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.mfderiv_eq]
    rfl
  rw [covD_apply, covD_apply, h1, mvfderiv_mul_apply, hG, hf x hx]
  push_cast
  ring

/- Let `D' = g D` with `‖g‖ = 1`, and rotate two of three vectors. The sum of the squared norms of
the values of `D'` on the new vectors is that of the values of `D` on the old ones. -/
private theorem sum_norm_sq_rotate {W : Type*} [AddCommGroup W] [Module ℝ W] (D D' : W →ₗ[ℝ] ℂ)
    {g : ℂ}
    (hg : ‖g‖ = 1) (hD : ∀ v, D' v = g * D v) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    {v₀ v₁ v₂ v₁' v₂' : W} (h₁ : v₁' = a • v₁ + b • v₂) (h₂ : v₂' = -b • v₁ + a • v₂) :
    ‖D' v₀‖ ^ 2 + ‖D' v₁'‖ ^ 2 + ‖D' v₂'‖ ^ 2 = ‖D v₀‖ ^ 2 + ‖D v₁‖ ^ 2 + ‖D v₂‖ ^ 2 := by
  rw [hD, hD, hD, norm_mul, norm_mul, norm_mul, hg, one_mul, one_mul, one_mul, h₁, h₂]
  simp only [map_add, map_smul, Complex.real_smul]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination ((D v₁).re ^ 2 + (D v₁).im ^ 2 + (D v₂).re ^ 2 + (D v₂).im ^ 2) * hab

end Gauge

variable [IsManifold I ∞ M]

/- Using the sum of two connection components along a frame field gives the covariant derivative
for the sum of the forms on that field. -/
theorem Pd_ev₁_add_apply (X : Fin 3 → SmoothVectorField I (M := M)) (a b : OneForm I (M := M))
    (j : Fin 3) (f : Sm I M) (x : M) :
    (Pd X (fun j ↦ ev₁ a (X j) + ev₁ b (X j)) j f).1 x = covD f x (a x + b x) (X j x) := by
  rw [Pd_apply, covD_apply, Sm.add_apply, ev₁_apply, ev₁_apply, add_apply]
  push_cast
  rfl

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] {lam : OneForm I (M := M)}
  {dlam : TwoForm I (M := M)}

omit [T2Space M] [I.Boundaryless] in
private theorem structC_swap (Rs X₁ X₂ : SmoothVectorField I (M := M)) (i j k : Fin 3) :
    structC lam dlam Rs X₁ X₂ i j k = -structC lam dlam Rs X₁ X₂ j i k := by
  have h : ∀ x, lieB (frame3 Rs X₁ X₂ i) (frame3 Rs X₁ X₂ j) x =
      -lieB (frame3 Rs X₁ X₂ j) (frame3 Rs X₁ X₂ i) x := by
    intro x
    rw [lieB_apply, lieB_apply]
    exact mlieBracket_swap_apply
  apply Subtype.ext
  funext x
  fin_cases k
  · change ((lam x _ : ℝ) : ℂ) = -((lam x _ : ℝ) : ℂ)
    rw [h x, map_neg, Complex.ofReal_neg]
  · change (1 / 2 : ℂ) * ((dlam x _ _ : ℝ) : ℂ) = -((1 / 2 : ℂ) * ((dlam x _ _ : ℝ) : ℂ))
    rw [h x, map_neg, neg_apply, Complex.ofReal_neg]
    ring
  · change (1 / 2 : ℂ) * ((dlam x _ _ : ℝ) : ℂ) = -((1 / 2 : ℂ) * ((dlam x _ _ : ℝ) : ℂ))
    rw [h x, map_neg, Complex.ofReal_neg]
    ring

omit [I.Boundaryless] in
/- In dimension three, on the domain of a contact frame completed by the Reeb field, the expression
`Fc` for the components of a one-form `a` is its curvature on the frame fields. -/
theorem Fc_eq_curv (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    {Rs : SmoothVectorField I (M := M)} (hR : IsReebVectorField I lam dlam Rs) {W : Set M}
    {X₁ X₂ : SmoothVectorField I (M := M)} (hF : IsContactFrameOn lam dlam W X₁ X₂)
    (a : OneForm I (M := M)) (i j : Fin 3) {x : M} (hx : x ∈ W) :
    (Fc (frame3 Rs X₁ X₂) (fun j ↦ ev₁ a (frame3 Rs X₁ X₂ j)) (structC lam dlam Rs X₁ X₂) i j).1 x =
      ((curv a (frame3 Rs X₁ X₂ i) (frame3 Rs X₁ X₂ j) x : ℝ) : ℂ) := by
  have h1 := eq_frame_combination hE hc hR hF hx (lieB (frame3 Rs X₁ X₂ i) (frame3 Rs X₁ X₂ j) x)
  have h2 := congrArg (a x) h1
  simp only [map_add, map_smul, smul_eq_mul] at h2
  have h3 : a x (mlieBracket I (frame3 Rs X₁ X₂ i) (frame3 Rs X₁ X₂ j) x) = _ := h2
  have f0 : frame3 Rs X₁ X₂ 0 = Rs := rfl
  have f1 : frame3 Rs X₁ X₂ 1 = X₁ := rfl
  have f2 : frame3 Rs X₁ X₂ 2 = X₂ := rfl
  rw [Fc, Fin.sum_univ_three, Sm.sub_apply, Sm.sub_apply, ev₁, ev₁, der_ofReal, der_ofReal, curv,
    h3, f0, f1, f2]
  simp only [structC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Sm.add_apply, Sm.mul_apply, Sm.const_apply, ev₁_apply, ev₂_apply]
  push_cast
  ring

variable {𝓕 : ContactFrameAtlas lam dlam} {k : 𝓕.ι → SWCoefficients I M}
  {Rs : SmoothVectorField I (M := M)} {r : ℝ}

/- The three fields `Rs`, `X₁` and `X₂` for the frame with index `i` of an atlas. In the
applications `Rs` is the Reeb field. -/
def fX (𝓕 : ContactFrameAtlas lam dlam) (Rs : SmoothVectorField I (M := M)) (i : 𝓕.ι) :
    Fin 3 → SmoothVectorField I (M := M) :=
  frame3 Rs (𝓕.X₁ i) (𝓕.X₂ i)

/- The functions `structC` for the frame with index `i`. In dimension three, and when `Rs` is the
Reeb field, they are the structure functions of the frame on its domain. -/
noncomputable def fC (𝓕 : ContactFrameAtlas lam dlam) (Rs : SmoothVectorField I (M := M))
    (i : 𝓕.ι) : Fin 3 → Fin 3 → Fin 3 → Sm I M :=
  structC lam dlam Rs (𝓕.X₁ i) (𝓕.X₂ i)

/- The component along the field `j` of the connection form of the contact plane in the frame with
index `i`. -/
noncomputable def fK (𝓕 : ContactFrameAtlas lam dlam) (Rs : SmoothVectorField I (M := M))
    (i : 𝓕.ι) (j : Fin 3) : Sm I M :=
  ev₁ (𝓕.κ i) (fX 𝓕 Rs i j)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
/- Every sufficiently large real number bounds all values in a finite family of smooth complex
functions on a compact manifold. -/
theorem eventually_common_bound [CompactSpace M] {ι : Type*} [Finite ι] (f : ι → Sm I M) :
    ∀ᶠ B : ℝ in atTop, ∀ i x, ‖(f i).1 x‖ ≤ B := by
  obtain ⟨K, -, hK⟩ := exists_common_bound f
  filter_upwards [eventually_ge_atTop K] with B hB i x
  exact (hK i x).trans hB

omit [T2Space M] [I.Boundaryless] in
/- **Uniform bound for the coefficients.** On a compact manifold the coefficients of the equations
in all frames of the atlas satisfy `CoefBounds` with one constant `B ≥ 1`. -/
theorem exists_coefBounds [CompactSpace M] (𝓕 : ContactFrameAtlas lam dlam)
    (k : 𝓕.ι → SWCoefficients I M) (Rs : SmoothVectorField I (M := M)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i, CoefBounds (fX 𝓕 Rs i) (fC 𝓕 Rs i) (Sm.ofMap (k i).c₁)
      (Sm.ofMap (k i).c₂) (Sm.ofRealMap (k i).h₁₂) (Sm.ofRealMap (k i).h₀₁)
      (Sm.ofRealMap (k i).h₀₂) (fK 𝓕 Rs i) B := by
  have := 𝓕.fintype
  let X := fun a ↦ fX 𝓕 Rs a
  let c := fun a ↦ fC 𝓕 Rs a
  let c₁ := fun a ↦ Sm.ofMap (k a).c₁
  let c₂ := fun a ↦ Sm.ofMap (k a).c₂
  let h₁₂ := fun a ↦ Sm.ofRealMap (k a).h₁₂
  let h₀₁ := fun a ↦ Sm.ofRealMap (k a).h₀₁
  let h₀₂ := fun a ↦ Sm.ofRealMap (k a).h₀₂
  let K := fun a ↦ fK 𝓕 Rs a
  have e0 := eventually_common_bound fun z : 𝓕.ι × Fin 3 × Fin 3 × Fin 3 ↦
    c z.1 z.2.1 z.2.2.1 z.2.2.2
  have e1 := eventually_common_bound fun z : 𝓕.ι × Fin 3 × Fin 3 × Fin 3 × Fin 3 ↦
    der (X z.1 z.2.1) (c z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  have e2 := eventually_common_bound c₁
  have e3 := eventually_common_bound c₂
  have e4 := eventually_common_bound h₁₂
  have e5 := eventually_common_bound h₀₁
  have e6 := eventually_common_bound h₀₂
  have e7 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦ der (X z.1 z.2) (h₁₂ z.1)
  have e8 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦ der (X z.1 z.2) (h₀₁ z.1)
  have e9 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦ der (X z.1 z.2) (h₀₂ z.1)
  have e10 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦ K z.1 z.2
  have e11 := eventually_common_bound fun z : 𝓕.ι × Fin 3 × Fin 3 ↦
    Fc (X z.1) (K z.1) (c z.1) z.2.1 z.2.2
  have e12 := eventually_common_bound fun z : 𝓕.ι × Fin 3 × Fin 3 × Fin 3 ↦
    der (X z.1 z.2.1) (Fc (X z.1) (K z.1) (c z.1) z.2.2.1 z.2.2.2)
  have e13 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦ coefUU (c z.1) z.2
  have e14 := eventually_common_bound fun z : 𝓕.ι × Fin 3 × Fin 3 ↦
    der (X z.1 z.2.1) (coefUU (c z.1) z.2.2)
  have e15 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦ coefUW (c z.1) (c₁ z.1) (c₂ z.1) z.2
  have e16 := eventually_common_bound fun z : 𝓕.ι × Fin 3 × Fin 3 ↦
    der (X z.1 z.2.1) (coefUW (c z.1) (c₁ z.1) (c₂ z.1) z.2.2)
  have e17 := eventually_common_bound fun a ↦
    coefUw' (X a) (c a) (c₁ a) (c₂ a) (h₀₁ a) (h₀₂ a) (K a)
  have e18 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦ der (X z.1 z.2)
    (coefUw' (X z.1) (c z.1) (c₁ z.1) (c₂ z.1) (h₀₁ z.1) (h₀₂ z.1) (K z.1))
  have e19 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦ coefWU (c z.1) z.2
  have e20 := eventually_common_bound fun z : 𝓕.ι × Fin 3 × Fin 3 ↦
    der (X z.1 z.2.1) (coefWU (c z.1) z.2.2)
  have e21 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦
    coefWW' (c z.1) (c₁ z.1) (c₂ z.1) (K z.1) z.2
  have e22 := eventually_common_bound fun z : 𝓕.ι × Fin 3 × Fin 3 ↦
    der (X z.1 z.2.1) (coefWW' (c z.1) (c₁ z.1) (c₂ z.1) (K z.1) z.2.2)
  have e23 := eventually_common_bound fun a ↦ coefWu (h₀₁ a) (h₀₂ a)
  have e24 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦
    der (X z.1 z.2) (coefWu (h₀₁ z.1) (h₀₂ z.1))
  have e25 := eventually_common_bound fun a ↦ coefWw' (X a) (c a) (c₁ a) (c₂ a) (h₁₂ a) (K a)
  have e26 := eventually_common_bound fun z : 𝓕.ι × Fin 3 ↦ der (X z.1 z.2)
    (coefWw' (X z.1) (c z.1) (c₁ z.1) (c₂ z.1) (h₁₂ z.1) (K z.1))
  obtain ⟨B, hB1, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| e0.and <|
    e1.and <| e2.and <| e3.and <| e4.and <| e5.and <| e6.and <| e7.and <| e8.and <| e9.and <|
    e10.and <| e11.and <| e12.and <| e13.and <| e14.and <| e15.and <| e16.and <| e17.and <|
    e18.and <| e19.and <| e20.and <| e21.and <| e22.and <| e23.and <| e24.and <| e25.and e26).exists
  refine ⟨B, hB1, fun a ↦ ?_⟩
  exact
    { bc := fun i j m x ↦ d0 (a, i, j, m) x
      bc' := fun l i j m x ↦ d1 (a, l, i, j, m) x
      bc₁ := d2 a
      bc₂ := d3 a
      bh₁₂ := d4 a
      bh₀₁ := d5 a
      bh₀₂ := d6 a
      bh₁₂' := fun l ↦ d7 (a, l)
      bh₀₁' := fun l ↦ d8 (a, l)
      bh₀₂' := fun l ↦ d9 (a, l)
      bK := fun j ↦ d10 (a, j)
      bF := fun i j ↦ d11 (a, i, j)
      bF' := fun l i j ↦ d12 (a, l, i, j)
      buu := fun m ↦ d13 (a, m)
      buu' := fun l m ↦ d14 (a, l, m)
      buW := fun m ↦ d15 (a, m)
      buW' := fun l m ↦ d16 (a, l, m)
      buw := d17 a
      buw' := fun l ↦ d18 (a, l)
      bwU := fun m ↦ d19 (a, m)
      bwU' := fun l m ↦ d20 (a, l, m)
      bwW := fun m ↦ d21 (a, m)
      bwW' := fun l m ↦ d22 (a, l, m)
      bwu := d23 a
      bwu' := fun l ↦ d24 (a, l)
      bww := d25 a
      bww' := fun l ↦ d26 (a, l) }

/- The equations of a solution in terms of covariant derivatives in the frame. -/
private theorem isSWOn_of_solution (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    (hR : IsReebVectorField I lam dlam Rs) (σ : SWSolution Rs 𝓕 k r) (p : σ.κ) :
    IsSWOn (fX 𝓕 Rs (σ.i p)) (fC 𝓕 Rs (σ.i p)) (Sm.ofMap (k (σ.i p)).c₁)
      (Sm.ofMap (k (σ.i p)).c₂) (Sm.ofRealMap (k (σ.i p)).h₁₂) (Sm.ofRealMap (k (σ.i p)).h₀₁)
      (Sm.ofRealMap (k (σ.i p)).h₀₂) r (σ.V p) (fun j ↦ ev₁ (σ.a p) (fX 𝓕 Rs (σ.i p) j))
      (Sm.ofMap (σ.u p)) (Sm.ofMap (σ.w p)) := by
  have hF := 𝓕.frame (σ.i p)
  have heq := σ.eqs p
  refine ⟨σ.isOpen p, fun j ↦ conj_ev₁ _ _, fun i j f x hx ↦
    hasStructure_frame3 hE hc hR hF i j f x (σ.subset p hx), fun x hx ↦ heq.dirac₁ x hx,
    fun x hx ↦ heq.dirac₂ x hx, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine (Fc_eq_curv hE hc hR hF (σ.a p) 1 2 (σ.subset p hx)).trans ?_
    have h : curv (σ.a p) (𝓕.X₁ (σ.i p)) (𝓕.X₂ (σ.i p)) x = _ := heq.curv₁₂ x hx
    change ((curv (σ.a p) (𝓕.X₁ (σ.i p)) (𝓕.X₂ (σ.i p)) x : ℝ) : ℂ) = _
    rw [h, Nm_apply, Nm_apply]
    simp only [Sm.ofMap_apply, Sm.ofRealMap_apply]
    push_cast
    ring
  · refine (Fc_eq_curv hE hc hR hF (σ.a p) 0 1 (σ.subset p hx)).trans ?_
    have h : curv (σ.a p) Rs (𝓕.X₁ (σ.i p)) x = _ := heq.curv₀₁ x hx
    change ((curv (σ.a p) Rs (𝓕.X₁ (σ.i p)) x : ℝ) : ℂ) = _
    have e := Complex.add_conj (conj (σ.u p x) * σ.w p x)
    rw [map_mul, Complex.conj_conj, mul_comm (σ.u p x)] at e
    rw [h]
    simp only [Sm.ofMap_apply, Sm.ofRealMap_apply, Sm.conj_apply]
    rw [e]
    push_cast
    ring
  · refine (Fc_eq_curv hE hc hR hF (σ.a p) 0 2 (σ.subset p hx)).trans ?_
    have h : curv (σ.a p) Rs (𝓕.X₂ (σ.i p)) x = _ := heq.curv₀₂ x hx
    change ((curv (σ.a p) Rs (𝓕.X₂ (σ.i p)) x : ℝ) : ℂ) = _
    have e := Complex.sub_conj (conj (σ.u p x) * σ.w p x)
    rw [map_mul, Complex.conj_conj, mul_comm (σ.u p x)] at e
    rw [h]
    simp only [Sm.ofMap_apply, Sm.ofRealMap_apply, Sm.conj_apply]
    rw [e]
    push_cast
    linear_combination (2 * r * ((conj (σ.u p x) * σ.w p x).im : ℂ)) * Complex.I_sq

/- **The global system of a solution.** The components and the connection forms of a solution of
the Seiberg-Witten equations with parameter `r ≥ 0`, whose coefficients are bounded by `B ≥ 1` in
the sense of `CoefBounds`, form a `GlobalSystem` with the bound `3 B`. -/
noncomputable def toGlobal (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    (hR : IsReebVectorField I lam dlam Rs) (σ : SWSolution Rs 𝓕 k r) (hr : 0 ≤ r) {B : ℝ}
    (hB1 : 1 ≤ B) (hB : ∀ i, CoefBounds (fX 𝓕 Rs i) (fC 𝓕 Rs i) (Sm.ofMap (k i).c₁)
      (Sm.ofMap (k i).c₂) (Sm.ofRealMap (k i).h₁₂) (Sm.ofRealMap (k i).h₀₁)
      (Sm.ofRealMap (k i).h₀₂) (fK 𝓕 Rs i) B) : GlobalSystem I M r (3 * B) where
  κ := σ.κ
  V := σ.V
  cover := σ.cover
  X p := fX 𝓕 Rs (σ.i p)
  A p j := ev₁ (σ.a p) (fX 𝓕 Rs (σ.i p) j)
  A' p j := ev₁ (σ.a p) (fX 𝓕 Rs (σ.i p) j) + fK 𝓕 Rs (σ.i p) j
  u p := Sm.ofMap (σ.u p)
  w p := Sm.ofMap (σ.w p)
  sys p := by
    exact (isSWOn_of_solution hE hc hR σ p).estSystem (fun i j l ↦ structC_swap _ _ _ i j l) hr
      (fun _ ↦ conj_ev₁ _ _) hB1 (hB (σ.i p))
  norm_u p q x hx := by
    simp only [Sm.ofMap_apply]
    rw [σ.trans_u p q x hx, norm_mul, σ.norm_g p q x hx, one_mul]
  norm_w p q x hx := by
    have hW : x ∈ 𝓕.W (σ.i p) ∩ 𝓕.W (σ.i q) := ⟨σ.subset p hx.1, σ.subset q hx.2⟩
    simp only [Sm.ofMap_apply]
    rw [σ.trans_w p q x hx, norm_mul, norm_mul, σ.norm_g p q x hx, Complex.norm_conj,
      𝓕.norm_rot _ _ x hW, one_mul, one_mul]
  n1_u p q x hx := by
    have hW : x ∈ 𝓕.W (σ.i p) ∩ 𝓕.W (σ.i q) := ⟨σ.subset p hx.1, σ.subset q hx.2⟩
    have hg := covD_gauge ((σ.isOpen p).inter (σ.isOpen q)) hx
      (f := Sm.ofMap (σ.u p)) (f' := Sm.ofMap (σ.u q)) (G := Sm.ofMap (σ.g p q))
      (fun y hy ↦ σ.trans_u p q y hy) (σ.a p x) (σ.a q x) (fun v ↦ σ.trans_a p q x hx v)
    have hab : (𝓕.rot (σ.i p) (σ.i q) x).re ^ 2 + (𝓕.rot (σ.i p) (σ.i q) x).im ^ 2 = 1 := by
      have := 𝓕.norm_rot _ _ x hW
      rw [← Complex.sq_norm_sub_sq_re, this]
      ring
    have h := sum_norm_sq_rotate (covD (Sm.ofMap (σ.u p)) x (σ.a p x))
      (covD (Sm.ofMap (σ.u q)) x (σ.a q x)) (σ.norm_g p q x hx) hg hab (v₀ := Rs x)
      (𝓕.rot₁ _ _ x hW) (𝓕.rot₂ _ _ x hW)
    unfold n1
    congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact h.symm
  n1_w p q x hx := by
    have hW : x ∈ 𝓕.W (σ.i p) ∩ 𝓕.W (σ.i q) := ⟨σ.subset p hx.1, σ.subset q hx.2⟩
    have hG : ∀ v, mvfderiv I (Sm.ofMap (σ.g p q) * Sm.conj (Sm.ofMap (𝓕.rot (σ.i p) (σ.i q)))).1
        x v = Complex.I * (((σ.a p x + 𝓕.κ (σ.i p) x) v - (σ.a q x + 𝓕.κ (σ.i q) x) v : ℝ) : ℂ) *
          (Sm.ofMap (σ.g p q) * Sm.conj (Sm.ofMap (𝓕.rot (σ.i p) (σ.i q)))).1 x := by
      intro v
      have e1 := mvfderiv_mul_apply (Sm.ofMap (σ.g p q))
        (Sm.conj (Sm.ofMap (𝓕.rot (σ.i p) (σ.i q)))) x v
      have e2 := mvfderiv_conj_apply (Sm.ofMap (𝓕.rot (σ.i p) (σ.i q))) x v
      have e3 : mvfderiv I (Sm.ofMap (σ.g p q)).1 x v = _ := σ.trans_a p q x hx v
      have e4 : mvfderiv I (Sm.ofMap (𝓕.rot (σ.i p) (σ.i q))).1 x v = _ :=
        𝓕.trans_κ (σ.i p) (σ.i q) x hW v
      rw [e2, e4, e3] at e1
      refine e1.trans ?_
      simp only [Sm.mul_apply, Sm.conj_apply, Sm.ofMap_apply, add_apply, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      push_cast
      ring
    have hg := covD_gauge ((σ.isOpen p).inter (σ.isOpen q)) hx
      (f := Sm.ofMap (σ.w p)) (f' := Sm.ofMap (σ.w q))
      (G := Sm.ofMap (σ.g p q) * Sm.conj (Sm.ofMap (𝓕.rot (σ.i p) (σ.i q))))
      (fun y hy ↦ by
        simp only [Sm.ofMap_apply, Sm.mul_apply, Sm.conj_apply]
        rw [σ.trans_w p q y hy, mul_assoc]) (σ.a p x + 𝓕.κ (σ.i p) x)
        (σ.a q x + 𝓕.κ (σ.i q) x) hG
    have hab : (𝓕.rot (σ.i p) (σ.i q) x).re ^ 2 + (𝓕.rot (σ.i p) (σ.i q) x).im ^ 2 = 1 := by
      have := 𝓕.norm_rot _ _ x hW
      rw [← Complex.sq_norm_sub_sq_re, this]
      ring
    have hGn : ‖(Sm.ofMap (σ.g p q) * Sm.conj (Sm.ofMap (𝓕.rot (σ.i p) (σ.i q)))).1 x‖ = 1 := by
      simp only [Sm.mul_apply, Sm.conj_apply, Sm.ofMap_apply]
      rw [norm_mul, Complex.norm_conj, σ.norm_g p q x hx, 𝓕.norm_rot _ _ x hW, one_mul]
    have h := sum_norm_sq_rotate (covD (Sm.ofMap (σ.w p)) x (σ.a p x + 𝓕.κ (σ.i p) x))
      (covD (Sm.ofMap (σ.w q)) x (σ.a q x + 𝓕.κ (σ.i q) x)) hGn hg hab (v₀ := Rs x)
      (𝓕.rot₁ _ _ x hW) (𝓕.rot₂ _ _ x hW)
    unfold n1
    congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    unfold fK
    simp only [Pd_ev₁_add_apply]
    exact h.symm

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
