/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurveVectorBundles
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import MathlibExt.AlgebraicGeometry.CoherentEuler.Extension
import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Vector bundles in short exact sequences

A vector bundle of rank `r` on a scheme is a sheaf of modules which is locally isomorphic to a sum
of `r` copies of the structure sheaf (`IsVectorBundle`). Let `0 → E₁ → E₂ → E₃ → 0` be a short exact
sequence of sheaves of modules on an arbitrary scheme.

* `IsVectorBundle.of_X₁_X₃`: if `E₁` and `E₃` are vector bundles of ranks `a` and `b`, then `E₂` is
  a vector bundle of rank `a + b`.
* `IsVectorBundle.of_X₂_X₃`: if `E₂` and `E₃` are vector bundles of ranks `a` and `b`, then `E₁` is
  a vector bundle of rank `a - b`.
* `IsVectorBundle.rank_le_of_epi`: if there is an epimorphism from a vector bundle of rank `a` to
  one of rank `b` on a nonempty scheme, then `b ≤ a`.

The proofs use frames: sections over an open subset `V` whose restrictions form a basis of the
sections over every open subset of `V`. A vector bundle has a frame around every point
(`IsVectorBundle.exists_basis`). Conversely, a sheaf of modules with a frame around every point is a
vector bundle, because the coordinates with respect to a frame are morphisms to the structure sheaf.

For an extension, a frame of `E₃` lifts to `E₂` locally, and together with a frame of `E₁` the lifts
are a frame of `E₂`. For a kernel, take frames of `E₂` and `E₃` around a point. The lifts of the
frame of `E₃` give a right inverse of the matrix of `E₂ → E₃`. So a square submatrix is invertible
at the point, and then around it: a part of the frame of `E₂` maps to a frame of `E₃`. The other
sections of the frame of `E₂`, minus combinations of this part, are a frame of `E₁`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)
open MathlibExt.AlgebraicGeometry.FlasqueModules MathlibExt.AlgebraicGeometry.SectionExt
open MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles

variable {X : Scheme.{u}}

/-! ### Frames -/

-- Restriction of a finite sum of sections.
private theorem rs_sum (F : X.Modules) {V U : X.Opens} (h : V ≤ U) {ι : Type*} (t : Finset ι)
    (s : ι → Γ(F, U)) : rs F h (∑ i ∈ t, s i) = ∑ i ∈ t, rs F h (s i) :=
  map_sum (ConcreteCategory.hom (F.presheaf.map (homOfLE h).op)) _ _

-- The linear map from families of functions to sections of `M` given by sections over `V`.
private noncomputable abbrev comb (M : X.Modules) {ι : Type*} [Fintype ι] {V W : X.Opens}
    (h : W ≤ V) (e : ι → Γ(M, V)) : (ι → Γ(X, W)) →ₗ[Γ(X, W)] Γ(M, W) :=
  Fintype.linearCombination Γ(X, W) fun i ↦ rs M h (e i)

-- The sections `e i` of `M` over `V` give a basis of the sections over every open subset of `V`.
private def IsFrame (M : X.Modules) {ι : Type*} [Fintype ι] {V : X.Opens} (e : ι → Γ(M, V)) :
    Prop :=
  ∀ (W : X.Opens) (h : W ≤ V), Function.Bijective (comb M h e)

-- A vector bundle has a frame around every point.
private theorem exists_isFrame {M : X.Modules} {n : ℕ} (hM : IsVectorBundle M n) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ e : Fin n → Γ(M, V), IsFrame M e := by
  obtain ⟨V, hx, e, he⟩ := hM.exists_basis x
  refine ⟨V, hx, e, fun W h ↦ ?_⟩
  obtain ⟨b, hb⟩ := he W h
  have h₁ : comb M h e = b.equivFun.symm := by
    ext a
    simp only [comb, LinearMap.coe_comp, Function.comp_apply, Fintype.linearCombination_apply,
      LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply, hb]
  rw [h₁]
  exact b.equivFun.symm.bijective

-- The restriction of a frame to a smaller open subset is a frame.
private theorem IsFrame.mono {M : X.Modules} {ι : Type*} [Fintype ι] {V V' : X.Opens}
    {e : ι → Γ(M, V)} (he : IsFrame M e) (h : V' ≤ V) : IsFrame M fun i ↦ rs M h (e i) := by
  intro W hW
  have h₁ : comb M hW (fun i ↦ rs M h (e i)) = comb M (hW.trans h) e := by
    simp only [comb, rs_rs]
  rw [h₁]
  exact he W _

-- A frame with another set of indices.
private theorem IsFrame.reindex {M : X.Modules} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : X.Opens} {e : ι → Γ(M, V)} (he : IsFrame M e) (σ : κ ≃ ι) :
    IsFrame M fun j ↦ e (σ j) := by
  intro W h
  have h₁ : (comb M h fun j ↦ e (σ j)) =
      comb M h e ∘ₗ (LinearEquiv.funCongrLeft Γ(X, W) Γ(X, W) σ.symm).toLinearMap := by
    refine LinearMap.ext fun a ↦ ?_
    simp only [comb, LinearMap.coe_comp, Function.comp_apply, Fintype.linearCombination_apply,
      LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    exact Fintype.sum_equiv σ _ _ fun j ↦ by rw [Equiv.symm_apply_apply]
  rw [h₁]
  exact (he W h).comp (LinearEquiv.bijective _)

-- A morphism of sheaves of modules from its values on sections.
private noncomputable def homOf {F G : X.Modules} (φ : ∀ U : X.Opens, Γ(F, U) →ₗ[Γ(X, U)] Γ(G, U))
    (hφ : ∀ (U W : X.Opens) (h : W ≤ U) (t : Γ(F, U)), φ W (rs F h t) = rs G h (φ U t)) : F ⟶ G :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (φ U.unop).toAddMonoidHom
      naturality U W i := by
        ext t
        exact hφ _ _ (leOfHom i.unop) t }
    fun U a t ↦ (φ U.unop).map_smul a t⟩

-- A sheaf of modules with a frame over the whole scheme is a trivial bundle.
private theorem IsFrame.nonempty_iso {N : X.Modules} {n : ℕ} {e : Fin n → Γ(N, ⊤)}
    (he : IsFrame N e) : Nonempty (N ≅ trivialBundle X n) := by
  classical
  let E (U : X.Opens) : (Fin n → Γ(X, U)) ≃ₗ[Γ(X, U)] Γ(N, U) :=
    LinearEquiv.ofBijective (comb N le_top e) (he U le_top)
  have hE (U W : X.Opens) (h : W ≤ U) (a : Fin n → Γ(X, U)) :
      rs N h (E U a) = E W fun i ↦ ro h (a i) := by
    change rs N h (Fintype.linearCombination _ _ a) = Fintype.linearCombination _ _ _
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, rs_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (rs_smul N h _ _).trans (congrArg _ (rs_rs N _ h _))
  have hE' (U : X.Opens) (i : Fin n) (a : Γ(X, U)) :
      (E U).symm (a • rs N le_top (e i)) = Pi.single i a := by
    rw [LinearEquiv.symm_apply_eq]
    exact (Fintype.linearCombination_apply_single Γ(X, U)
      (fun i ↦ rs N (le_top : U ≤ ⊤) (e i)) i a).symm
  -- the coordinates and the sections as morphisms
  let c (i : Fin n) : N ⟶ structureModule X := homOf (G := structureModule X)
    (fun U ↦ (LinearMap.proj i : (Fin n → Γ(X, U)) →ₗ[Γ(X, U)] Γ(X, U)) ∘ₗ
      (E U).symm.toLinearMap) fun U W h t ↦ by
      obtain ⟨a, rfl⟩ := (E U).surjective t
      change (E W).symm (rs N h (E U a)) i = ro h ((E U).symm (E U a) i)
      rw [hE, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  let s (i : Fin n) : structureModule X ⟶ N := homOf (F := structureModule X)
    (fun U ↦ LinearMap.toSpanSingleton Γ(X, U) Γ(N, U) (rs N le_top (e i))) fun U W h t ↦
      ((rs_smul N h _ _).trans (congrArg _ (rs_rs N _ h _))).symm
  let B : Bicone fun _ : Fin n ↦ structureModule X :=
    { pt := N
      π := c
      ι := s
      ι_π := fun i j ↦ by
        refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
        ext a
        change (E U).symm ((show Γ(X, U) from a) • rs N (le_top : U ≤ ⊤) (e i)) j = _
        rw [hE']
        by_cases h : i = j
        · subst h
          rw [Pi.single_eq_same, dite_eq_left rfl]
          rfl
        · rw [Pi.single_eq_of_ne (Ne.symm h), dite_eq_right h]
          rfl }
  have hB : B.IsBilimit := isBilimitOfTotal B (by
    refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
    ext t
    let ev : (N ⟶ N) →+ Γ(N, U) := AddMonoidHom.mk' (fun φ ↦ φ.app U t) fun _ _ ↦ rfl
    change ev (∑ j, c j ≫ s j) = t
    rw [map_sum]
    refine Eq.trans ?_ ((E U).apply_symm_apply t)
    exact (Fintype.linearCombination_apply _ _ _).symm)
  exact ⟨hB.isColimit.coconePointUniqueUpToIso (colimit.isColimit _)⟩

-- A sheaf of modules with a frame around every point is a vector bundle.
private theorem isVectorBundle_of_isFrame {M : X.Modules} {n : ℕ}
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∃ e : Fin n → Γ(M, V), IsFrame M e) :
    IsVectorBundle M n := by
  intro x
  obtain ⟨V, hx, e, he⟩ := h x
  have hV (W : V.toScheme.Opens) : V.ι ''ᵁ W ≤ V := V.ι_image_le W
  let N : V.toScheme.Modules := M.restrict V.ι
  let e' : Fin n → Γ(N, ⊤) := fun i ↦ rs M (hV ⊤) (e i)
  have he' : IsFrame N e' := by
    intro W hW
    have h₁ : ⇑(comb N hW e') = comb M (hV W) e ∘ fun a i ↦ (V.ι.appIso W).inv (a i) := by
      funext a
      simp only [comb, Function.comp_apply, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (V.ι.appIso W).inv (a i) • rs M (V.ι.image_mono hW) (rs M (hV ⊤) (e i)) = _
      rw [rs_rs]
    rw [h₁]
    refine (he _ _).comp (Function.Bijective.piMap (f := fun _ ↦ (V.ι.appIso W).inv) fun _ ↦ ?_)
    exact ConcreteCategory.bijective_of_isIso _
  obtain ⟨φ⟩ := he'.nonempty_iso
  exact ⟨V, hx, ⟨((Scheme.Modules.restrictFunctorIsoPullback V.ι).app M).symm ≪≫ φ⟩⟩

/-! ### Frames in short exact sequences -/

-- The image of a combination of sections under a morphism.
private theorem app_comb {F G : X.Modules} (φ : F ⟶ G) {ι : Type*} [Fintype ι] {V W : X.Opens}
    (h : W ≤ V) (e : ι → Γ(F, V)) (a : ι → Γ(X, W)) :
    φ.app W (comb F h e a) = comb G h (fun i ↦ φ.app V (e i)) a := by
  simp only [comb, Fintype.linearCombination_apply]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Scheme.Modules.Hom.app_smul, app_rs]

-- A combination of two families of sections.
private theorem comb_elim (M : X.Modules) {ι κ : Type*} [Fintype ι] [Fintype κ] {V W : X.Opens}
    (h : W ≤ V) (u : ι → Γ(M, V)) (v : κ → Γ(M, V)) (a : ι → Γ(X, W)) (b : κ → Γ(X, W)) :
    comb M h (Sum.elim u v) (Sum.elim a b) = comb M h u a + comb M h v b := by
  simp only [comb, Fintype.linearCombination_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {V : X.Opens}

section ShortExact

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

include hS

-- An extension of a sheaf with a frame by a sheaf with a frame.
private theorem IsFrame.of_X₁_X₃ {e : ι → Γ(S.X₁, V)} (he : IsFrame S.X₁ e) {q : κ → Γ(S.X₂, V)}
    (hq : IsFrame S.X₃ fun j ↦ S.g.app V (q j)) :
    IsFrame S.X₂ (Sum.elim (fun i ↦ S.f.app V (e i)) q) := by
  intro W h
  have := hS.mono_f
  have hf := injective_app_of_mono S.f W
  have hsum (a : ι → Γ(X, W)) (b : κ → Γ(X, W)) :
      comb S.X₂ h (Sum.elim (fun i ↦ S.f.app V (e i)) q) (Sum.elim a b) =
        S.f.app W (comb S.X₁ h e a) + comb S.X₂ h q b := by rw [comb_elim, app_comb]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    obtain ⟨a, b, rfl⟩ : ∃ a₁ b₁, a = Sum.elim a₁ b₁ := ⟨_, _, (Sum.elim_comp_inl_inr a).symm⟩
    rw [hsum] at ha
    have h₁ : b = 0 := (hq W h).1 (by
      have h₂ := congrArg (S.g.app W) ha
      rw [map_add, app_comp_eq_zero, zero_add, app_comb, map_zero] at h₂
      rw [h₂, map_zero])
    subst h₁
    rw [map_zero, add_zero] at ha
    have h₂ : a = 0 := (he W h).1 (hf (by rw [ha, map_zero, map_zero]))
    subst h₂
    funext i
    rcases i with i | i <;> rfl
  · intro t
    obtain ⟨b, hb⟩ := (hq W h).2 (S.g.app W t)
    obtain ⟨y, hy⟩ := exists_app_eq_of_exact hS.exact W (t - comb S.X₂ h q b) (by
      rw [map_sub, app_comb, hb, sub_self])
    obtain ⟨a, rfl⟩ := (he W h).2 y
    exact ⟨Sum.elim a b, by rw [hsum, hy, sub_add_cancel]⟩

-- If part of a frame of the middle term maps to a frame of the third term, the first term has a
-- frame indexed by the other part.
private theorem IsFrame.exists_of_X₂_X₃ {u : ι → Γ(S.X₂, V)} {v : κ → Γ(S.X₂, V)}
    (h₂ : IsFrame S.X₂ (Sum.elim u v)) (h₃ : IsFrame S.X₃ fun j ↦ S.g.app V (v j)) :
    ∃ e : ι → Γ(S.X₁, V), IsFrame S.X₁ e := by
  have := hS.mono_f
  choose c hc using fun i ↦ (h₃ V le_rfl).2 (S.g.app V (u i))
  have hk (i : ι) : ∃ e : Γ(S.X₁, V), S.f.app V e = u i - comb S.X₂ le_rfl v (c i) :=
    exists_app_eq_of_exact hS.exact V _ (by rw [map_sub, app_comb, hc, sub_self])
  choose e he using hk
  refine ⟨e, fun W h ↦ ?_⟩
  have hf := injective_app_of_mono S.f W
  -- the image in the middle term
  let r (a : ι → Γ(X, W)) : κ → Γ(X, W) := fun j ↦ -∑ i, a i * ro h (c i j)
  have key (a : ι → Γ(X, W)) : S.f.app W (comb S.X₁ h e a) =
      comb S.X₂ h (Sum.elim u v) (Sum.elim a (r a)) := by
    rw [app_comb, comb_elim]
    simp only [comb, Fintype.linearCombination_apply, he, r, neg_smul, Finset.sum_smul,
      Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rs_sub, smul_sub, rs_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rs_smul, rs_rs, mul_smul]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    have h₁ := key a
    rw [ha, map_zero, ← map_zero (comb S.X₂ h (Sum.elim u v))] at h₁
    funext i
    exact (congrFun ((h₂ W h).1 h₁) (Sum.inl i)).symm
  · intro t
    obtain ⟨b, hb⟩ := (h₂ W h).2 (S.f.app W t)
    obtain ⟨a, b, rfl⟩ : ∃ a₁ b₁, b = Sum.elim a₁ b₁ := ⟨_, _, (Sum.elim_comp_inl_inr b).symm⟩
    refine ⟨a, hf ?_⟩
    have h₁ : r a = b := (h₃ W h).1 (by
      have h₄ := congrArg (S.g.app W) (key a)
      have h₅ := congrArg (S.g.app W) hb
      rw [app_comp_eq_zero, comb_elim, map_add, app_comb, app_comb] at h₄
      rw [app_comp_eq_zero, comb_elim, map_add, app_comb, app_comb] at h₅
      exact add_left_cancel (h₄.symm.trans h₅.symm))
    rw [key, h₁, hb]

end ShortExact

/-! ### Epimorphisms -/

-- Finitely many sections lift locally along an epimorphism.
private theorem exists_lift {F G : X.Modules} (φ : F ⟶ G) [Epi φ] {κ : Type*} [Finite κ]
    {V : X.Opens} (q : κ → Γ(G, V)) {x : X} (hx : x ∈ V) :
    ∃ (V' : X.Opens) (h : V' ≤ V), x ∈ V' ∧
      ∃ s : κ → Γ(F, V'), ∀ j, φ.app V' (s j) = rs G h (q j) := by
  have := Fintype.ofFinite κ
  choose U i hU t ht using fun j ↦
    (Scheme.Modules.Hom.epi_iff_locallySurjective φ).1 ‹_› V (q j) x hx
  have hle (j : κ) : V ⊓ Finset.univ.inf U ≤ U j :=
    inf_le_right.trans (Finset.inf_le (Finset.mem_univ j))
  refine ⟨V ⊓ Finset.univ.inf U, inf_le_left, ⟨hx, ?_⟩, fun j ↦ rs F (hle j) (t j), fun j ↦ ?_⟩
  · rw [Opens.coe_finset_inf]
    simpa using hU
  · rw [app_rs]
    exact (congrArg (rs G (hle j)) (ht j)).trans (rs_rs G _ _ _)

-- A matrix over a field with a right inverse has an invertible square submatrix.
private theorem exists_det_submatrix_ne_zero {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix κ ι K} {B : Matrix ι κ K} (h : A * B = 1) :
    ∃ σ : κ → ι, Function.Injective σ ∧ (A.submatrix id σ).det ≠ 0 := by
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have htop : Submodule.span K (Set.range A.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    intro y
    exact ⟨B.mulVec y, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]⟩
  let b : Module.Basis κ' K (κ → K) := .mk hli (by rw [hspan, htop])
  let τ : κ ≃ κ' := (Pi.basisFun K κ).indexEquiv b
  refine ⟨a ∘ τ, ha.comp τ.injective, ?_⟩
  have h₁ : LinearIndependent K (A.submatrix id (a ∘ τ)).col := hli.comp τ τ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_col_iff_isUnit.1 h₁)).ne_zero

-- A combination whose coefficients are combinations.
private theorem comb_sum_mul (M : X.Modules) {V W : X.Opens} (h : W ≤ V) (q : κ → Γ(M, V))
    (P : ι → κ → Γ(X, W)) (a : ι → Γ(X, W)) :
    comb M h q (fun m ↦ ∑ i, a i * P i m) = ∑ i, a i • comb M h q (P i) := by
  have h₁ : (fun m ↦ ∑ i, a i * P i m) = ∑ i, a i • P i := by
    ext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h₁, map_sum]
  simp only [map_smul]

-- Around every point, part of a frame of `E` maps to a frame of `Q` along an epimorphism.
private theorem IsFrame.exists_minor {E Q : X.Modules} (p : E ⟶ Q) [Epi p] {e : ι → Γ(E, V)}
    (he : IsFrame E e) {q : κ → Γ(Q, V)} (hq : IsFrame Q q) {x : X} (hx : x ∈ V) :
    ∃ (V' : X.Opens) (h : V' ≤ V) (σ : κ → ι), x ∈ V' ∧ Function.Injective σ ∧
      IsFrame Q fun j ↦ p.app V' (rs E h (e (σ j))) := by
  classical
  obtain ⟨V₁, h₁, hx₁, s, hs⟩ := exists_lift p q hx
  -- the matrix of `p`, and a right inverse
  choose P hP using fun i ↦ (hq V le_rfl).2 (p.app V (e i))
  choose T hT using fun l ↦ (he V₁ h₁).2 (s l)
  have hP' {W : X.Opens} (h : W ≤ V) (i : ι) :
      p.app W (rs E h (e i)) = comb Q h q fun m ↦ ro h (P i m) := by
    rw [app_rs, ← hP]
    simp only [comb, Fintype.linearCombination_apply]
    rw [rs_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [rs_smul, rs_rs]
  let A : Matrix κ ι Γ(X, V₁) := .of fun m i ↦ ro h₁ (P i m)
  let B : Matrix ι κ Γ(X, V₁) := .of fun i l ↦ T l i
  have hAB : A * B = 1 := by
    refine Matrix.ext_col fun l ↦ (hq V₁ h₁).1 ?_
    have h₂ : (A * B).col l = fun m ↦ ∑ i, T l i * ro h₁ (P i m) :=
      funext fun m ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h₃ : (1 : Matrix κ κ Γ(X, V₁)).col l = Pi.single l 1 :=
      funext fun m ↦ by rw [Matrix.col_apply, Matrix.one_apply, Pi.single_apply]
    rw [h₂, h₃, comb_sum_mul, comb, Fintype.linearCombination_apply_single, one_smul, ← hs, ← hT,
      app_comb, comb, Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← app_rs, hP']
  -- an invertible minor in the residue field at `x`
  let ev := (X.evaluation V₁ x hx₁).hom
  obtain ⟨σ, hσ, hdet⟩ := exists_det_submatrix_ne_zero (A := A.map ev) (B := B.map ev) (by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero ev) (map_one ev)])
  let d := (A.submatrix id σ).det
  have hd : X.evaluation V₁ x hx₁ d ≠ 0 := by
    have h₂ : ev d = ((A.map ev).submatrix id σ).det := RingHom.map_det ev _
    exact fun h₃ ↦ hdet (h₂.symm.trans h₃)
  refine ⟨X.basicOpen d, (X.basicOpen_le d).trans h₁, σ,
    (X.evaluation_ne_zero_iff_mem_basicOpen x hx₁ d).1 hd, hσ, fun W hW ↦ ?_⟩
  have hW₁ : W ≤ V₁ := hW.trans (X.basicOpen_le d)
  let C : Matrix κ κ Γ(X, W) := .of fun m j ↦ ro (hW₁.trans h₁) (P (σ j) m)
  have hC : IsUnit C := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h₂ : C.det = ro hW (ro (X.basicOpen_le d) d) := by
      rw [ro_ro]
      refine Eq.trans ?_ (RingHom.map_det (X.presheaf.map (homOfLE hW₁).op).hom _).symm
      congr 1
      ext m j
      exact (ro_ro h₁ hW₁ _).symm
    rw [h₂]
    exact (X.toRingedSpace.isUnit_res_basicOpen d).map (X.presheaf.map (homOfLE hW).op).hom
  have h₂ : ⇑(comb Q hW fun j ↦ p.app _ (rs E ((X.basicOpen_le d).trans h₁) (e (σ j)))) =
      comb Q (hW₁.trans h₁) q ∘ C.mulVec := by
    funext a
    have h₃ : C.mulVec a = fun m ↦ ∑ j, a j * ro (hW₁.trans h₁) (P (σ j) m) :=
      funext fun m ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [Function.comp_apply, h₃, comb_sum_mul, comb, Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hP', ← app_rs, rs_rs]
  rw [h₂]
  refine (hq W _).comp ⟨Matrix.mulVec_injective_of_isUnit hC, fun y ↦ ?_⟩
  exact Matrix.mulVec_surjective_iff_isUnit.2 hC y

/-! ### Extensions, kernels and ranks -/

/-- **An extension of vector bundles is a vector bundle.** Let `0 → E₁ → E₂ → E₃ → 0` be a short
exact sequence of sheaves of modules on a scheme, where `E₁` is a vector bundle of rank `a` and `E₃`
is a vector bundle of rank `b` (`IsVectorBundle`). Then `E₂` is a vector bundle of rank `a + b`. -/
theorem IsVectorBundle.of_X₁_X₃ {S : ShortComplex X.Modules} (hS : S.ShortExact) {a b : ℕ}
    (h₁ : IsVectorBundle S.X₁ a) (h₃ : IsVectorBundle S.X₃ b) : IsVectorBundle S.X₂ (a + b) := by
  refine isVectorBundle_of_isFrame fun x ↦ ?_
  have := hS.epi_g
  obtain ⟨V₁, hx₁, e, he⟩ := exists_isFrame h₁ x
  obtain ⟨V₃, hx₃, q, hq⟩ := exists_isFrame h₃ x
  obtain ⟨V, h, hx, s, hs⟩ := exists_lift S.g (fun j ↦ rs S.X₃ inf_le_right (q j))
    (show x ∈ V₁ ⊓ V₃ from ⟨hx₁, hx₃⟩)
  have hq' : IsFrame S.X₃ fun j ↦ S.g.app V (s j) := by
    simp only [hs, rs_rs]
    exact hq.mono (h.trans inf_le_right)
  exact ⟨V, hx, _, ((he.mono (h.trans inf_le_left)).of_X₁_X₃ hS hq').reindex finSumFinEquiv.symm⟩

/-- **The kernel of an epimorphism of vector bundles is a vector bundle.** Let
`0 → E₁ → E₂ → E₃ → 0` be a short exact sequence of sheaves of modules on a scheme, where `E₂` is a
vector bundle of rank `a` and `E₃` is a vector bundle of rank `b` (`IsVectorBundle`). Then `E₁` is a
vector bundle of rank `a - b`. This is a difference of natural numbers; if the scheme is not empty,
then `b ≤ a` (`IsVectorBundle.rank_le_of_epi`). -/
theorem IsVectorBundle.of_X₂_X₃ {S : ShortComplex X.Modules} (hS : S.ShortExact) {a b : ℕ}
    (h₂ : IsVectorBundle S.X₂ a) (h₃ : IsVectorBundle S.X₃ b) : IsVectorBundle S.X₁ (a - b) := by
  classical
  refine isVectorBundle_of_isFrame fun x ↦ ?_
  have := hS.epi_g
  obtain ⟨V₂, hx₂, e, he⟩ := exists_isFrame h₂ x
  obtain ⟨V₃, hx₃, q, hq⟩ := exists_isFrame h₃ x
  obtain ⟨V, h, σ, hx, hσ, hF⟩ := (he.mono (inf_le_left : V₂ ⊓ V₃ ≤ V₂)).exists_minor S.g
    (hq.mono inf_le_right) (show x ∈ V₂ ⊓ V₃ from ⟨hx₂, hx₃⟩)
  let τ : ((Set.range σ)ᶜ : Set (Fin a)) ⊕ Fin b ≃ Fin a :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective σ hσ)).trans
      ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range σ)))
  have h₄ := ((he.mono (inf_le_left : V₂ ⊓ V₃ ≤ V₂)).mono h).reindex τ
  rw [← Sum.elim_comp_inl_inr fun i ↦ rs S.X₂ h (rs S.X₂ inf_le_left (e (τ i)))] at h₄
  obtain ⟨e₁, he₁⟩ := h₄.exists_of_X₂_X₃ hS hF
  have hcard : Fintype.card ((Set.range σ)ᶜ : Set (Fin a)) = a - b := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective hσ, Fintype.card_fin, Fintype.card_fin]
  exact ⟨V, hx, _, he₁.reindex (Fintype.equivFinOfCardEq hcard).symm⟩

/-- **The rank of a quotient bundle.** Let `E` and `Q` be vector bundles of ranks `a` and `b` on a
nonempty scheme (`IsVectorBundle`). If there is an epimorphism from `E` to `Q`, then `b ≤ a`. -/
theorem IsVectorBundle.rank_le_of_epi [Nonempty X] {E Q : X.Modules} (p : E ⟶ Q) [Epi p] {a b : ℕ}
    (hE : IsVectorBundle E a) (hQ : IsVectorBundle Q b) : b ≤ a := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V₂, hx₂, e, he⟩ := exists_isFrame hE x
  obtain ⟨V₃, hx₃, q, hq⟩ := exists_isFrame hQ x
  obtain ⟨V, h, σ, -, hσ, -⟩ := (he.mono (inf_le_left : V₂ ⊓ V₃ ≤ V₂)).exists_minor p
    (hq.mono inf_le_right) (show x ∈ V₂ ⊓ V₃ from ⟨hx₂, hx₃⟩)
  simpa using Fintype.card_le_of_injective σ hσ

end MathlibExt.AlgebraicGeometry.CurveVectorBundles
