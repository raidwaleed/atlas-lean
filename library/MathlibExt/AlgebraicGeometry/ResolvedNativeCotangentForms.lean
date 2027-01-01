/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
import MathlibExt.AlgebraicTopology.QuasicategoricalHomotopyLimit
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The normalized cotangent module of a cofibrant replacement

Let `B = Q(A)` be a cofibrant replacement, `N(B)` its shuffle algebra and `N(Ω_B)` the Moore
complex of its simplicial Kähler one-forms. This file makes `N(Ω_B)` a DG module over `N(B)` by
the shuffle formula, and proves that this module is cofibrant.

* **Action.** `B ⊕ Ω_B` is a square-zero extension of simplicial algebras, and `N(Ω_B)` is a
  retract of the complex `N(B ⊕ Ω_B)`. The product of `N(B ⊕ Ω_B)` restricts to the action, so the
  unit, associativity and Leibniz rules need no computation with shuffles.
* **Cofibrancy.** A DG module over a nonpositive DG algebra is cofibrant as soon as it has a
  homogeneous dual basis in nonpositive degrees over the underlying graded algebra: a lift along a
  trivial fibration is built one degree at a time.
* **Dual basis.** The shuffle product of normalized classes only uses degeneracies. Let `P` be the
  simplicial algebra which in degree `n` is polynomial on the pairs of a surjection `[n] ⟶ [p]` and
  an element of `B_p`; an operator sends a pair to zero when the composite is no longer surjective.
  The canonical maps `P_n ⟶ B_n` are surjective and commute with degeneracies. They have sections
  which commute with degeneracies, since `B` is cofibrant and the right adjoint of the restriction
  to degeneracies sends degreewise surjections to trivial fibrations. So a dual basis of `N(Ω_B)`
  over `N(B)` comes from a basis of `N(Ω_P)` over `N(P)`.
* **Basis.** The basis of `N(Ω_P)` consists of the nondegenerate monomial forms `x_1 ⋯ x_r dx_0`
  which are not the concatenation of a monomial other than `1` and a form. The shuffle of a monomial
  and such a form is their concatenation plus signed terms whose last cut comes earlier.

The construction and its proof are derived here. The hypothesis `[Algebra ℚ k]` belongs to the
statement; the construction does not use it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.Algebra.Homology
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.DerivedCotangentModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open CochainComplex.HomComplex
open scoped Simplicial KaehlerDifferential

namespace WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

universe u

variable {k : Type u} [CommRing k]

/-! ### Homogeneous actions and DG modules -/

section Actions

variable (A : DGAlgebra k) (K : Cochains k)

-- The unit of a DG algebra.
private def algOne : A.X.X 0 := dgId k (C := algebraCategory A) PUnit.unit

-- The product of homogeneous elements, as composition in the one-object DG category.
private def algMul {p q r : ℤ} (h : p + q = r) : A.X.X p →ₗ[k] A.X.X q →ₗ[k] A.X.X r :=
  LinearMap.mk₂ k (fun a b => dgComp k (C := algebraCategory A) (X := PUnit.unit)
      (Y := PUnit.unit) (Z := PUnit.unit) a b h)
    (fun _ _ _ => add_dgComp k _ _ _ _) (fun _ _ _ => smul_dgComp k _ _ _ _)
    (fun _ _ _ => dgComp_add k _ _ _ _) (fun _ _ _ => dgComp_smul k _ _ _ _)

private theorem multiplyHomogeneous_eq {p q r : ℤ} (h : p + q = r) (a : A.X.X p)
    (b : A.X.X q) : multiplyHomogeneous A a b h = algMul A h a b := by
  refine Eq.trans ?_ (dgCompMap_tmul k h (C := algebraCategory A) (X := PUnit.unit)
    (Y := PUnit.unit) (Z := PUnit.unit) a b)
  rw [dgCompMap_def]
  rfl

private theorem algOne_mul {q : ℤ} (b : A.X.X q) : algMul A (zero_add q) (algOne A) b = b :=
  dgId_dgComp k (C := algebraCategory A) (X := PUnit.unit) (Y := PUnit.unit) b

private theorem algMul_assoc {p q r pq qr n : ℤ} (hpq : p + q = pq) (hqr : q + r = qr)
    (h : pq + r = n) (a : A.X.X p) (b : A.X.X q) (c : A.X.X r) :
    algMul A h (algMul A hpq a b) c = algMul A (by omega : p + qr = n) a (algMul A hqr b c) :=
  dgComp_assoc k (C := algebraCategory A) (W := PUnit.unit) (X := PUnit.unit)
    (Y := PUnit.unit) (Z := PUnit.unit) a b c hpq hqr (by omega : p + q + r = n)

private theorem d_algMul {p q n : ℤ} (h : p + q = n) (a : A.X.X p) (b : A.X.X q) :
    A.X.d n (n + 1) (algMul A h a b) =
      algMul A (by omega) (A.X.d p (p + 1) a) b +
        p.negOnePow • algMul A (by omega) a (A.X.d q (q + 1) b) :=
  dgDifferential_dgComp k (C := algebraCategory A) (X := PUnit.unit) (Y := PUnit.unit)
    (Z := PUnit.unit) a b h

-- A left action of a DG algebra on a complex, given on homogeneous elements.
private structure DGAction where
  act : ∀ {p q n : ℤ}, p + q = n → (A.X.X p →ₗ[k] K.X q →ₗ[k] K.X n)
  d_act : ∀ {p q n : ℤ} (h : p + q = n) (a : A.X.X p) (v : K.X q),
    K.d n (n + 1) (act h a v) =
      act (by omega) (A.X.d p (p + 1) a) v + p.negOnePow • act (by omega) a (K.d q (q + 1) v)
  one_act : ∀ {q : ℤ} (v : K.X q), act (zero_add q) (algOne A) v = v
  mul_act : ∀ {p q r pq qr n : ℤ} (hpq : p + q = pq) (hqr : q + r = qr) (h : pq + r = n)
    (a : A.X.X p) (b : A.X.X q) (v : K.X r),
    act h (algMul A hpq a b) v = act (by omega : p + qr = n) a (act hqr b v)

variable {A K}

private def DGAction.toCochain (L : DGAction A K) (p : ℤ) : A.X.X p →ₗ[k] DGHom k p K K where
  toFun a := Cochain.mk fun _ _ h => ModuleCat.ofHom (L.act (by omega) a)
  map_add' a b := by
    refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change L.act _ (a + b) t = L.act _ a t + L.act _ b t
    rw [map_add]
    rfl
  map_smul' c a := by
    refine Cochain.ext _ _ fun i j h => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    change L.act _ (c • a) t = c • L.act _ a t
    rw [map_smul]
    rfl

-- The DG module of an action.
private def DGAction.toModule (L : DGAction A K) : RightModule k (algebraCategory A) := by
  refine ⟨EnrichedFunctor.ofDGMap (fun _ => K) (fun {_ _} p => L.toCochain p) ?_ ?_ ?_⟩
  · intro x y p a
    change A.X.X p at a
    rw [dgDifferential_linearHomComplex]
    refine Cochain.ext _ _ fun i j h => ?_
    rw [δ_v _ _ rfl _ i j h (i + p) (i + 1) (by omega) rfl]
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    have key := L.d_act (show p + i = i + p by omega) a t
    obtain rfl : j = i + p + 1 := by omega
    change L.act _ (A.X.d p (p + 1) a) t =
      K.d (i + p) (i + p + 1) (L.act _ a t) + (p + 1).negOnePow • L.act _ a (K.d i (i + 1) t)
    rw [key, Int.negOnePow_succ, Units.neg_smul]
    exact (add_neg_cancel_right _ _).symm
  · intro x
    rw [dgId_linearHomComplex]
    refine Cochain.ext₀ _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    have h : dgId k (C := (algebraCategory A)ᵒᵖ) x = algOne A :=
      dgId_op k (C := algebraCategory A) x.unop
    exact (congrArg (fun a => L.act _ a t) h).trans (L.one_act t)
  · intro x y z p q n a b e
    change A.X.X p at a
    change A.X.X q at b
    refine Cochain.ext _ _ fun i j h => ?_
    rw [dgComp_v k _ _ e i (i + p) j rfl (by omega)]
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    have h₁ : dgComp k (C := (algebraCategory A)ᵒᵖ) (X := x) (Y := y) (Z := z) a b e =
        (p * q).negOnePow • algMul A (by omega : q + p = n) b a :=
      dgComp_op k (C := algebraCategory A) (X := x.unop) (Y := y.unop) (Z := z.unop) a b e
    change L.act _ (dgComp k (C := (algebraCategory A)ᵒᵖ) (X := x) (Y := y) (Z := z) a b e) t =
      (p * q).negOnePow • L.act _ b (L.act _ a t)
    rw [h₁, ← L.mul_act (by omega : q + p = n) (by omega : p + i = i + p) (by omega) b a t,
      Units.smul_def, Units.smul_def, map_zsmul]
    rfl

private abbrev basePt (A : DGAlgebra k) : (algebraCategory A)ᵒᵖ := op (PUnit.unit : PUnit.{u + 1})

-- The underlying complex of a DG module.
private abbrev cpx (M : RightModule k (algebraCategory A)) : Cochains k :=
  M.toEnrichedFunctor.obj (basePt A)

private abbrev actCochain (M : RightModule k (algebraCategory A)) {p : ℤ} (a : A.X.X p) :
    Cochain (cpx M) (cpx M) p := M.toEnrichedFunctor.dgMap p (X := basePt A) (Y := basePt A) a

-- The action on the underlying complex of a DG module.
private def actOf (M : RightModule k (algebraCategory A)) : DGAction A (cpx M) where
  act {p q n} h := LinearMap.mk₂ k (fun a v => ((actCochain M a).v q n (by omega)).hom v)
    (fun a b v => by unfold actCochain; rw [map_add]; rfl)
    (fun c a v => by unfold actCochain; rw [map_smul]; rfl)
    (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
  d_act {p q n} h a v := by
    have e : actCochain M (A.X.d p (p + 1) a) = δ p (p + 1) (actCochain M a) :=
      (M.toEnrichedFunctor.dgMap_dgDifferential (X := basePt A) (Y := basePt A) a).trans
        (dgDifferential_linearHomComplex k p _)
    have key : ((actCochain M (A.X.d p (p + 1) a)).v q (n + 1) (by omega)).hom v =
        (cpx M).d n (n + 1) (((actCochain M a).v q n (by omega)).hom v) + (p + 1).negOnePow •
          ((actCochain M a).v (q + 1) (n + 1) (by omega)).hom ((cpx M).d q (q + 1) v) := by
      rw [e, δ_v _ _ rfl _ q (n + 1) _ n (q + 1) (by omega) rfl]
      rfl
    change (cpx M).d n (n + 1) (((actCochain M a).v q n (by omega)).hom v) =
      ((actCochain M (A.X.d p (p + 1) a)).v q (n + 1) (by omega)).hom v +
        p.negOnePow • ((actCochain M a).v (q + 1) (n + 1) (by omega)).hom ((cpx M).d q (q + 1) v)
    rw [key, Int.negOnePow_succ, Units.neg_smul]
    exact (neg_add_cancel_right _ _).symm
  one_act {q} v := by
    have h : dgId k (C := (algebraCategory A)ᵒᵖ) (basePt A) = algOne A :=
      dgId_op k (C := algebraCategory A) PUnit.unit
    have h' : actCochain M (algOne A) = Cochain.ofHom (𝟙 (cpx M)) :=
      ((congrArg (M.toEnrichedFunctor.dgMap 0 (X := basePt A) (Y := basePt A)) h).symm.trans
        (M.toEnrichedFunctor.dgMap_dgId (basePt A))).trans (dgId_linearHomComplex k _)
    change ((actCochain M (algOne A)).v q q (by omega)).hom v = v
    rw [h', Cochain.ofHom_v]
    rfl
  mul_act {p q r pq qr n} hpq hqr h a b v := by
    have h₁ : dgComp k (C := (algebraCategory A)ᵒᵖ) (X := basePt A) (Y := basePt A)
        (Z := basePt A) b a (by omega : q + p = pq) = (q * p).negOnePow • algMul A hpq a b :=
      dgComp_op k (C := algebraCategory A) (X := PUnit.unit) (Y := PUnit.unit)
        (Z := PUnit.unit) b a _
    have h₂ : actCochain M ((q * p).negOnePow • algMul A hpq a b) =
        dgComp (C := Cochains k) k (actCochain M b) (actCochain M a) (by omega : q + p = pq) :=
      (congrArg (M.toEnrichedFunctor.dgMap pq (X := basePt A) (Y := basePt A)) h₁).symm.trans
        (M.toEnrichedFunctor.dgMap_dgComp (X := basePt A) (Y := basePt A) (Z := basePt A) b a _)
    have h₃ : ((actCochain M ((q * p).negOnePow • algMul A hpq a b)).v r n (by omega)).hom v =
        (q * p).negOnePow • ((actCochain M a).v qr n (by omega)).hom
          (((actCochain M b).v r qr (by omega)).hom v) := by
      rw [h₂, dgComp_v k _ _ _ r qr n (by omega) (by omega)]
      rfl
    have h₄ : actCochain M ((q * p).negOnePow • algMul A hpq a b) =
        (q * p).negOnePow • actCochain M (algMul A hpq a b) := by
      unfold actCochain
      rw [Units.smul_def, map_zsmul]
      rfl
    rw [h₄] at h₃
    exact smul_left_cancel (q * p).negOnePow (show _ = (q * p).negOnePow •
      ((actCochain M a).v qr n (by omega)).hom (((actCochain M b).v r qr (by omega)).hom v)
      from h₃)

private theorem actOf_toModule (L : DGAction A K) {p q n : ℤ} (h : p + q = n) (a : A.X.X p)
    (v : K.X q) : (actOf L.toModule).act h a v = L.act h a v := by
  have e : actCochain L.toModule a = L.toCochain p a := by
    unfold actCochain DGAction.toModule
    generalize_proofs
    rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl
  change ((actCochain L.toModule a).v q n (by omega)).hom v = _
  rw [e]
  rfl

variable {M N : RightModule k (algebraCategory A)}

-- The module map given by an equivariant chain map.
private def homOfAct (φ : cpx M ⟶ cpx N)
    (hφ : ∀ {p q n : ℤ} (h : p + q = n) (a : A.X.X p) (v : (cpx M).X q),
      φ.f n ((actOf M).act h a v) = (actOf N).act h a (φ.f q v)) : M ⟶ N := by
  refine DGNatTrans.ofDGApp (fun x => Cochain.ofHom φ) ?_ ?_
  · intro x
    exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro x y p a
    refine Cochain.ext _ _ fun i j h => ?_
    erw [dgComp_v k _ _ _ i j j h (add_zero j), dgComp_v k _ _ _ i i j (add_zero i) h]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
    refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
    erw [Cochain.ofHom_v, Cochain.ofHom_v]
    exact hφ (by omega) a t

private theorem moduleComponent_homOfAct (φ : cpx M ⟶ cpx N) (hφ) :
    moduleComponent (homOfAct φ hφ) (basePt A) = φ := by
  ext1 i
  change ((homOfAct φ hφ).dgApp (basePt A) : Cochain (cpx M) (cpx N) 0).v i i _ = _
  unfold homOfAct
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp]
  · exact Cochain.ofHom_v _ _
  · assumption

private theorem moduleComponent_act (f : M ⟶ N) {p q n : ℤ} (h : p + q = n) (a : A.X.X p)
    (v : (cpx M).X q) : (moduleComponent f (basePt A)).f n ((actOf M).act h a v) =
      (actOf N).act h a ((moduleComponent f (basePt A)).f q v) := by
  let F : Cochain (cpx M) (cpx N) 0 := f.dgApp (basePt A)
  have key : dgComp (C := Cochains k) k (actCochain M a) F (add_zero p) =
      dgComp (C := Cochains k) k F (actCochain N a) (zero_add p) :=
    f.dgComp_dgMap_dgApp (X := basePt A) (Y := basePt A) a
  have key' := congrArg (fun z : Cochain (cpx M) (cpx N) p => (z.v q n (by omega)).hom v) key
  have e₁ := dgComp_v k (actCochain M a) F (add_zero p) q n n (by omega) (add_zero n)
  have e₂ := dgComp_v k F (actCochain N a) (zero_add p) q q n (add_zero q) (by omega)
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul] at e₁ e₂
  change ((actCochain M a).v q n _ ≫ F.v n n _).hom v =
    (F.v q q _ ≫ (actCochain N a).v q n _).hom v
  rw [← e₁, ← e₂]
  exact key'

private theorem moduleHom_ext {f g : M ⟶ N}
    (h : moduleComponent f (basePt A) = moduleComponent g (basePt A)) : f = g := by
  refine DGNatTrans.ext_dgApp fun x => Cochain.ext _ _ fun i j e => ?_
  obtain rfl : j = i := by omega
  exact congrArg (fun φ => HomologicalComplex.Hom.f φ j) h

end Actions

/-! ### Dual bases and cofibrancy -/

section Cofibrant

private theorem hom_d {K L : Cochains k} (φ : K ⟶ L) (a b : ℤ) (v : K.X a) :
    φ.f b (K.d a b v) = L.d a b (φ.f a v) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, φ.comm]

private theorem d_d {K : Cochains k} (a b c : ℤ) (v : K.X a) : K.d b c (K.d a b v) = 0 := by
  rw [← ConcreteCategory.comp_apply, K.d_comp_d]
  rfl

-- A surjective quasi-isomorphism lifts a relative boundary, because its kernel is acyclic.
private theorem exists_relative_lift {N P : Cochains k} (φ : N ⟶ P) (hq : QuasiIso φ)
    (hs : ∀ n, Function.Surjective (φ.f n)) (n : ℤ) (z : N.X (n + 1))
    (hz : N.d (n + 1) (n + 1 + 1) z = 0) (y : P.X n) (hy : P.d n (n + 1) y = φ.f (n + 1) z) :
    ∃ x : N.X n, N.d n (n + 1) x = z ∧ φ.f n x = y := by
  have (i : ℤ) : Epi (φ.f i) := (ModuleCat.epi_iff_surjective _).mpr (hs i)
  have : Epi φ := HomologicalComplex.epi_of_epi_f φ inferInstance
  let S := ShortComplex.mk (Limits.kernel.ι φ) φ (Limits.kernel.condition φ)
  have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (Limits.kernelIsKernel φ) }
  have hS' (i : ℤ) := hS.map_of_exact (HomologicalComplex.eval (ModuleCat.{u} k) _ i)
  have inj (i : ℤ) : Function.Injective (S.f.f i) :=
    (ModuleCat.mono_iff_injective _).mp (hS' i).mono_f
  obtain ⟨x, rfl⟩ := hs n y
  obtain ⟨v, hv⟩ : ∃ v, S.f.f (n + 1) v = z - N.d n (n + 1) x :=
    (ShortComplex.moduleCat_exact_iff _).mp (hS' (n + 1)).exact _
      (by change φ.f (n + 1) _ = 0; rw [map_sub, hom_d, hy, sub_self])
  have hv' : S.X₁.d (n + 1) (n + 1 + 1) v = 0 := inj _ (by
    rw [hom_d, hv, map_sub, map_zero]
    exact (congrArg₂ (· - ·) hz (d_d _ _ _ x)).trans (sub_zero 0))
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    ((HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)).mp
      (hS.acyclic_X₁ hq (n + 1))) v hv'
  refine ⟨x + S.f.f n w, ?_, ?_⟩
  · refine (map_add _ _ _).trans ?_
    rw [← add_sub_cancel (N.d n (n + 1) x) z, ← hv, ← hw]
    exact congrArg _ (hom_d S.f _ _ w).symm
  · refine (map_add _ _ _).trans (add_eq_left.mpr ?_)
    exact congrArg (fun φ => (φ.f n).hom w) S.zero

section Combination

variable {A : DGAlgebra k} {K : Cochains k} (L : DGAction A K) {W : Type u} [DecidableEq W]
  (deg : W → ℤ) (z : ∀ w, K.X (deg w))

-- Linear combinations of a homogeneous family with coefficients in the algebra.
private def comb (n : ℤ) : DirectSum W (fun w => A.X.X (n - deg w)) →ₗ[k] K.X n :=
  DirectSum.toModule k W (K.X n) fun w => (L.act (by omega : n - deg w + deg w = n)).flip (z w)

private theorem comb_lof (n : ℤ) (w : W) (a : A.X.X (n - deg w)) :
    comb L deg z n (DirectSum.lof k W _ w a) = L.act (by omega) a (z w) := by
  unfold comb
  rw [DirectSum.toModule_lof]
  rfl

private theorem directSum_induction {deg : W → ℤ} {n : ℤ}
    {motive : DirectSum W (fun w => A.X.X (n - deg w)) → Prop} (zero : motive 0)
    (lof : ∀ w a, motive (DirectSum.lof k W _ w a))
    (add : ∀ f g, motive f → motive g → motive (f + g)) (f) : motive f :=
  DirectSum.induction_on f zero lof add

private theorem comb_act {p q n : ℤ} (h : p + q = n) (a : A.X.X p)
    (f : DirectSum W (fun w => A.X.X (q - deg w))) (f' : DirectSum W (fun w => A.X.X (n - deg w)))
    (hf : ∀ w, f' w = algMul A (by omega) a (f w)) :
    comb L deg z n f' = L.act h a (comb L deg z q f) := by
  let F : ∀ w, A.X.X (q - deg w) →ₗ[k] A.X.X (n - deg w) := fun w => algMul A (by omega) a
  obtain rfl : f' = DirectSum.lmap F f :=
    DFinsupp.ext fun w => (hf w).trans (DirectSum.lmap_apply F f w).symm
  clear hf
  induction f using directSum_induction with
  | zero => simp only [map_zero]
  | lof w b =>
    rw [DirectSum.lmap_lof, comb_lof, comb_lof]
    exact L.mul_act (by omega) (by omega) (by omega) a b (z w)
  | add f g hf hg => simp only [map_add, hf, hg]

end Combination

-- A homogeneous dual basis of a DG module, over the underlying graded algebra: the elements `x w`
-- and the coordinates `c`.
private structure DualBasis (A : DGAlgebra k) (M : RightModule k (algebraCategory A)) where
  W : Type u
  [dec : DecidableEq W]
  deg : W → ℤ
  deg_nonpos : ∀ w, deg w ≤ 0
  x : ∀ w, (cpx M).X (deg w)
  c : ∀ n : ℤ, (cpx M).X n →ₗ[k] DirectSum W (fun w => A.X.X (n - deg w))
  c_act : ∀ {p q n : ℤ} (h : p + q = n) (a : A.X.X p) (v : (cpx M).X q) (w : W),
    c n ((actOf M).act h a v) w = algMul A (by omega) a (c q v w)
  sum : ∀ (n : ℤ) (v : (cpx M).X n), comb (actOf M) deg x n (c n v) = v

attribute [instance] DualBasis.dec

namespace DualBasis

variable {A : DGAlgebra k} {M N P : RightModule k (algebraCategory A)} (D : DualBasis A M)

private abbrev combOf (z : ∀ w, (cpx N).X (D.deg w)) (n : ℤ) :
    DirectSum D.W (fun w => A.X.X (n - D.deg w)) →ₗ[k] (cpx N).X n :=
  comb (actOf N) D.deg z n

-- The graded linear map sending `x w` to `z w`, up to the projection onto `M`.
private def lin (z : ∀ w, (cpx N).X (D.deg w)) (n : ℤ) : (cpx M).X n →ₗ[k] (cpx N).X n :=
  D.combOf z n ∘ₗ D.c n

private theorem lin_apply (z : ∀ w, (cpx N).X (D.deg w)) (n : ℤ) (v : (cpx M).X n) :
    D.lin z n v = D.combOf z n (D.c n v) := rfl

private theorem lin_act (z : ∀ w, (cpx N).X (D.deg w)) {p q n : ℤ} (h : p + q = n) (a : A.X.X p)
    (v : (cpx M).X q) : D.lin z n ((actOf M).act h a v) = (actOf N).act h a (D.lin z q v) :=
  comb_act _ _ z h a _ _ (D.c_act h a v)

private theorem component_combOf (g : N ⟶ P) (z : ∀ w, (cpx N).X (D.deg w)) (n : ℤ)
    (f : DirectSum D.W (fun w => A.X.X (n - D.deg w))) :
    (moduleComponent g (basePt A)).f n (D.combOf z n f) =
      D.combOf (fun w => (moduleComponent g (basePt A)).f _ (z w)) n f := by
  induction f using directSum_induction with
  | zero => simp only [map_zero]
  | lof w b => rw [comb_lof, comb_lof, moduleComponent_act]
  | add f g hf hg => simp only [map_add, hf, hg]

private theorem lin_combOf (z : ∀ w, (cpx N).X (D.deg w)) (y : ∀ w, (cpx M).X (D.deg w)) (n : ℤ)
    (f : DirectSum D.W (fun w => A.X.X (n - D.deg w))) :
    D.lin z n (D.combOf y n f) = D.combOf (fun w => D.lin z _ (y w)) n f := by
  induction f using directSum_induction with
  | zero => simp only [map_zero]
  | lof w b => rw [comb_lof, comb_lof, lin_act]
  | add f g hf hg => simp only [map_add, hf, hg]

variable (hA : ∀ p : ℤ, 0 < p → ∀ a : A.X.X p, a = 0)
include hA

private theorem combOf_congr {z z' : ∀ w, (cpx N).X (D.deg w)} (n : ℤ)
    (h : ∀ w, n ≤ D.deg w → z w = z' w) (f) : D.combOf z n f = D.combOf z' n f := by
  induction f using directSum_induction with
  | zero => simp only [map_zero]
  | lof w b =>
    rw [comb_lof, comb_lof]
    by_cases hw : n ≤ D.deg w
    · rw [h w hw]
    · rw [hA _ (by omega) b, map_zero]
      rfl
  | add f g hf hg => simp only [map_add, hf, hg]

private theorem lin_congr {z z' : ∀ w, (cpx N).X (D.deg w)} (n : ℤ)
    (h : ∀ w, n ≤ D.deg w → z w = z' w) (v) : D.lin z n v = D.lin z' n v :=
  D.combOf_congr hA n h _

private theorem component_lin (p : N ⟶ P) (f : M ⟶ P) (z : ∀ w, (cpx N).X (D.deg w)) (n : ℤ)
    (h : ∀ w, n ≤ D.deg w → (moduleComponent p (basePt A)).f _ (z w) =
      (moduleComponent f (basePt A)).f _ (D.x w)) (v : (cpx M).X n) :
    (moduleComponent p (basePt A)).f n (D.lin z n v) = (moduleComponent f (basePt A)).f n v := by
  rw [lin_apply, component_combOf, D.combOf_congr hA n h, ← component_combOf]
  exact congrArg _ (D.sum n v)

private theorem d_lin (z : ∀ w, (cpx N).X (D.deg w)) (n : ℤ)
    (h₁ : ∀ w, n ≤ D.deg w → (cpx N).d _ (D.deg w + 1) (z w) =
      D.lin z (D.deg w + 1) ((cpx M).d _ _ (D.x w)))
    (h₂ : ∀ w, n + 1 ≤ D.deg w → z w = D.lin z _ (D.x w)) (v : (cpx M).X n) :
    (cpx N).d n (n + 1) (D.lin z n v) = D.lin z (n + 1) ((cpx M).d n (n + 1) v) := by
  have key (f) : (cpx N).d n (n + 1) (D.combOf z n f) =
      D.lin z (n + 1) ((cpx M).d n (n + 1) (D.combOf D.x n f)) := by
    induction f using directSum_induction with
    | zero => simp only [map_zero]
    | lof w b =>
      rw [comb_lof, comb_lof]
      by_cases hw : n ≤ D.deg w
      · rw [(actOf N).d_act, (actOf M).d_act, h₁ w hw, map_add, lin_act]
        congr 1
        · by_cases hw' : n + 1 ≤ D.deg w
          · rw [← h₂ w hw']
          · rw [hA _ (by omega) (A.X.d _ _ b), map_zero]
            rfl
        · rw [Units.smul_def, Units.smul_def, map_zsmul, lin_act]
      · rw [hA _ (by omega) b, map_zero]
        simp only [LinearMap.zero_apply, map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
  rw [lin_apply, key]
  exact congrArg _ (congrArg _ (D.sum n v))

-- The images of the basis elements of degree above `-n` form a partial lift of `f` along `p`.
private def IsLift (p : N ⟶ P) (f : M ⟶ P) (n : ℕ) (z : ∀ w, (cpx N).X (D.deg w)) : Prop :=
  ∀ w, -(n : ℤ) < D.deg w →
    (moduleComponent p (basePt A)).f _ (z w) = (moduleComponent f (basePt A)).f _ (D.x w) ∧
    z w = D.lin z _ (D.x w) ∧
    (cpx N).d _ (D.deg w + 1) (z w) = D.lin z (D.deg w + 1) ((cpx M).d _ _ (D.x w))

-- A partial lift extends to one more degree.
private theorem exists_isLift_succ (p : N ⟶ P) (hp : IsModuleTrivialFibration p) (f : M ⟶ P)
    (n : ℕ) (z : ∀ w, (cpx N).X (D.deg w)) (hz : D.IsLift p f n z) :
    ∃ z', D.IsLift p f (n + 1) z' ∧ ∀ w, -(n : ℤ) < D.deg w → z' w = z w := by
  classical
  obtain ⟨hq, hs⟩ := hp (basePt A)
  have ex (w : D.W) (hw : D.deg w = -(n : ℤ)) : ∃ y : (cpx N).X (D.deg w),
      (cpx N).d _ (D.deg w + 1) y = D.lin z (D.deg w + 1) ((cpx M).d _ _ (D.x w)) ∧
        (moduleComponent p (basePt A)).f _ y = (moduleComponent f (basePt A)).f _ (D.x w) := by
    refine exists_relative_lift (moduleComponent p (basePt A)) hq hs (D.deg w) _ ?_ _ ?_
    · rw [D.d_lin hA z _ (fun w' hw' => (hz w' (by omega)).2.2)
        (fun w' hw' => (hz w' (by omega)).2.1), d_d, map_zero]
    · rw [D.component_lin hA p f z _ (fun w' hw' => (hz w' (by omega)).1), hom_d]
  choose y hy using ex
  let z₁ : ∀ w, (cpx N).X (D.deg w) := fun w => if hw : D.deg w = -(n : ℤ) then y w hw else z w
  have eq₁ (w) (hw : D.deg w = -(n : ℤ)) : z₁ w = y w hw := dite_eq_left hw
  have ne₁ (w) (hw : D.deg w ≠ -(n : ℤ)) : z₁ w = z w := dite_eq_right hw
  have lin₁ (i : ℤ) (hi : -(n : ℤ) < i) (v : (cpx M).X i) : D.lin z₁ i v = D.lin z i v :=
    D.lin_congr hA i (fun w hw => ne₁ w (by omega)) v
  have p₁ (w) (hw : -(n : ℤ) ≤ D.deg w) : (moduleComponent p (basePt A)).f _ (z₁ w) =
      (moduleComponent f (basePt A)).f _ (D.x w) := by
    by_cases h : D.deg w = -(n : ℤ)
    · rw [eq₁ w h]
      exact (hy w h).2
    · rw [ne₁ w h]
      exact (hz w (by omega)).1
  have d₁ (w) (hw : -(n : ℤ) ≤ D.deg w) : (cpx N).d _ (D.deg w + 1) (z₁ w) =
      D.lin z₁ (D.deg w + 1) ((cpx M).d _ _ (D.x w)) := by
    rw [lin₁ _ (by omega)]
    by_cases h : D.deg w = -(n : ℤ)
    · rw [eq₁ w h]
      exact (hy w h).1
    · rw [ne₁ w h]
      exact (hz w (by omega)).2.2
  have s₁ (w) (hw : -(n : ℤ) < D.deg w) : z₁ w = D.lin z₁ _ (D.x w) := by
    rw [lin₁ _ hw, ne₁ w (by omega)]
    exact (hz w hw).2.1
  -- Project the family back to `M`, so that it is the image of the basis.
  have lin₂ (i : ℤ) (v : (cpx M).X i) :
      D.lin (fun w => D.lin z₁ _ (D.x w)) i v = D.lin z₁ i v := by
    conv_rhs => rw [← D.sum i v, lin_combOf]
    rfl
  refine ⟨fun w => D.lin z₁ _ (D.x w), fun w hw => ⟨?_, ?_, ?_⟩, fun w hw => ?_⟩
  · exact D.component_lin hA p f z₁ _ (fun w' hw' => p₁ w' (by push_cast at hw; omega)) _
  · rw [lin₂]
  · rw [lin₂]
    exact D.d_lin hA z₁ _ (fun w' hw' => d₁ w' (by push_cast at hw; omega))
      (fun w' hw' => s₁ w' (by push_cast at hw; omega)) _
  · exact (s₁ w hw).symm.trans (ne₁ w (by omega))

include D in
-- A DG module with a homogeneous dual basis over a nonpositive DG algebra is cofibrant.
private theorem isCofibrantModule : IsCofibrantModule M := by
  intro N P p hp f
  choose! F hF using D.exists_isLift_succ hA p hp f
  let Z : ℕ → ∀ w, (cpx N).X (D.deg w) := fun n => Nat.rec (fun _ => 0) F n
  have hZ (n : ℕ) : D.IsLift p f n (Z n) := by
    induction n with
    | zero => exact fun w hw => absurd (D.deg_nonpos w) (by push_cast at hw; omega)
    | succ n ih => exact (hF n (Z n) ih).1
  have coh (w) (n m : ℕ) (hw : -(n : ℤ) < D.deg w) (hnm : n ≤ m) : Z m w = Z n w := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact ((hF m (Z m) (hZ m)).2 w (by omega)).trans ih
  let z : ∀ w, (cpx N).X (D.deg w) := fun w => Z ((-D.deg w).toNat + 1) w
  have zZ (w) (n : ℕ) (hw : -(n : ℤ) < D.deg w) : z w = Z n w :=
    (coh w _ (max ((-D.deg w).toNat + 1) n) (by omega) (le_max_left _ _)).symm.trans
      (coh w n _ hw (le_max_right _ _))
  have hz (w) : (moduleComponent p (basePt A)).f _ (z w) =
      (moduleComponent f (basePt A)).f _ (D.x w) ∧ z w = D.lin z _ (D.x w) ∧
        (cpx N).d _ (D.deg w + 1) (z w) = D.lin z (D.deg w + 1) ((cpx M).d _ _ (D.x w)) := by
    let n := (-D.deg w).toNat + 1
    have hn : -(n : ℤ) < D.deg w := by omega
    have e (i : ℤ) (hi : D.deg w ≤ i) (v : (cpx M).X i) : D.lin z i v = D.lin (Z n) i v :=
      D.lin_congr hA i (fun w' hw' => zZ w' n (by omega)) v
    rw [e _ le_rfl, e _ (by omega)]
    exact hZ n w hn
  let φ : cpx M ⟶ cpx N :=
    { f := fun n => ModuleCat.ofHom (D.lin z n)
      comm' := fun i j hij => by
        obtain rfl : i + 1 = j := hij
        refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
        exact D.d_lin hA z i (fun w _ => (hz w).2.2) (fun w _ => (hz w).2.1) v }
  refine ⟨homOfAct φ (fun h a v => D.lin_act z h a v), moduleHom_ext ?_⟩
  rw [moduleComponent_comp, moduleComponent_homOfAct]
  ext n v
  exact D.component_lin hA p f z n (fun w _ => (hz w).1) v

end DualBasis

end Cofibrant

/-! ### Normalized classes and shuffles -/

-- A surjective operator, which acts by iterated degeneracies.
private abbrev SurjOp {m n : SimplexCategory} (θ : m ⟶ n) : Prop := Function.Surjective θ.toOrderHom

section Collapse

variable {m : ℕ}

-- An operator that is not injective identifies two consecutive vertices.
private theorem exists_collapse {n : SimplexCategory} (θ : ⦋m⦌ ⟶ n) (hθ : ¬ Mono θ) :
    ∃ i : Fin m, θ.toOrderHom i.castSucc = θ.toOrderHom i.succ := by
  by_contra! h
  exact hθ (SimplexCategory.mono_iff_injective.mpr (Fin.strictMono_iff_lt_succ.mpr fun i =>
    lt_of_le_of_ne (θ.toOrderHom.monotone (Fin.castSucc_le_succ i)) (h i)).injective)

-- The operator sending the vertex `i + 1` to `i` and fixing the others.
private def collapse (i : Fin m) : ⦋m⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk ⟨fun t => if t = i.succ then i.castSucc else t, fun s t hst => by
    change Fin (m + 1) at s t
    simp only [Fin.le_def, Fin.ext_iff] at hst ⊢
    split_ifs with h₁ h₂ h₂ <;> simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂ ⊢ <;> omega⟩

private theorem collapse_not_mono (i : Fin m) : ¬ Mono (collapse i) := by
  rw [SimplexCategory.mono_iff_injective]
  intro h
  refine absurd (h (a₁ := i.castSucc) (a₂ := i.succ) ?_) (Fin.castSucc_lt_succ).ne
  exact (ite_self _).trans (ite_eq_left rfl).symm

private theorem collapse_comp {n : SimplexCategory} (i : Fin m) (θ : ⦋m⦌ ⟶ n)
    (h : θ.toOrderHom i.castSucc = θ.toOrderHom i.succ) : collapse i ≫ θ = θ := by
  ext t
  change (θ.toOrderHom (if t = i.succ then i.castSucc else t)).val = _
  split_ifs with ht
  · rw [ht, h]
  · rfl

end Collapse

section Normalize

variable (V W : SimplicialObject (ModuleCat.{u} k))

private def mooreIso (p : ℕ) (i : ℤ) (h : i = -(p : ℤ)) :
    (normalizeModule V).X i ≅ ((normalizedMooreComplex (ModuleCat.{u} k)).obj V).X p :=
  ((normalizedMooreComplex (ModuleCat.{u} k)).obj V).extendXIso (ComplexShape.embeddingUpIntLE 0)
    (by simp [h])

-- The element of a simplicial module underlying a normalized element.
private def elt (p : ℕ) (i : ℤ) (h : i = -(p : ℤ)) :
    (normalizeModule V).X i →ₗ[k] V.obj (op ⦋p⦌) :=
  ((mooreIso V p i h).hom ≫ (inclusionOfMooreComplexMap V).f p).hom

-- The normalized class of an element of a simplicial module.
private def cls (p : ℕ) (i : ℤ) (h : i = -(p : ℤ)) :
    V.obj (op ⦋p⦌) →ₗ[k] (normalizeModule V).X i :=
  ((PInftyToNormalizedMooreComplex V).f p ≫ (mooreIso V p i h).inv).hom

variable {V W} {p : ℕ} {i : ℤ} (h : i = -(p : ℤ))

private theorem cls_elt (a : (normalizeModule V).X i) : cls V p i h (elt V p i h a) = a := by
  have e : (inclusionOfMooreComplexMap V).f p ≫ (PInftyToNormalizedMooreComplex V).f p = 𝟙 _ :=
    congrArg (fun φ => φ.f p) (splitMonoInclusionOfMooreComplexMap V).id
  have e' : (mooreIso V p i h).hom ≫ ((inclusionOfMooreComplexMap V).f p ≫
      (PInftyToNormalizedMooreComplex V).f p) ≫ (mooreIso V p i h).inv = 𝟙 _ := by
    rw [e, Category.id_comp, Iso.hom_inv_id]
  exact congrArg (fun φ => φ.hom a) e'

private theorem elt_cls (y : V.obj (op ⦋p⦌)) :
    elt V p i h (cls V p i h y) = (PInfty (X := V)).f p y := by
  have e := congrArg (fun φ => (φ.f p).hom y)
    (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap V)
  refine Eq.trans ?_ e
  change (inclusionOfMooreComplexMap V).f p ((mooreIso V p i h).hom
    ((mooreIso V p i h).inv ((PInftyToNormalizedMooreComplex V).f p y))) = _
  rw [Iso.inv_hom_id_apply]
  rfl

private theorem elt_injective : Function.Injective (elt V p i h) :=
  Function.LeftInverse.injective (cls_elt h)

private theorem cls_degenerate {n : SimplexCategory} (θ : ⦋p⦌ ⟶ n) (hθ : ¬ Mono θ)
    (y : V.obj (op n)) : cls V p i h (V.map θ.op y) = 0 := by
  apply elt_injective h
  rw [elt_cls, map_zero]
  exact congrArg (fun φ => φ.hom y) (degeneracy_comp_PInfty V p θ hθ)

-- A linear map killing degenerate elements factors through normalized classes.
private theorem factor {T : Type u} [AddCommGroup T] [Module k T] (F : V.obj (op ⦋p⦌) →ₗ[k] T)
    (hF : ∀ {n : ℕ} (θ : ⦋p⦌ ⟶ ⦋n⦌), SurjOp θ → ¬ Mono θ → ∀ y, F (V.map θ.op y) = 0)
    (y : V.obj (op ⦋p⦌)) : F (elt V p i h (cls V p i h y)) = F y := by
  have hd : DegeneraciesVanish (X := V) (ModuleCat.ofHom F) := by
    cases p with
    | zero => exact (degeneraciesVanish_zero_iff_true _).mpr trivial
    | succ p =>
      refine (degeneraciesVanish_succ_iff _).mpr fun j => ModuleCat.hom_ext (LinearMap.ext <|
        hF (SimplexCategory.σ j) (SimplexCategory.epi_iff_surjective.mp inferInstance) fun _ => ?_)
      have := SimplexCategory.len_le_of_mono (SimplexCategory.σ j)
      simp at this
  rw [degeneraciesVanish_iff_QInfty_f_comp] at hd
  have e := congrArg (fun φ => (φ ≫ ModuleCat.ofHom F).hom y) (PInfty_f_add_QInfty_f (X := V) p)
  rw [Preadditive.add_comp, hd, add_zero] at e
  rw [elt_cls]
  exact e

private def normMap (f : V ⟶ W) : normalizeModule V ⟶ normalizeModule W :=
  ((ComplexShape.embeddingUpIntLE 0).extendFunctor (ModuleCat.{u} k)).map
    ((normalizedMooreComplex (ModuleCat.{u} k)).map f)

private theorem elt_normMap (f : V ⟶ W) (a : (normalizeModule V).X i) :
    elt W p i h ((normMap f).f i a) = f.app _ (elt V p i h a) := by
  have e₁ : (normMap f).f i = (mooreIso V p i h).hom ≫
      ((normalizedMooreComplex (ModuleCat.{u} k)).map f).f p ≫ (mooreIso W p i h).inv :=
    HomologicalComplex.extendMap_f ((normalizedMooreComplex (ModuleCat.{u} k)).map f)
      (ComplexShape.embeddingUpIntLE 0) (by simp [h])
  have e₂ : ((normalizedMooreComplex (ModuleCat.{u} k)).map f).f p ≫
      (inclusionOfMooreComplexMap W).f p = (inclusionOfMooreComplexMap V).f p ≫ f.app _ :=
    congrArg (fun φ => φ.f p) ((inclusionOfMooreComplex (ModuleCat.{u} k)).naturality f)
  have e₃ : (normMap f).f i ≫ (mooreIso W p i h).hom ≫ (inclusionOfMooreComplexMap W).f p =
      ((mooreIso V p i h).hom ≫ (inclusionOfMooreComplexMap V).f p) ≫ f.app _ := by
    rw [e₁, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, e₂, Category.assoc]
  exact congrArg (fun φ => φ.hom a) e₃

private theorem cls_normMap (f : V ⟶ W) (y : V.obj (op ⦋p⦌)) :
    (normMap f).f i (cls V p i h y) = cls W p i h (f.app _ y) := by
  apply elt_injective h
  rw [elt_normMap, elt_cls, elt_cls]
  exact congrArg (fun φ => φ.hom y) (PInfty_f_naturality p f).symm

variable (V) in
private theorem normalized_pos {i : ℤ} (hi : 0 < i) (a : (normalizeModule V).X i) : a = 0 := by
  have h : Limits.IsZero ((normalizeModule V).X i) :=
    ((normalizedMooreComplex (ModuleCat.{u} k)).obj V).isZero_extend_X
      (ComplexShape.embeddingUpIntLE 0) i
        ((ComplexShape.notMem_range_embeddingUpIntLE_iff 0 i).mpr hi)
  exact congrArg (fun φ => φ.hom a) (h.eq_of_src (𝟙 _) 0)

private theorem cls_cases {i : ℤ} (a : (normalizeModule V).X i) :
    a = 0 ∨ ∃ (p : ℕ) (h : i = -(p : ℤ)) (x : V.obj (op ⦋p⦌)), cls V p i h x = a := by
  by_cases hi : 0 < i
  · exact Or.inl (normalized_pos V hi a)
  · exact Or.inr ⟨(-i).toNat, by omega, _, cls_elt _ a⟩

end Normalize

section Shuffles

variable {p q : ℕ}

private theorem left_val (s : Shuffle p q) (a : Fin (p + q + 1)) :
    ((leftProjection s).toOrderHom a).val = (s.val.filter fun j => j.val < a.val).card := rfl

private theorem right_val (s : Shuffle p q) (a : Fin (p + q + 1)) :
    ((rightProjection s).toOrderHom a).val = (s.valᶜ.filter fun j => j.val < a.val).card := rfl

-- Each step belongs to exactly one side.
private theorem left_add_right (s : Shuffle p q) (a : Fin (p + q + 1)) :
    ((leftProjection s).toOrderHom a).val + ((rightProjection s).toOrderHom a).val = a.val := by
  rw [left_val, right_val, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter disjoint_compl_right), ← Finset.filter_union,
    Finset.union_compl, Fin.card_filter_val_lt, min_eq_right (by omega)]

private theorem left_last (s : Shuffle p q) :
    ((leftProjection s).toOrderHom (Fin.last (p + q))).val = p := by
  have h₁ : ((leftProjection s).toOrderHom (Fin.last (p + q))).val +
    ((rightProjection s).toOrderHom (Fin.last (p + q))).val = p + q := left_add_right s _
  have h₂ : ((leftProjection s).toOrderHom (Fin.last (p + q))).val < p + 1 := Fin.isLt _
  have h₃ : ((rightProjection s).toOrderHom (Fin.last (p + q))).val < q + 1 := Fin.isLt _
  omega

private theorem right_last (s : Shuffle p q) :
    ((rightProjection s).toOrderHom (Fin.last (p + q))).val = q := by
  have h : ((leftProjection s).toOrderHom (Fin.last (p + q))).val +
    ((rightProjection s).toOrderHom (Fin.last (p + q))).val = p + q := left_add_right s _
  rw [left_last] at h
  omega

-- If `f + g` is the identity and `g` is monotone, then `f` jumps over each value it passes while
-- `g` stays constant.
private theorem exists_jump {n : ℕ} (f g : Fin (n + 1) → ℕ) (hg : Monotone g)
    (h : ∀ a, f a + g a = a.val) {i : ℕ} (hi : i < f (Fin.last n)) :
    ∃ a b : Fin (n + 1), a < b ∧ f a = i ∧ f b = i + 1 ∧ g a = g b := by
  let S := Finset.univ.filter fun a => i < f a
  have hS : S.Nonempty := ⟨Fin.last n, by simp [S, hi]⟩
  obtain ⟨b, hb, hmin⟩ := S.exists_minimal hS
  have hb : i < f b := by simpa [S] using hb
  have h₀ := h b
  let a : Fin (n + 1) := ⟨b.val - 1, by omega⟩
  have hab : a < b := by
    change b.val - 1 < b.val
    omega
  have ha : f a ≤ i := by
    by_contra ha
    exact absurd (hmin (by simpa [S] using ha) hab.le) (not_le.mpr hab)
  have h₁ : f a + g a = b.val - 1 := h a
  have h₂ := hg hab.le
  exact ⟨a, b, hab, by omega, by omega, by omega⟩

private theorem left_step (s : Shuffle p q) (i : Fin p) : ∃ a b : Fin (p + q + 1), a < b ∧
    (leftProjection s).toOrderHom a = i.castSucc ∧ (leftProjection s).toOrderHom b = i.succ ∧
      (rightProjection s).toOrderHom a = (rightProjection s).toOrderHom b := by
  obtain ⟨a, b, hab, ha, hb, h⟩ := exists_jump
    (fun a => ((leftProjection s).toOrderHom a).val)
    (fun a => ((rightProjection s).toOrderHom a).val)
    (fun _ _ h => (rightProjection s).toOrderHom.monotone h) (left_add_right s)
    (i := i.val) (by simp only [left_last]; exact i.isLt)
  exact ⟨a, b, hab, Fin.ext ha, Fin.ext hb, Fin.ext h⟩

private theorem right_step (s : Shuffle p q) (i : Fin q) : ∃ a b : Fin (p + q + 1), a < b ∧
    (rightProjection s).toOrderHom a = i.castSucc ∧ (rightProjection s).toOrderHom b = i.succ ∧
      (leftProjection s).toOrderHom a = (leftProjection s).toOrderHom b := by
  obtain ⟨a, b, hab, ha, hb, h⟩ := exists_jump
    (fun a => ((rightProjection s).toOrderHom a).val)
    (fun a => ((leftProjection s).toOrderHom a).val)
    (fun _ _ h => (leftProjection s).toOrderHom.monotone h)
    (fun a => (add_comm _ _).trans (left_add_right s a))
    (i := i.val) (by simp only [right_last]; exact i.isLt)
  exact ⟨a, b, hab, Fin.ext ha, Fin.ext hb, Fin.ext h⟩

private theorem left_surjective (s : Shuffle p q) : SurjOp (leftProjection s) := by
  intro i
  change Fin (p + 1) at i
  induction i using Fin.lastCases with
  | last => exact ⟨Fin.last (p + q), Fin.ext (left_last s)⟩
  | cast i => exact (left_step s i).imp fun a h => h.choose_spec.2.1

private theorem right_surjective (s : Shuffle p q) : SurjOp (rightProjection s) := by
  intro i
  change Fin (q + 1) at i
  induction i using Fin.lastCases with
  | last => exact ⟨Fin.last (p + q), Fin.ext (right_last s)⟩
  | cast i => exact (right_step s i).imp fun a h => h.choose_spec.2.1

end Shuffles

section Pairing

variable (U V W : SimplicialObject (ModuleCat.{u} k))

-- A bilinear pairing of simplicial modules.
private structure Pairing where
  β : ∀ n, U.obj n →ₗ[k] V.obj n →ₗ[k] W.obj n
  nat : ∀ {n m} (f : n ⟶ m) (x : U.obj n) (y : V.obj n),
    W.map f (β n x y) = β m (U.map f x) (V.map f y)

namespace Pairing

variable {U V W} (B : Pairing U V W)

-- The signed shuffle of a pairing.
private def shuffle (p q : ℕ) :
    U.obj (op ⦋p⦌) →ₗ[k] V.obj (op ⦋q⦌) →ₗ[k] W.obj (op ⦋p + q⦌) :=
  ∑ s : Shuffle p q, (-1 : k) ^ inversions s •
    ((B.β _).compl₁₂ (U.map (leftProjection s).op).hom (V.map (rightProjection s).op).hom)

private theorem shuffle_apply (p q : ℕ) (x : U.obj (op ⦋p⦌)) (y : V.obj (op ⦋q⦌)) :
    B.shuffle p q x y = ∑ s : Shuffle p q, (-1 : k) ^ inversions s •
      B.β _ (U.map (leftProjection s).op x) (V.map (rightProjection s).op y) := by
  simp only [shuffle, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

-- The pairing of two pullbacks along operators identifying the same two vertices is degenerate.
private theorem degenerate {n : ℕ} {i : ℤ} (h : i = -(n : ℤ)) {a b : SimplexCategory}
    (f : ⦋n⦌ ⟶ a) (g : ⦋n⦌ ⟶ b) {c d : Fin (n + 1)} (hcd : c < d)
    (hf : f.toOrderHom c = f.toOrderHom d) (hg : g.toOrderHom c = g.toOrderHom d)
    (x : U.obj (op a)) (y : V.obj (op b)) :
    cls W n i h (B.β _ (U.map f.op x) (V.map g.op y)) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin n, c = j.castSucc := ⟨⟨c.val, by omega⟩, rfl⟩
  have key {e : SimplexCategory} (θ : ⦋n⦌ ⟶ e) (hθ : θ.toOrderHom j.castSucc = θ.toOrderHom d) :
      collapse j ≫ θ = θ :=
    collapse_comp j θ (le_antisymm (θ.toOrderHom.monotone (Fin.castSucc_le_succ j))
      (hθ ▸ θ.toOrderHom.monotone (Fin.castSucc_lt_iff_succ_le.mp hcd)))
  have e : B.β _ (U.map f.op x) (V.map g.op y) =
      W.map (collapse j).op (B.β _ (U.map f.op x) (V.map g.op y)) := by
    conv_lhs => rw [← key f hf, ← key g hg]
    rw [B.nat, op_comp, op_comp, U.map_comp, V.map_comp]
    rfl
  rw [e]
  exact cls_degenerate h _ (collapse_not_mono j) _

variable {p q : ℕ}

private theorem cls_shuffle_left {l : ℤ} (hl : l = -((p + q : ℕ) : ℤ)) {n : ℕ} (θ : ⦋p⦌ ⟶ ⦋n⦌)
    (hθ : ¬ Mono θ) (x : U.obj (op ⦋n⦌)) (y : V.obj (op ⦋q⦌)) :
    cls W (p + q) l hl (B.shuffle p q (U.map θ.op x) y) = 0 := by
  obtain ⟨i, hi⟩ := exists_collapse θ hθ
  rw [B.shuffle_apply, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  obtain ⟨a, b, hab, ha, hb, h⟩ := left_step s i
  have e : U.map (leftProjection s).op (U.map θ.op x) = U.map (leftProjection s ≫ θ).op x :=
    (congrArg (fun φ => φ.hom x) (U.map_comp θ.op (leftProjection s).op)).symm
  rw [map_smul, e, B.degenerate hl _ _ hab ?_ h, smul_zero]
  change θ.toOrderHom ((leftProjection s).toOrderHom a) =
    θ.toOrderHom ((leftProjection s).toOrderHom b)
  rw [ha, hb, hi]

private theorem cls_shuffle_right {l : ℤ} (hl : l = -((p + q : ℕ) : ℤ)) {n : ℕ} (θ : ⦋q⦌ ⟶ ⦋n⦌)
    (hθ : ¬ Mono θ) (x : U.obj (op ⦋p⦌)) (y : V.obj (op ⦋n⦌)) :
    cls W (p + q) l hl (B.shuffle p q x (V.map θ.op y)) = 0 := by
  obtain ⟨i, hi⟩ := exists_collapse θ hθ
  rw [B.shuffle_apply, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  obtain ⟨a, b, hab, ha, hb, h⟩ := right_step s i
  have e : V.map (rightProjection s).op (V.map θ.op y) = V.map (rightProjection s ≫ θ).op y :=
    (congrArg (fun φ => φ.hom y) (V.map_comp θ.op (rightProjection s).op)).symm
  rw [map_smul, e, B.degenerate hl _ _ hab h ?_, smul_zero]
  change θ.toOrderHom ((rightProjection s).toOrderHom a) =
    θ.toOrderHom ((rightProjection s).toOrderHom b)
  rw [ha, hb, hi]

-- The class of a shuffle only depends on the classes of its factors.
private theorem cls_shuffle {i j l : ℤ} (hi : i = -(p : ℤ)) (hj : j = -(q : ℤ))
    (hl : l = -((p + q : ℕ) : ℤ)) (x : U.obj (op ⦋p⦌)) (y : V.obj (op ⦋q⦌)) :
    cls W (p + q) l hl (B.shuffle p q (elt U p i hi (cls U p i hi x))
      (elt V q j hj (cls V q j hj y))) = cls W (p + q) l hl (B.shuffle p q x y) := by
  have h₁ := factor hi (((B.shuffle p q).compr₂ (cls W (p + q) l hl)).flip
    (elt V q j hj (cls V q j hj y))) (fun θ _ hθ z => B.cls_shuffle_left hl θ hθ z _) x
  have h₂ := factor hj (((B.shuffle p q).compr₂ (cls W (p + q) l hl)) x)
    (fun θ _ hθ z => B.cls_shuffle_right hl θ hθ x z) y
  exact h₁.trans h₂

end Pairing

end Pairing

/-! ### The action on a normalized simplicial module -/

section AlgebraMaps

variable {A A' : DGAlgebra k} (φ : A ⟶ A')

private theorem map_algMul {p q r : ℤ} (h : p + q = r) (a : A.X.X p) (b : A.X.X q) :
    φ.hom.f r (algMul A h a b) = algMul A' h (φ.hom.f p a) (φ.hom.f q b) := by
  have e := (algebraFunctor φ).dgMap_dgComp (R := k) (X := (PUnit.unit : PUnit.{u + 1}))
    (Y := (PUnit.unit : PUnit.{u + 1})) (Z := (PUnit.unit : PUnit.{u + 1})) a b h
  simp only [EnrichedFunctor.dgMap_apply] at e
  exact e

private theorem map_algOne : φ.hom.f 0 (algOne A) = algOne A' := by
  have e := (algebraFunctor φ).dgMap_dgId (R := k) (PUnit.unit : PUnit.{u + 1})
  simp only [EnrichedFunctor.dgMap_apply] at e
  exact e

end AlgebraMaps

private theorem hom_inv_apply {K L : Cochains k} (e : K ≅ L) (i : ℤ) (a : K.X i) :
    e.inv.f i (e.hom.f i a) = a :=
  congrArg (fun φ => (φ.f i).hom a) e.hom_inv_id

private theorem inv_hom_apply {K L : Cochains k} (e : K ≅ L) (i : ℤ) (a : L.X i) :
    e.hom.f i (e.inv.f i a) = a :=
  congrArg (fun φ => (φ.f i).hom a) e.inv_hom_id

section Algebras

variable (N : ShuffleAlgebraFunctor k) (E : SAlg k)

-- The underlying simplicial module of a simplicial algebra.
private abbrev umod : SimplicialObject (ModuleCat.{u} k) := E ⋙ toModules k

private abbrev shIso : (N.functor.obj E).X ≅ normalizeModule (umod E) := (N.model E).complexIso

private def mulPairing : Pairing (umod E) (umod E) (umod E) where
  β n := LinearMap.mul k (E.obj n)
  nat {n _} f x y := map_mul (E.map f).hom (show E.obj n from x) (show E.obj n from y)

-- The class in the shuffle algebra of an element of a simplicial algebra.
private def algCls (p : ℕ) (i : ℤ) (h : i = -(p : ℤ)) :
    E.obj (op ⦋p⦌) →ₗ[k] (N.functor.obj E).X.X i :=
  ((shIso N E).inv.f i).hom ∘ₗ cls (umod E) p i h

-- The element of a simplicial algebra underlying an element of its shuffle algebra.
private def algElt (p : ℕ) (i : ℤ) (h : i = -(p : ℤ)) :
    (N.functor.obj E).X.X i →ₗ[k] E.obj (op ⦋p⦌) :=
  elt (umod E) p i h ∘ₗ ((shIso N E).hom.f i).hom

variable {N E}

private theorem algCls_algElt {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (a : (N.functor.obj E).X.X i) :
    algCls N E p i h (algElt N E p i h a) = a :=
  (congrArg ((shIso N E).inv.f i) (cls_elt h _)).trans (hom_inv_apply _ _ _)

private theorem algElt_algCls {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (x : E.obj (op ⦋p⦌)) :
    algElt N E p i h (algCls N E p i h x) = elt (umod E) p i h (cls (umod E) p i h x) :=
  congrArg (elt (umod E) p i h) (inv_hom_apply _ _ _)

private theorem algebra_pos {i : ℤ} (hi : 0 < i) (a : (N.functor.obj E).X.X i) : a = 0 := by
  rw [← hom_inv_apply (shIso N E) i a, normalized_pos _ hi ((shIso N E).hom.f i a), map_zero]

private theorem algCls_cases {i : ℤ} (a : (N.functor.obj E).X.X i) :
    a = 0 ∨ ∃ (p : ℕ) (h : i = -(p : ℤ)) (x : E.obj (op ⦋p⦌)), algCls N E p i h x = a := by
  by_cases hi : 0 < i
  · exact Or.inl (algebra_pos hi a)
  · exact Or.inr ⟨(-i).toNat, by omega, _, algCls_algElt _ a⟩

private theorem algElt_mul {p q : ℕ} {i j l : ℤ} (hi : i = -(p : ℤ)) (hj : j = -(q : ℤ))
    (hl : l = -((p + q : ℕ) : ℤ)) (h : i + j = l) (a : (N.functor.obj E).X.X i)
    (b : (N.functor.obj E).X.X j) :
    algElt N E (p + q) l hl (algMul (N.functor.obj E) h a b) =
      (mulPairing E).shuffle p q (algElt N E p i hi a) (algElt N E q j hj b) := by
  subst hi hj hl
  rw [Pairing.shuffle_apply, ← multiplyHomogeneous_eq]
  exact (N.model E).product p q a b

private theorem algMul_algCls {p q : ℕ} {i j l : ℤ} (hi : i = -(p : ℤ)) (hj : j = -(q : ℤ))
    (hl : l = -((p + q : ℕ) : ℤ)) (h : i + j = l) (x : E.obj (op ⦋p⦌)) (y : E.obj (op ⦋q⦌)) :
    algMul (N.functor.obj E) h (algCls N E p i hi x) (algCls N E q j hj y) =
      algCls N E (p + q) l hl ((mulPairing E).shuffle p q x y) := by
  rw [← algCls_algElt hl (algMul (N.functor.obj E) h _ _), algElt_mul hi hj hl, algElt_algCls,
    algElt_algCls]
  exact congrArg ((shIso N E).inv.f l) ((mulPairing E).cls_shuffle hi hj hl x y)

variable {E' : SAlg k} (f : E ⟶ E')

private theorem algElt_map {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (a : (N.functor.obj E).X.X i) :
    algElt N E' p i h ((N.functor.map f).hom.f i a) = (f.app _).hom (algElt N E p i h a) := by
  have e := congrArg (fun φ => elt (umod E') p i h ((φ.f i).hom a)) (N.map_eq f)
  exact e.trans (elt_normMap h (Functor.whiskerRight f (toModules k)) _)

private theorem map_algCls {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (x : E.obj (op ⦋p⦌)) :
    (N.functor.map f).hom.f i (algCls N E p i h x) = algCls N E' p i h ((f.app _).hom x) := by
  rw [← algCls_algElt h ((N.functor.map f).hom.f i _), algElt_map, algElt_algCls]
  refine congrArg ((shIso N E').inv.f i) ((cls_normMap h (Functor.whiskerRight f (toModules k))
    (elt (umod E) p i h (cls (umod E) p i h x))).symm.trans ?_)
  rw [cls_elt]
  exact cls_normMap h (Functor.whiskerRight f (toModules k)) x

end Algebras

-- A simplicial module over a simplicial algebra.
private structure SimpMod (B : SAlg k) where
  V : SimplicialObject (ModuleCat.{u} k)
  smul : ∀ n : SimplexCategoryᵒᵖ, B.obj n →ₗ[k] V.obj n →ₗ[k] V.obj n
  one_act : ∀ n v, smul n 1 v = v
  mul_act : ∀ n a b v, smul n (a * b) v = smul n a (smul n b v)
  map_act : ∀ {n m} (f : n ⟶ m) a v, V.map f (smul n a v) = smul m ((B.map f).hom a) (V.map f v)

namespace SimpMod

variable {B : SAlg k} (M : SimpMod B)

private def pairing : Pairing (umod B) M.V M.V where
  β n := M.smul n
  nat f x y := M.map_act f x y

private theorem smul_left_comm (n) (a b : B.obj n) (v : M.V.obj n) :
    M.smul n a (M.smul n b v) = M.smul n b (M.smul n a v) := by
  rw [← M.mul_act, ← M.mul_act, mul_comm]

-- The square-zero extension by the module, in one simplicial degree.
private def Sq (n : SimplexCategoryᵒᵖ) : Type u := B.obj n × M.V.obj n

namespace Sq

variable {M} {n : SimplexCategoryᵒᵖ}

private instance instAddCommGroupSq : AddCommGroup (M.Sq n) :=
  inferInstanceAs (AddCommGroup (B.obj n × M.V.obj n))

private instance instModuleSq : Module k (M.Sq n) :=
  inferInstanceAs (Module k (B.obj n × M.V.obj n))

private instance instMulSq : Mul (M.Sq n) :=
  ⟨fun x y => (x.1 * y.1, M.smul n x.1 y.2 + M.smul n y.1 x.2)⟩

private instance instOneSq : One (M.Sq n) := ⟨((1 : B.obj n), (0 : M.V.obj n))⟩

private theorem mul_fst (x y : M.Sq n) : (x * y).1 = x.1 * y.1 := rfl
private theorem mul_snd (x y : M.Sq n) : (x * y).2 = M.smul n x.1 y.2 + M.smul n y.1 x.2 := rfl
private theorem one_fst : (1 : M.Sq n).1 = 1 := rfl
private theorem one_snd : (1 : M.Sq n).2 = 0 := rfl
private theorem add_fst (x y : M.Sq n) : (x + y).1 = x.1 + y.1 := rfl
private theorem add_snd (x y : M.Sq n) : (x + y).2 = x.2 + y.2 := rfl
private theorem zero_fst : (0 : M.Sq n).1 = 0 := rfl
private theorem zero_snd : (0 : M.Sq n).2 = 0 := rfl
private theorem smul_fst (c : k) (x : M.Sq n) : (c • x).1 = c • x.1 := rfl
private theorem smul_snd (c : k) (x : M.Sq n) : (c • x).2 = c • x.2 := rfl

private theorem ext' {x y : M.Sq n} (h₁ : x.1 = y.1) (h₂ : x.2 = y.2) : x = y := Prod.ext h₁ h₂

private instance instCommRingSq : CommRing (M.Sq n) :=
  { instAddCommGroupSq, instMulSq, instOneSq with
    left_distrib := fun x y z => ext' (mul_add _ _ _) (by
      simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply]
      abel)
    right_distrib := fun x y z => ext' (add_mul _ _ _) (by
      simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply]
      abel)
    zero_mul := fun x => ext' (zero_mul _) (by
      simp only [mul_snd, zero_fst, zero_snd, map_zero, LinearMap.zero_apply, add_zero])
    mul_zero := fun x => ext' (mul_zero _) (by
      simp only [mul_snd, zero_fst, zero_snd, map_zero, LinearMap.zero_apply, add_zero])
    mul_assoc := fun x y z => ext' (mul_assoc _ _ _) (by
      simp only [mul_snd, mul_fst, map_add, M.mul_act]
      rw [M.smul_left_comm n z.1 x.1, M.smul_left_comm n z.1 y.1, add_assoc])
    one_mul := fun x => ext' (one_mul _) (by
      simp only [mul_snd, one_fst, one_snd, map_zero, M.one_act, add_zero])
    mul_one := fun x => ext' (mul_one _) (by
      simp only [mul_snd, one_fst, one_snd, map_zero, M.one_act, zero_add])
    mul_comm := fun x y => ext' (mul_comm _ _) (add_comm _ _) }

private instance instAlgebraSq : Algebra k (M.Sq n) :=
  Algebra.ofModule
    (fun r x y => ext' (smul_mul_assoc _ _ _) (by
      simp only [mul_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add]))
    (fun r x y => ext' (mul_smul_comm _ _ _) (by
      simp only [mul_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add]))

end Sq

-- The square-zero extension as a simplicial algebra.
private def sqz : SAlg k where
  obj n := CommAlgCat.of k (M.Sq n)
  map {n m} f := CommAlgCat.ofHom
    { toFun := fun x => ((B.map f).hom x.1, M.V.map f x.2)
      map_one' := Sq.ext' (map_one _) (map_zero _)
      map_mul' := fun x y => Sq.ext' (map_mul _ _ _) (by
        change M.V.map f (M.smul n x.1 y.2 + M.smul n y.1 x.2) = _
        rw [map_add, M.map_act, M.map_act]
        rfl)
      map_zero' := Sq.ext' (map_zero _) (map_zero _)
      map_add' := fun x y => Sq.ext' (map_add _ _ _) (map_add _ _ _)
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        refine Sq.ext' ?_ ?_
        · change (B.map f).hom (r • 1) = r • 1
          rw [map_smul, map_one]
        · change M.V.map f (r • 0) = r • 0
          rw [smul_zero, map_zero, smul_zero] }
  map_id n := by
    ext x
    exact Sq.ext' (congrArg (fun φ => φ.hom x.1) (B.map_id n))
      (congrArg (fun φ => φ.hom x.2) (M.V.map_id n))
  map_comp f g := by
    ext x
    exact Sq.ext' (congrArg (fun φ => φ.hom x.1) (B.map_comp f g))
      (congrArg (fun φ => φ.hom x.2) (M.V.map_comp f g))

private def inl : B ⟶ M.sqz where
  app n := CommAlgCat.ofHom
    { toFun := fun x => ((x, 0) : B.obj n × M.V.obj n)
      map_one' := rfl
      map_mul' := fun x y => Sq.ext' rfl (by
        rw [Sq.mul_snd]
        simp only [map_zero, add_zero])
      map_zero' := rfl
      map_add' := fun x y => Sq.ext' rfl (add_zero _).symm
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact Sq.ext' rfl (smul_zero _).symm }
  naturality n m f := by
    ext x
    exact Sq.ext' rfl (map_zero (M.V.map f).hom).symm

private def fst : M.sqz ⟶ B where
  app n := CommAlgCat.ofHom
    { toFun := fun x : M.Sq n => x.1
      map_one' := rfl
      map_mul' := fun x y => rfl
      map_zero' := rfl
      map_add' := fun x y => rfl
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        rfl }
  naturality _ _ _ := rfl

private def inr : M.V ⟶ umod M.sqz where
  app n := ModuleCat.ofHom (LinearMap.inr k (B.obj n) (M.V.obj n))
  naturality n m f := by
    ext x
    exact Sq.ext' (map_zero (B.map f).hom).symm rfl

private def snd : umod M.sqz ⟶ M.V where
  app n := ModuleCat.ofHom (LinearMap.snd k (B.obj n) (M.V.obj n))
  naturality _ _ _ := rfl

variable (N : ShuffleAlgebraFunctor k)

-- The normalized module as a retract of the shuffle algebra of the square-zero extension.
private def incl : normalizeModule M.V ⟶ (N.functor.obj M.sqz).X :=
  normMap M.inr ≫ (shIso N M.sqz).inv

private def proj : (N.functor.obj M.sqz).X ⟶ normalizeModule M.V :=
  (shIso N M.sqz).hom ≫ normMap M.snd

variable {N}

private theorem algElt_incl {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (v : (normalizeModule M.V).X i) :
    algElt N M.sqz p i h ((M.incl N).f i v) = M.inr.app _ (elt M.V p i h v) :=
  (congrArg (elt (umod M.sqz) p i h) (inv_hom_apply _ _ _)).trans (elt_normMap h M.inr v)

private theorem elt_proj {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (a : (N.functor.obj M.sqz).X.X i) :
    elt M.V p i h ((M.proj N).f i a) = M.snd.app _ (algElt N M.sqz p i h a) :=
  elt_normMap h M.snd _

private theorem incl_cls {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (v : M.V.obj (op ⦋p⦌)) :
    (M.incl N).f i (cls M.V p i h v) = algCls N M.sqz p i h (M.inr.app _ v) :=
  congrArg ((shIso N M.sqz).inv.f i) (cls_normMap h M.inr v)

private theorem proj_algCls {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (x : M.sqz.obj (op ⦋p⦌)) :
    (M.proj N).f i (algCls N M.sqz p i h x) = cls M.V p i h (M.snd.app _ x) :=
  (congrArg ((normMap M.snd).f i) (inv_hom_apply _ _ _)).trans (cls_normMap h M.snd x)

private theorem proj_incl {i : ℤ} (v : (normalizeModule M.V).X i) :
    (M.proj N).f i ((M.incl N).f i v) = v := by
  rcases cls_cases v with rfl | ⟨p, h, x, rfl⟩
  · rw [map_zero, map_zero]
  · rw [incl_cls, proj_algCls]
    rfl

private theorem fst_incl {i : ℤ} (v : (normalizeModule M.V).X i) :
    (N.functor.map M.fst).hom.f i ((M.incl N).f i v) = 0 := by
  rcases cls_cases v with rfl | ⟨p, h, x, rfl⟩
  · rw [map_zero, map_zero]
  · rw [incl_cls, map_algCls]
    exact map_zero _

private theorem incl_proj {i : ℤ} (a : (N.functor.obj M.sqz).X.X i)
    (ha : (N.functor.map M.fst).hom.f i a = 0) : (M.incl N).f i ((M.proj N).f i a) = a := by
  by_cases hi : 0 < i
  · rw [algebra_pos hi a, map_zero, map_zero]
  · have h : i = -((-i).toNat : ℤ) := by omega
    rw [← algCls_algElt h ((M.incl N).f i _), algElt_incl, elt_proj]
    conv_rhs => rw [← algCls_algElt h a]
    have h₀ := congrArg (algElt N B _ i h) ha
    rw [algElt_map, map_zero] at h₀
    exact congrArg _ (Sq.ext' h₀.symm rfl)

-- The module is an ideal of the extension.
private theorem incl_proj_algMul {p q n : ℤ} (h : p + q = n) (a : (N.functor.obj M.sqz).X.X p)
    (v : (normalizeModule M.V).X q) :
    (M.incl N).f n ((M.proj N).f n (algMul (N.functor.obj M.sqz) h a ((M.incl N).f q v))) =
      algMul (N.functor.obj M.sqz) h a ((M.incl N).f q v) := by
  apply incl_proj
  rw [map_algMul, fst_incl, map_zero]

variable (N)

-- The action of the shuffle algebra on the normalized module, through the square-zero extension.
private def action : DGAction (N.functor.obj B) (normalizeModule M.V) where
  act {p q n} h := ((algMul (N.functor.obj M.sqz) h).compl₁₂ ((N.functor.map M.inl).hom.f p).hom
    ((M.incl N).f q).hom).compr₂ ((M.proj N).f n).hom
  d_act {p q n} h a v := by
    change (normalizeModule M.V).d n (n + 1) ((M.proj N).f n (algMul (N.functor.obj M.sqz) h
      ((N.functor.map M.inl).hom.f p a) ((M.incl N).f q v))) =
      (M.proj N).f (n + 1) (algMul (N.functor.obj M.sqz) _ ((N.functor.map M.inl).hom.f (p + 1)
        ((N.functor.obj B).X.d p (p + 1) a)) ((M.incl N).f q v)) +
      p.negOnePow • (M.proj N).f (n + 1) (algMul (N.functor.obj M.sqz) _
        ((N.functor.map M.inl).hom.f p a)
          ((M.incl N).f (q + 1) ((normalizeModule M.V).d q (q + 1) v)))
    rw [← hom_d, d_algMul, map_add, hom_d, hom_d, Units.smul_def, Units.smul_def, map_zsmul]
  one_act {q} v := by
    change (M.proj N).f q (algMul (N.functor.obj M.sqz) _
      ((N.functor.map M.inl).hom.f 0 (algOne _)) ((M.incl N).f q v)) = v
    rw [map_algOne, algOne_mul, proj_incl]
  mul_act {p q r pq qr n} hpq hqr h a b v := by
    change (M.proj N).f n (algMul (N.functor.obj M.sqz) h ((N.functor.map M.inl).hom.f pq
        (algMul (N.functor.obj B) hpq a b)) ((M.incl N).f r v)) =
      (M.proj N).f n (algMul (N.functor.obj M.sqz) _ ((N.functor.map M.inl).hom.f p a)
        ((M.incl N).f qr ((M.proj N).f qr (algMul (N.functor.obj M.sqz) hqr
          ((N.functor.map M.inl).hom.f q b) ((M.incl N).f r v)))))
    rw [incl_proj_algMul, map_algMul, algMul_assoc _ hpq hqr h]

private theorem action_apply {p q n : ℤ} (h : p + q = n) (a : (N.functor.obj B).X.X p)
    (v : (normalizeModule M.V).X q) : (M.action N).act h a v =
      (M.proj N).f n (algMul (N.functor.obj M.sqz) h ((N.functor.map M.inl).hom.f p a)
        ((M.incl N).f q v)) := rfl

private theorem snd_shuffle (p q : ℕ) (x : B.obj (op ⦋p⦌)) (v : M.V.obj (op ⦋q⦌)) :
    M.snd.app _ ((mulPairing M.sqz).shuffle p q ((M.inl.app _).hom x) (M.inr.app _ v)) =
      M.pairing.shuffle p q x v := by
  rw [Pairing.shuffle_apply, Pairing.shuffle_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul]
  have e : M.smul (op ⦋p + q⦌) ((B.map (rightProjection s).op).hom 0)
      (M.V.map (leftProjection s).op 0) = 0 := by
    rw [map_zero, map_zero, map_zero]
    rfl
  exact congrArg _ ((congrArg (M.smul (op ⦋p + q⦌) ((B.map (leftProjection s).op).hom x)
    (M.V.map (rightProjection s).op v) + ·) e).trans (add_zero _))

-- The action of a class on a class is the class of the shuffle.
private theorem action_cls {p q : ℕ} {i l n : ℤ} (hi : i = -(p : ℤ)) (hl : l = -(q : ℤ))
    (hn : n = -((p + q : ℕ) : ℤ)) (h : i + l = n) (x : B.obj (op ⦋p⦌)) (v : M.V.obj (op ⦋q⦌)) :
    (M.action N).act h (algCls N B p i hi x) (cls M.V q l hl v) =
      cls M.V (p + q) n hn (M.pairing.shuffle p q x v) := by
  rw [action_apply, map_algCls, incl_cls, algMul_algCls hi hl hn, proj_algCls, snd_shuffle]

-- The element underlying the action is the shuffle of the underlying elements.
private theorem elt_action {p q : ℕ} {i l n : ℤ} (hi : i = -(p : ℤ)) (hl : l = -(q : ℤ))
    (hn : n = -((p + q : ℕ) : ℤ)) (h : i + l = n) (a : (N.functor.obj B).X.X i)
    (v : (normalizeModule M.V).X l) :
    elt M.V (p + q) n hn ((M.action N).act h a v) =
      M.pairing.shuffle p q (algElt N B p i hi a) (elt M.V q l hl v) := by
  rw [action_apply, elt_proj, algElt_mul hi hl hn, algElt_map, algElt_incl, snd_shuffle]

end SimpMod

/-! ### Sections compatible with degeneracies -/

section Sections

-- Degreewise algebra maps commuting with degeneracies, but not with faces.
private structure DegHom (E E' : SAlg k) where
  app : ∀ n : ℕ, E.obj (op ⦋n⦌) →ₐ[k] E'.obj (op ⦋n⦌)
  comm : ∀ {m n : ℕ} (τ : ⦋m⦌ ⟶ ⦋n⦌), SurjOp τ → ∀ x : E.obj (op ⦋n⦌),
    app m ((E.map τ.op).hom x) = (E'.map τ.op).hom (app n x)

private def cofreeSub (E : SAlg k) (n : SimplexCategory) :
    Subalgebra k (∀ (m : ℕ) (_ : ⦋m⦌ ⟶ n), E.obj (op ⦋m⦌)) where
  carrier := {x | ∀ (m m' : ℕ) (τ : ⦋m'⦌ ⟶ ⦋m⦌), SurjOp τ → ∀ θ : ⦋m⦌ ⟶ n,
    x m' (τ ≫ θ) = (E.map τ.op).hom (x m θ)}
  mul_mem' hx hy m m' τ hτ θ := by
    simp only [Pi.mul_apply, hx m m' τ hτ θ, hy m m' τ hτ θ, map_mul]
  add_mem' hx hy m m' τ hτ θ := by
    simp only [Pi.add_apply, hx m m' τ hτ θ, hy m m' τ hτ θ, map_add]
  algebraMap_mem' r m m' τ hτ θ := by
    simp only [Pi.algebraMap_apply, AlgHom.commutes]

-- The value at `E` of the right adjoint of the restriction from operators to degeneracies: an
-- `n`-simplex is a family of simplices of `E`, indexed by the operators into `[n]` and compatible
-- with degeneracies.
private def cofree (E : SAlg k) : SAlg k where
  obj n := CommAlgCat.of k (cofreeSub E n.unop)
  map {n n'} α := CommAlgCat.ofHom
    { toFun := fun x => ⟨fun m θ => x.1 m (θ ≫ α.unop), fun m m' τ hτ θ =>
        (congrArg (x.1 m') (Category.assoc τ θ α.unop)).trans (x.2 m m' τ hτ _)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_id n := by
    ext x m θ
    exact congrArg (x.1 m) (Category.comp_id θ)
  map_comp α β := by
    ext x m θ
    exact congrArg (x.1 m) (Category.assoc θ _ _).symm

private def cofreeMap {E E' : SAlg k} (f : DegHom E E') : cofree E ⟶ cofree E' where
  app n := CommAlgCat.ofHom
    { toFun := fun x => ⟨fun m θ => f.app m (x.1 m θ), fun m m' τ hτ θ => by
        dsimp only
        rw [x.2 m m' τ hτ θ, f.comm τ hτ]⟩
      map_one' := Subtype.ext (funext fun m => funext fun θ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun m => funext fun θ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun m => funext fun θ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun m => funext fun θ => map_add _ _ _)
      commutes' := fun r => Subtype.ext (funext fun m => funext fun θ => (f.app m).commutes r) }
  naturality n n' α := rfl

private def cofreeUnit (E : SAlg k) : E ⟶ cofree E where
  app n := CommAlgCat.ofHom
    { toFun := fun x => ⟨fun m θ => (E.map θ.op).hom x, fun m m' τ hτ θ => by
        dsimp only
        rw [op_comp, E.map_comp]
        rfl⟩
      map_one' := Subtype.ext (funext fun m => funext fun θ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun m => funext fun θ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun m => funext fun θ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun m => funext fun θ => map_add _ _ _)
      commutes' := fun r => Subtype.ext (funext fun m => funext fun θ => AlgHom.commutes _ r) }
  naturality n n' α := by
    ext x
    refine Subtype.ext (funext fun m => funext fun θ => ?_)
    change (E.map θ.op).hom ((E.map α).hom x) = (E.map (θ ≫ α.unop).op).hom x
    rw [op_comp, E.map_comp]
    rfl

variable {E E' : SAlg k} (f : DegHom E E') (hf : ∀ n, Function.Surjective (f.app n))
include hf

-- A lift over the boundary of a simplex only has to be chosen at the identity operator.
private theorem cofreeMap_rlp : (MorphismProperty.monomorphisms SSet).rlp
    ((underlying k).map (cofreeMap f)) := by
  classical
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  let y : cofreeSub E' ⦋n⦌ := SSet.yonedaEquiv b
  obtain ⟨e, he⟩ := hf n (y.1 n (𝟙 _))
  -- the prescribed value at an operator that is not surjective
  let s {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : ¬ SurjOp θ) : (∂Δ[n] : SSet.{u}).obj (op ⦋m⦌) :=
    ⟨SSet.stdSimplex.objEquiv.symm θ, by
      change ¬ Function.Surjective (SSet.stdSimplex.asOrderHom _)
      rwa [SSet.stdSimplex.coe_asOrderHom_objEquiv_symm]⟩
  let v {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : ¬ SurjOp θ) : cofreeSub E ⦋m⦌ := a.app (op ⦋m⦌) (s θ hθ)
  have v_map {m m' : ℕ} (τ : ⦋m'⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : ¬ SurjOp θ) (hθ' : ¬ SurjOp (τ ≫ θ))
      (l : ℕ) (ρ : ⦋l⦌ ⟶ ⦋m'⦌) : (v (τ ≫ θ) hθ').1 l ρ = (v θ hθ).1 l (ρ ≫ τ) :=
    congrArg (fun x : cofreeSub E ⦋m'⦌ => x.1 l ρ) (a.naturality_apply τ.op (s θ hθ))
  have sj_left {m m' : ℕ} (τ : ⦋m'⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (h : SurjOp (τ ≫ θ)) : SurjOp θ :=
    fun z => (h z).imp' τ.toOrderHom fun _ => id
  let x : cofreeSub E ⦋n⦌ :=
    ⟨fun m θ => if h : SurjOp θ then (E.map θ.op).hom e else (v θ h).1 m (𝟙 _), by
      intro m m' τ hτ θ
      dsimp only
      by_cases h : SurjOp θ
      · rw [dite_eq_left h, dite_eq_left (show SurjOp (τ ≫ θ) from h.comp hτ), op_comp, E.map_comp]
        rfl
      · have h' : ¬ SurjOp (τ ≫ θ) := fun h' => h (sj_left τ θ h')
        have := (v θ h).2 m m' τ hτ (𝟙 _)
        rw [Category.comp_id] at this
        rw [dite_eq_right h, dite_eq_right h', v_map τ θ h h', Category.id_comp]
        exact this⟩
  have x_sj {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (h : SurjOp θ) : x.1 m θ = (E.map θ.op).hom e := dite_eq_left h
  have x_ns {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (h : ¬ SurjOp θ) : x.1 m θ = (v θ h).1 m (𝟙 _) :=
    dite_eq_right h
  refine ⟨⟨⟨SSet.yonedaEquiv.symm x, ?_, ?_⟩⟩⟩
  · ext ⟨m⟩ w
    induction m using SimplexCategory.rec with | _ m =>
    obtain ⟨w, hw⟩ := w
    obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective w
    have hθ : ¬ SurjOp θ := by
      change ¬ Function.Surjective (SSet.stdSimplex.asOrderHom _) at hw
      rwa [SSet.stdSimplex.coe_asOrderHom_objEquiv_symm] at hw
    refine (SSet.yonedaEquiv_symm_app_objEquiv_symm (X := (underlying k).obj (cofree E))
      x θ).trans (Subtype.ext (funext fun l => funext fun ρ => ?_))
    change x.1 l (ρ ≫ θ) = (v θ hθ).1 l ρ
    have hρ : ¬ SurjOp (ρ ≫ θ) := fun h => hθ (sj_left ρ θ h)
    rw [x_ns _ hρ, v_map ρ θ hθ hρ, Category.id_comp]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine Subtype.ext (funext fun m => funext fun θ => ?_)
    change f.app m (x.1 m θ) = y.1 m θ
    by_cases h : SurjOp θ
    · have := y.2 n m θ h (𝟙 _)
      rw [Category.comp_id] at this
      rw [x_sj θ h, f.comm θ h, he, this]
    · rw [x_ns θ h]
      have h₁ := congrArg (fun φ => (φ.app (op ⦋m⦌) (s θ h) : cofreeSub E' ⦋m⦌).1 m (𝟙 _)) sq.w
      have h₂ : (b.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm θ) : cofreeSub E' ⦋m⦌) =
          ((underlying k).obj (cofree E')).map θ.op y := by
        conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply b]
        exact SSet.yonedaEquiv_symm_app_objEquiv_symm (X := (underlying k).obj (cofree E')) y θ
      refine h₁.trans ((congrArg (fun z : cofreeSub E' ⦋m⦌ => z.1 m (𝟙 _)) h₂).trans ?_)
      change y.1 m (𝟙 _ ≫ θ) = _
      rw [Category.id_comp]

-- A cofibrant algebra has a degeneracy-compatible section of each degeneracy-compatible
-- surjection.
private theorem exists_section (hE : IsAlgebraCofibrant E') :
    ∃ s : DegHom E' E, ∀ n x, f.app n (s.app n x) = x := by
  have hr := cofreeMap_rlp f hf
  obtain ⟨g, hg⟩ := hE _ _ (cofreeMap f)
    ⟨MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hr,
      QuasicategoricalModelsWanted.weak_of_rlp hr⟩ (cofreeUnit E')
  let ev (n : ℕ) : cofreeSub E ⦋n⦌ →ₐ[k] E.obj (op ⦋n⦌) :=
    ((Pi.evalAlgHom k (fun θ : ⦋n⦌ ⟶ ⦋n⦌ => E.obj (op ⦋n⦌)) (𝟙 _)).comp
      (Pi.evalAlgHom k (fun m : ℕ => ∀ _ : ⦋m⦌ ⟶ ⦋n⦌, E.obj (op ⦋m⦌)) n)).comp
        (cofreeSub E ⦋n⦌).val
  refine ⟨⟨fun n => (ev n).comp (g.app (op ⦋n⦌)).hom, fun {m n} τ hτ x => ?_⟩, fun n x => ?_⟩
  · have h : ((g.app (op ⦋m⦌)).hom ((E'.map τ.op).hom x) : cofreeSub E ⦋m⦌).1 m (𝟙 _) =
        ((g.app (op ⦋n⦌)).hom x : cofreeSub E ⦋n⦌).1 m (𝟙 _ ≫ τ) :=
      congrArg (fun φ => (φ.hom x : cofreeSub E ⦋m⦌).1 m (𝟙 _)) (g.naturality τ.op)
    have h' := ((g.app (op ⦋n⦌)).hom x : cofreeSub E ⦋n⦌).2 n m τ hτ (𝟙 _)
    rw [Category.comp_id] at h'
    rw [Category.id_comp] at h
    exact h.trans h'
  · refine (congrArg (fun φ => ((φ.app (op ⦋n⦌)).hom x : cofreeSub E' ⦋n⦌).1 n (𝟙 _)) hg).trans ?_
    change (E'.map (𝟙 (op ⦋n⦌))).hom x = x
    rw [E'.map_id]
    rfl

end Sections

/-! ### The free simplicial algebra with trivial faces -/

section Free

variable (G : ℕ → Type u)

-- A generator in simplicial degree `n`: a surjective operator and a label.
private structure Gen (n : SimplexCategory) where
  dim : ℕ
  quot : n ⟶ ⦋dim⦌
  surj : SurjOp quot
  label : G dim

variable {G}

namespace Gen

variable {l m n : SimplexCategory}

-- The pullback of a generator along a surjective operator.
private def pb (θ : m ⟶ n) (hθ : SurjOp θ) (y : Gen G n) : Gen G m :=
  ⟨y.dim, θ ≫ y.quot, y.surj.comp hθ, y.label⟩

open Classical in
-- The pullback along any operator, if it is still surjective.
private def pull (θ : m ⟶ n) (y : Gen G n) : Option (Gen G m) :=
  if h : SurjOp (θ ≫ y.quot) then some ⟨y.dim, θ ≫ y.quot, h, y.label⟩ else none

private theorem pull_eq (θ : m ⟶ n) (hθ : SurjOp θ) (y : Gen G n) : pull θ y = some (pb θ hθ y) :=
  dite_eq_left (show SurjOp (θ ≫ y.quot) from y.surj.comp hθ)

private theorem pull_eq_self (θ : n ⟶ n) (y : Gen G n) (h : θ ≫ y.quot = y.quot) :
    pull θ y = some y := by
  unfold pull
  rw [dite_eq_left (show SurjOp (θ ≫ y.quot) by rw [h]; exact y.surj)]
  simp only [h]

private theorem pull_pull (θ : m ⟶ n) (θ' : l ⟶ m) (y : Gen G n) :
    (pull θ y).bind (pull θ') = pull (θ' ≫ θ) y := by
  unfold pull
  by_cases h : SurjOp (θ ≫ y.quot)
  · rw [dite_eq_left h, Option.bind_some]
    simp only [Category.assoc]
  · have h' : ¬ SurjOp ((θ' ≫ θ) ≫ y.quot) := fun h' => h fun z =>
      (h' z).imp' θ'.toOrderHom fun _ => id
    rw [dite_eq_right h, dite_eq_right h', Option.bind_none]

-- The height of a generator at a vertex.
private def ht (y : Gen G n) (t : Fin (n.len + 1)) : ℕ := (y.quot.toOrderHom t).val

private theorem ht_pb (θ : m ⟶ n) (hθ : SurjOp θ) (y : Gen G n) (t : Fin (m.len + 1)) :
    (pb θ hθ y).ht t = y.ht (θ.toOrderHom t) := rfl

private theorem ht_mono (y : Gen G n) {s t : Fin (n.len + 1)} (h : s ≤ t) : y.ht s ≤ y.ht t :=
  y.quot.toOrderHom.monotone h

private theorem ht_le (y : Gen G n) (t : Fin (n.len + 1)) : y.ht t ≤ y.dim :=
  Nat.lt_succ_iff.mp (y.quot.toOrderHom t).isLt

private theorem ht_zero (y : Gen G n) : y.ht 0 = 0 := by
  obtain ⟨t, h⟩ := y.surj 0
  exact Nat.le_zero.mp ((y.ht_mono (Fin.zero_le t)).trans (congrArg Fin.val h).le)

private theorem ht_last (y : Gen G n) : y.ht (Fin.last _) = y.dim := by
  obtain ⟨t, h⟩ := y.surj (Fin.last _)
  exact le_antisymm (y.ht_le _) ((congrArg Fin.val h).symm.le.trans (y.ht_mono (Fin.le_last t)))

private theorem ext_ht {y y' : Gen G n} (h₁ : y.dim = y'.dim) (h₂ : y.label ≍ y'.label)
    (h₃ : ∀ t, y.ht t = y'.ht t) : y = y' := by
  obtain ⟨p, σ, hσ, g⟩ := y
  obtain ⟨p', σ', hσ', g'⟩ := y'
  obtain rfl : p = p' := h₁
  obtain rfl : g = g' := eq_of_heq h₂
  obtain rfl : σ = σ' := by
    ext t
    exact h₃ t
  rfl

private theorem pb_injective (θ : m ⟶ n) (hθ : SurjOp θ) :
    Function.Injective (pb (G := G) θ hθ) := fun y y' h => by
  refine ext_ht (show (pb θ hθ y).dim = (pb θ hθ y').dim by rw [h]) ?_ fun t => ?_
  · obtain ⟨p, σ, hσ, g⟩ := y
    obtain ⟨p', σ', hσ', g'⟩ := y'
    exact (Gen.mk.inj h).2.2
  · obtain ⟨s, rfl⟩ := hθ t
    rw [← ht_pb θ hθ, ← ht_pb θ hθ, h]

end Gen

variable {l m n : SimplexCategory}

variable (k G) in
private def freeMap (θ : m ⟶ n) : MvPolynomial (Gen G n) k →ₐ[k] MvPolynomial (Gen G m) k :=
  MvPolynomial.aeval fun y => (Gen.pull θ y).elim 0 MvPolynomial.X

private theorem freeMap_X (θ : m ⟶ n) (y : Gen G n) :
    freeMap k G θ (MvPolynomial.X y) = (Gen.pull θ y).elim 0 MvPolynomial.X :=
  MvPolynomial.aeval_X _ _

private theorem freeMap_X_of_surjective (θ : m ⟶ n) (hθ : SurjOp θ) (y : Gen G n) :
    freeMap k G θ (MvPolynomial.X y) = MvPolynomial.X (y.pb θ hθ) := by
  rw [freeMap_X, Gen.pull_eq θ hθ]
  rfl

private theorem freeMap_id (n : SimplexCategory) : freeMap k G (𝟙 n) = AlgHom.id k _ :=
  MvPolynomial.algHom_ext fun y => by
    rw [freeMap_X, Gen.pull_eq_self _ _ (Category.id_comp _)]
    rfl

private theorem freeMap_comp (θ : m ⟶ n) (θ' : l ⟶ m) :
    (freeMap k G θ').comp (freeMap k G θ) = freeMap k G (θ' ≫ θ) :=
  MvPolynomial.algHom_ext fun y => by
    rw [AlgHom.comp_apply, freeMap_X, freeMap_X, ← Gen.pull_pull]
    cases Gen.pull θ y with
    | none => exact map_zero _
    | some y' => exact freeMap_X θ' y'

private theorem freeMap_monomial (θ : m ⟶ n) (hθ : SurjOp θ) (a : Gen G n →₀ ℕ) :
    freeMap k G θ (MvPolynomial.monomial a 1) =
      MvPolynomial.monomial (a.mapDomain (Gen.pb θ hθ)) 1 := by
  have e : freeMap k G θ = MvPolynomial.rename (Gen.pb θ hθ) :=
    MvPolynomial.algHom_ext fun y => by
      rw [freeMap_X_of_surjective θ hθ, MvPolynomial.rename_X]
  rw [e, MvPolynomial.rename_monomial]

variable (k G) in
-- The polynomial algebra on the generators: a generator is sent to zero as soon as its operator is
-- no longer surjective.
private def free : SAlg k where
  obj n := CommAlgCat.of k (MvPolynomial (Gen G n.unop) k)
  map f := CommAlgCat.ofHom (freeMap k G f.unop)
  map_id n := CommAlgCat.hom_ext (freeMap_id n.unop)
  map_comp f g := CommAlgCat.hom_ext (freeMap_comp f.unop g.unop).symm

variable (k G) in
private def dMap (θ : m ⟶ n) :
    (Gen G n →₀ MvPolynomial (Gen G n) k) →ₗ[k] (Gen G m →₀ MvPolynomial (Gen G m) k) :=
  Finsupp.lsum k fun z => (Gen.pull θ z).elim 0 fun z' =>
    (Finsupp.lsingle z' : MvPolynomial (Gen G m) k →ₗ[k] _) ∘ₗ (freeMap k G θ).toLinearMap

private theorem dMap_single (θ : m ⟶ n) (z : Gen G n) (P : MvPolynomial (Gen G n) k) :
    dMap k G θ (Finsupp.single z P) =
      (Gen.pull θ z).elim 0 fun z' => Finsupp.single z' (freeMap k G θ P) := by
  unfold dMap
  rw [Finsupp.lsum_single]
  cases Gen.pull θ z <;> rfl

private theorem dMap_single_of_surjective (θ : m ⟶ n) (hθ : SurjOp θ) (z : Gen G n)
    (P : MvPolynomial (Gen G n) k) : dMap k G θ (Finsupp.single z P) =
      Finsupp.single (z.pb θ hθ) (freeMap k G θ P) := by
  rw [dMap_single, Gen.pull_eq θ hθ]
  rfl

private theorem dMap_id (n : SimplexCategory) : dMap k G (𝟙 n) = LinearMap.id :=
  Finsupp.lhom_ext fun z P => by
    rw [dMap_single, Gen.pull_eq_self _ _ (Category.id_comp _), freeMap_id]
    rfl

private theorem dMap_comp (θ : m ⟶ n) (θ' : l ⟶ m) :
    dMap k G θ' ∘ₗ dMap k G θ = dMap k G (θ' ≫ θ) :=
  Finsupp.lhom_ext fun z P => by
    rw [LinearMap.comp_apply, dMap_single, dMap_single, ← Gen.pull_pull, ← freeMap_comp]
    cases Gen.pull θ z with
    | none => exact map_zero _
    | some z' => exact dMap_single θ' z' _

private theorem dMap_smul (θ : m ⟶ n) (P : MvPolynomial (Gen G n) k)
    (f : Gen G n →₀ MvPolynomial (Gen G n) k) :
    dMap k G θ (P • f) = freeMap k G θ P • dMap k G θ f := by
  induction f using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add f g hf hg => rw [smul_add, map_add, hf, hg, map_add, smul_add]
  | single z Q =>
    rw [Finsupp.smul_single, dMap_single, dMap_single]
    cases Gen.pull θ z with
    | none => exact (smul_zero _).symm
    | some z' =>
      change Finsupp.single z' (freeMap k G θ (P * Q)) = _ • Finsupp.single z' _
      rw [Finsupp.smul_single, map_mul, smul_eq_mul]

private def dSmul (n : SimplexCategory) : MvPolynomial (Gen G n) k →ₗ[k]
    (Gen G n →₀ MvPolynomial (Gen G n) k) →ₗ[k] (Gen G n →₀ MvPolynomial (Gen G n) k) :=
  LinearMap.mk₂ k (fun P f => P • f) add_smul (fun c P f => smul_assoc c P f) smul_add
    (fun c P f => smul_comm P c f)

variable (k G) in
-- The one-forms of the free algebra: the free module on the differentials of the generators.
private def freeD : SimpMod (free k G) where
  V :=
    { obj := fun n => ModuleCat.of k (Gen G n.unop →₀ MvPolynomial (Gen G n.unop) k)
      map := fun f => ModuleCat.ofHom (dMap k G f.unop)
      map_id := fun n => ModuleCat.hom_ext (dMap_id n.unop)
      map_comp := fun f g => ModuleCat.hom_ext (dMap_comp f.unop g.unop).symm }
  smul n := dSmul (k := k) (G := G) n.unop
  one_act n v := one_smul (MvPolynomial (Gen G n.unop) k)
    (show Gen G n.unop →₀ MvPolynomial (Gen G n.unop) k from v)
  mul_act n a b v := mul_smul (show MvPolynomial (Gen G n.unop) k from a)
    (show MvPolynomial (Gen G n.unop) k from b)
    (show Gen G n.unop →₀ MvPolynomial (Gen G n.unop) k from v)
  map_act f a v := dMap_smul f.unop a v

end Free

/-! ### Monomial forms and their cuts -/

section Cuts

variable {G : ℕ → Type u}

-- Monomials, and monomial one-forms `a dz`, in simplicial degree `m`.
private abbrev Monom (G : ℕ → Type u) (m : ℕ) : Type u := Gen G ⦋m⦌ →₀ ℕ

private abbrev FormMon (G : ℕ → Type u) (m : ℕ) : Type u := Monom G m × Gen G ⦋m⦌

variable (k) in
private def monElt {m : ℕ} (a : Monom G m) : (free k G).obj (op ⦋m⦌) :=
  MvPolynomial.monomial a (1 : k)

variable (k) in
private def formElt {m : ℕ} (w : FormMon G m) : (freeD k G).V.obj (op ⦋m⦌) :=
  Finsupp.single w.2 (MvPolynomial.monomial w.1 (1 : k))

private theorem free_hom_ext {m : ℕ} {T : Type u} [AddCommGroup T] [Module k T]
    {F F' : (free k G).obj (op ⦋m⦌) →ₗ[k] T} (h : ∀ a, F (monElt k a) = F' (monElt k a)) :
    F = F' :=
  (MvPolynomial.basisMonomials (Gen G ⦋m⦌) k).ext fun a => by
    rw [MvPolynomial.coe_basisMonomials]
    exact h a

private theorem freeD_hom_ext {m : ℕ} {T : Type u} [AddCommGroup T] [Module k T]
    {F F' : (freeD k G).V.obj (op ⦋m⦌) →ₗ[k] T} (h : ∀ w, F (formElt k w) = F' (formElt k w)) :
    F = F' :=
  Finsupp.lhom_ext' fun z => (MvPolynomial.basisMonomials (Gen G ⦋m⦌) k).ext fun a => by
    rw [MvPolynomial.coe_basisMonomials]
    exact h (a, z)

private def FormMon.pb {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : SurjOp θ) (w : FormMon G n) : FormMon G m :=
  (w.1.mapDomain (Gen.pb θ hθ), w.2.pb θ hθ)

private theorem map_monElt {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : SurjOp θ) (a : Monom G n) :
    ((free k G).map θ.op).hom (monElt k a) = monElt k (a.mapDomain (Gen.pb θ hθ)) :=
  freeMap_monomial θ hθ a

private theorem map_formElt {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : SurjOp θ) (w : FormMon G n) :
    (freeD k G).V.map θ.op (formElt k w) = formElt k (w.pb θ hθ) := by
  refine (dMap_single_of_surjective θ hθ w.2 _).trans ?_
  rw [freeMap_monomial θ hθ]
  rfl

variable {p q : ℕ}

-- The term of a shuffle product given by one shuffle.
private def term (s : Shuffle p q) (a : Monom G p) (w : FormMon G q) : FormMon G (p + q) :=
  (a.mapDomain (Gen.pb (leftProjection s) (left_surjective s)) +
    w.1.mapDomain (Gen.pb (rightProjection s) (right_surjective s)),
      w.2.pb (rightProjection s) (right_surjective s))

private theorem shuffle_monElt_formElt (a : Monom G p) (w : FormMon G q) :
    (freeD k G).pairing.shuffle p q (monElt k a) (formElt k w) =
      ∑ s : Shuffle p q, (-1 : k) ^ inversions s • formElt k (term s a w) := by
  rw [Pairing.shuffle_apply]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  rw [map_formElt _ (right_surjective s)]
  change dSmul _ (((free k G).map (leftProjection s).op).hom (monElt k a)) _ = _
  rw [map_monElt _ (left_surjective s)]
  refine (Finsupp.smul_single (MvPolynomial.monomial _ (1 : k)) _ _).trans ?_
  rw [smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul]
  rfl

private theorem mem_term_left (s : Shuffle p q) (a : Monom G p) (w : FormMon G q) {y : Gen G ⦋p⦌}
    (hy : y ∈ a.support) : y.pb _ (left_surjective s) ∈ (term s a w).1.support := by
  rw [Finsupp.mem_support_iff] at hy ⊢
  rw [term, add_apply, Finsupp.mapDomain_apply_of_injective (Gen.pb_injective _ _)]
  omega

private theorem mem_term_right (s : Shuffle p q) (a : Monom G p) (w : FormMon G q) {y : Gen G ⦋q⦌}
    (hy : y ∈ w.1.support) : y.pb _ (right_surjective s) ∈ (term s a w).1.support := by
  rw [Finsupp.mem_support_iff] at hy ⊢
  rw [term, add_apply, add_comm,
    Finsupp.mapDomain_apply_of_injective (Gen.pb_injective _ _)]
  omega

private theorem mem_mapDomain {m n : ℕ} (f : Gen G ⦋n⦌ → Gen G ⦋m⦌) (a : Monom G n)
    {y : Gen G ⦋m⦌} (hy : y ∈ (a.mapDomain f).support) : ∃ y' ∈ a.support, f y' = y := by
  classical
  exact Finset.mem_image.mp (Finsupp.mapDomain_support hy)

-- A cut: at the vertex `t` each factor has height zero or full height, and the differential has
-- height zero.
private def Cut {m : ℕ} (w : FormMon G m) (t : Fin (m + 1)) : Prop :=
  (∀ y ∈ w.1.support, y.ht t = 0 ∨ y.ht t = y.dim) ∧ w.2.ht t = 0

private theorem cut_zero {m : ℕ} (w : FormMon G m) : Cut w 0 :=
  ⟨fun _ _ => Or.inl (Gen.ht_zero _), w.2.ht_zero⟩

private theorem cut_right (s : Shuffle p q) (a : Monom G p) (w : FormMon G q)
    {t : Fin (p + q + 1)} (h : Cut (term s a w) t) :
    Cut w ((rightProjection s).toOrderHom t) :=
  ⟨fun _ hy => h.1 _ (mem_term_right s a w hy), h.2⟩

-- The shuffle with all left steps first. The corresponding term is a concatenation.
private def front (p q : ℕ) : Shuffle p q :=
  ⟨Finset.univ.filter fun j => j.val < p,
    Fin.card_filter_val_lt.trans (min_eq_right (Nat.le_add_right p q))⟩

private theorem inversions_front (p q : ℕ) : inversions (front p q) = 0 := by
  unfold inversions
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, j⟩ - ⟨h₁, h₂, h₃⟩
  simp only [front, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  have : i.val < j.val := h₃
  omega

private theorem left_front (t : Fin (p + q + 1)) :
    ((leftProjection (front p q)).toOrderHom t).val = min t.val p := by
  have h : (front p q).val.filter (fun j => j.val < t.val) =
      Finset.univ.filter fun j : Fin (p + q) => j.val < min t.val p := by
    ext j
    simp only [front, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [left_val, h, Fin.card_filter_val_lt, min_eq_right (by omega)]

private theorem right_front (t : Fin (p + q + 1)) :
    ((rightProjection (front p q)).toOrderHom t).val = t.val - p := by
  have h := left_add_right (front p q) t
  rw [left_front] at h
  omega

-- A shuffle with no right step before the vertex `p` has all its left steps first.
private theorem eq_front (s : Shuffle p q) (t : Fin (p + q + 1)) (ht : t.val = p)
    (h : ((rightProjection s).toOrderHom t).val = 0) : s = front p q := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_).symm
  · simp only [front, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hs
    rw [right_val, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    exact h (Finset.mem_compl.mpr hs) (by omega)
  · rw [s.property, (front p q).property]

private abbrev joint (p q : ℕ) : Fin (p + q + 1) := ⟨p, by omega⟩

private theorem ht_left_joint (y : Gen G ⦋p⦌) :
    (y.pb _ (left_surjective (front p q))).ht (joint p q) = y.dim := by
  have h : (leftProjection (front p q)).toOrderHom (joint p q) = Fin.last p :=
    Fin.ext ((left_front _).trans (min_self p))
  rw [Gen.ht_pb, h]
  exact y.ht_last

private theorem ht_right_joint (y : Gen G ⦋q⦌) :
    (y.pb _ (right_surjective (front p q))).ht (joint p q) = 0 := by
  have h : (rightProjection (front p q)).toOrderHom (joint p q) = 0 :=
    Fin.ext ((right_front _).trans (Nat.sub_self p))
  rw [Gen.ht_pb, h]
  exact y.ht_zero

private theorem cut_joint (a : Monom G p) (w : FormMon G q) :
    Cut (term (front p q) a w) (joint p q) := by
  classical
  refine ⟨fun y hy => ?_, ht_right_joint w.2⟩
  rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy | hy
  · obtain ⟨y', -, rfl⟩ := mem_mapDomain _ _ hy
    exact Or.inr (ht_left_joint y')
  · obtain ⟨y', -, rfl⟩ := mem_mapDomain _ _ hy
    exact Or.inl (ht_right_joint y')

-- A monomial form with no proper cut and no factor of dimension zero.
private def Uncut (w : FormMon G q) : Prop :=
  (∀ t, Cut w t → t = 0) ∧ ∀ y ∈ w.1.support, y.dim ≠ 0

-- The last cut of a term is at most at the joint, with equality only for the concatenation.
private theorem cut_le (s : Shuffle p q) (a : Monom G p) {w : FormMon G q} (hw : Uncut w)
    {t : Fin (p + q + 1)} (h : Cut (term s a w) t) : t.val ≤ p ∧ (t.val = p → s = front p q) := by
  have h₁ : ((rightProjection s).toOrderHom t).val = 0 :=
    congrArg Fin.val (hw.1 _ (cut_right s a w h))
  have h₂ := left_add_right s t
  have h₃ : ((leftProjection s).toOrderHom t).val < p + 1 := Fin.isLt _
  exact ⟨by omega, fun h => eq_front s t h h₁⟩

private theorem filter_term (a : Monom G p) {w : FormMon G q} (h : ∀ y ∈ w.1.support, y.dim ≠ 0) :
    (term (front p q) a w).1.filter (fun y => y.ht (joint p q) = y.dim) =
      a.mapDomain (Gen.pb (leftProjection (front p q)) (left_surjective _)) := by
  classical
  rw [term, Finsupp.filter_add, (Finsupp.filter_eq_self_iff _ _).mpr,
    (Finsupp.filter_eq_zero_iff _ _).mpr, add_zero]
  · intro y hy
    by_contra h'
    obtain ⟨y', h₁, rfl⟩ := mem_mapDomain _ _ (Finsupp.mem_support_iff.mpr h')
    rw [ht_right_joint] at hy
    exact h y' h₁ hy.symm
  · intro y hy
    obtain ⟨y', -, rfl⟩ := mem_mapDomain _ _ (Finsupp.mem_support_iff.mpr hy)
    exact ht_left_joint y'

private theorem concat_injective {a₁ a₂ : Monom G p} {w₁ w₂ : FormMon G q}
    (h₁ : ∀ y ∈ w₁.1.support, y.dim ≠ 0) (h₂ : ∀ y ∈ w₂.1.support, y.dim ≠ 0)
    (h : term (front p q) a₁ w₁ = term (front p q) a₂ w₂) : a₁ = a₂ ∧ w₁ = w₂ := by
  have e := filter_term a₁ h₁
  rw [h, filter_term a₂ h₂] at e
  obtain rfl := Finsupp.mapDomain_injective (Gen.pb_injective _ _) e
  have hr := Gen.pb_injective (G := G) _ (right_surjective (front p q))
  exact ⟨rfl, Prod.ext (Finsupp.mapDomain_injective hr (add_left_cancel (congrArg Prod.fst h)))
    (hr (congrArg Prod.snd h))⟩

-- A generator that has full height at the joint comes from the left factor.
private theorem exists_left (y : Gen G ⦋p + q⦌) (hy : y.ht (joint p q) = y.dim) :
    ∃ y' : Gen G ⦋p⦌, y'.pb _ (left_surjective (front p q)) = y := by
  let ι : ⦋p⦌ ⟶ ⦋p + q⦌ := SimplexCategory.Hom.mk
    ⟨fun i => ⟨i.val, by have := i.isLt; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
      fun i j h => h⟩
  have big (t : Fin (p + q + 1)) (ht : p ≤ t.val) : y.ht t = y.dim :=
    le_antisymm (y.ht_le t) (hy.symm.le.trans (y.ht_mono (show joint p q ≤ t from ht)))
  have sj : SurjOp (ι ≫ y.quot) := fun i => by
    obtain ⟨t, ht⟩ := y.surj i
    change Fin (p + q + 1) at t
    by_cases h : t.val ≤ p
    · exact ⟨⟨t.val, Nat.lt_succ_of_le h⟩, ht⟩
    · exact ⟨Fin.last p, Fin.ext ((big (joint p q) le_rfl).trans
        ((big t (by omega)).symm.trans (congrArg Fin.val ht)))⟩
  refine ⟨⟨y.dim, ι ≫ y.quot, sj, y.label⟩, Gen.ext_ht rfl HEq.rfl fun t => ?_⟩
  change Fin (p + q + 1) at t
  change y.ht ⟨((leftProjection (front p q)).toOrderHom t).val, _⟩ = y.ht t
  by_cases h : t.val ≤ p
  · exact congrArg y.ht (Fin.ext ((left_front t).trans (min_eq_left h)))
  · rw [big t (by omega), big _ (by rw [left_front]; omega)]

-- A generator that has height zero at the joint comes from the right factor.
private theorem exists_right (y : Gen G ⦋p + q⦌) (hy : y.ht (joint p q) = 0) :
    ∃ y' : Gen G ⦋q⦌, y'.pb _ (right_surjective (front p q)) = y := by
  let ι : ⦋q⦌ ⟶ ⦋p + q⦌ := SimplexCategory.Hom.mk
    ⟨fun i => ⟨p + i.val, by have := i.isLt; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
      fun i j h => Nat.add_le_add_left h p⟩
  have small (t : Fin (p + q + 1)) (ht : t.val ≤ p) : y.ht t = 0 :=
    Nat.le_zero.mp ((y.ht_mono (show t ≤ joint p q from ht)).trans hy.le)
  have sj : SurjOp (ι ≫ y.quot) := fun i => by
    obtain ⟨t, ht⟩ := y.surj i
    change Fin (p + q + 1) at t
    by_cases h : p ≤ t.val
    · refine ⟨⟨t.val - p, by simp only; omega⟩, Eq.trans (congrArg y.quot.toOrderHom ?_) ht⟩
      exact Fin.ext (Nat.add_sub_cancel' h)
    · exact ⟨0, Fin.ext ((small ⟨p + 0, by omega⟩ le_rfl).trans
        ((small t (by omega)).symm.trans (congrArg Fin.val ht)))⟩
  refine ⟨⟨y.dim, ι ≫ y.quot, sj, y.label⟩, Gen.ext_ht rfl HEq.rfl fun t => ?_⟩
  change Fin (p + q + 1) at t
  change y.ht ⟨p + ((rightProjection (front p q)).toOrderHom t).val, _⟩ = y.ht t
  by_cases h : p ≤ t.val
  · exact congrArg y.ht (Fin.ext (by simp only [right_front]; omega))
  · rw [small t (by omega), small _ (by simp only [right_front]; omega)]

-- A monomial form is the concatenation of a monomial and an uncut form at its last cut.
private theorem exists_decomp (w : FormMon G (p + q)) (hc : Cut w (joint p q))
    (hmax : ∀ t, Cut w t → t.val ≤ p) :
    ∃ (a : Monom G p) (w' : FormMon G q), term (front p q) a w' = w ∧ Uncut w' := by
  classical
  let P : Gen G ⦋p + q⦌ → Prop := fun y => y.ht (joint p q) = y.dim
  let l := Gen.pb (G := G) _ (left_surjective (front p q))
  let r := Gen.pb (G := G) _ (right_surjective (front p q))
  have hl : Function.Injective l := Gen.pb_injective _ _
  have hr : Function.Injective r := Gen.pb_injective _ _
  have mem (P : Gen G ⦋p + q⦌ → Prop) [DecidablePred P] (y) (hy : w.1.filter P y ≠ 0) :
      y ∈ w.1.support ∧ P y :=
    Finset.mem_filter.mp (Finsupp.support_filter P w.1 ▸ Finsupp.mem_support_iff.mpr hy)
  have e₁ : (Finsupp.comapDomain l (w.1.filter P) hl.injOn).mapDomain l = w.1.filter P :=
    Finsupp.mapDomain_comapDomain _ hl _ fun y hy => exists_left y
      (mem P y (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hy))).2
  have e₂ : (Finsupp.comapDomain r (w.1.filter fun y => ¬ P y) hr.injOn).mapDomain r =
      w.1.filter fun y => ¬ P y :=
    Finsupp.mapDomain_comapDomain _ hr _ fun y hy => by
      have h := mem (fun y => ¬ P y) y (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hy))
      exact exists_right y ((hc.1 y h.1).resolve_right h.2)
  obtain ⟨z, hz⟩ := exists_right w.2 hc.2
  refine ⟨_, (_, z), Prod.ext ((congrArg₂ (· + ·) e₁ e₂).trans
    (Finsupp.filter_add_filter_not w.1 P)) hz, fun t ht => ?_, fun y hy => ?_⟩
  · let v : Fin (p + q + 1) := ⟨p + t.val, by omega⟩
    have hv : (rightProjection (front p q)).toOrderHom v = t :=
      Fin.ext ((right_front v).trans (Nat.add_sub_cancel_left p t.val))
    have h : p + t.val ≤ p := hmax v ⟨fun y hy => ?_, ?_⟩
    · exact Fin.ext (by simp only [Fin.val_zero]; omega)
    · by_cases hP : P y
      · exact Or.inr (le_antisymm (y.ht_le _) ((show y.ht (joint p q) = y.dim from hP).symm.le.trans
          (y.ht_mono (show joint p q ≤ v from Nat.le_add_right _ _))))
      · obtain ⟨y', rfl⟩ := exists_right y ((hc.1 y hy).resolve_right hP)
        rw [Gen.ht_pb, hv]
        refine ht.1 y' (Finsupp.mem_support_iff.mpr ?_)
        exact (Finsupp.filter_apply_pos (fun y => ¬ P y) w.1 hP).trans_ne
          (Finsupp.mem_support_iff.mp hy)
    · rw [← hz, Gen.ht_pb, hv]
      exact ht.2
  · replace hy := Finsupp.mem_support_iff.mp hy
    change (w.1.filter fun y => ¬ P y) (r y) ≠ 0 at hy
    exact fun h => (mem (fun y => ¬ P y) _ hy).2 ((ht_right_joint y).trans h.symm)

end Cuts

/-! ### The normalized one-forms of the free algebra are graded free -/

section Nondegenerate

variable {G : ℕ → Type u}

-- Each step changes the height of a factor.
private def NondegMon {m : ℕ} (a : Monom G m) : Prop :=
  ∀ i : Fin m, ∃ y ∈ a.support, y.ht i.castSucc ≠ y.ht i.succ

-- Each step changes the height of a factor or of the differential.
private def Nondeg {m : ℕ} (w : FormMon G m) : Prop := ∀ i : Fin m,
  (∃ y ∈ w.1.support, y.ht i.castSucc ≠ y.ht i.succ) ∨ w.2.ht i.castSucc ≠ w.2.ht i.succ

private theorem freeMap_fixed {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋m⦌) (a : Monom G m)
    (h : ∀ y ∈ a.support, θ ≫ y.quot = y.quot) :
    freeMap k G θ (MvPolynomial.monomial a 1) = MvPolynomial.monomial a 1 := by
  unfold freeMap
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, map_one, map_one]
  refine congrArg _ (Finsupp.prod_congr fun y hy => ?_)
  rw [Gen.pull_eq_self θ y (h y hy)]
  rfl

private theorem cls_monElt_eq_zero {m : ℕ} {i : ℤ} (h : i = -(m : ℤ)) (a : Monom G m)
    (hn : ¬ NondegMon a) : cls (umod (free k G)) m i h (monElt k a) = 0 := by
  unfold NondegMon at hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  have e : (umod (free k G)).map (collapse j).op (monElt k a) = monElt k a :=
    freeMap_fixed _ a fun y hy => collapse_comp j _ (Fin.ext (hj y hy))
  rw [← e]
  exact cls_degenerate h _ (collapse_not_mono j) _

private theorem cls_formElt_eq_zero {m : ℕ} {i : ℤ} (h : i = -(m : ℤ)) (w : FormMon G m)
    (hn : ¬ Nondeg w) : cls (freeD k G).V m i h (formElt k w) = 0 := by
  unfold Nondeg at hn
  push Not at hn
  obtain ⟨j, hj, hz⟩ := hn
  have e : (freeD k G).V.map (collapse j).op (formElt k w) = formElt k w := by
    refine (dMap_single (collapse j) w.2 _).trans ?_
    rw [Gen.pull_eq_self _ _ (collapse_comp j _ (Fin.ext hz)),
      freeMap_fixed _ w.1 fun y hy => collapse_comp j _ (Fin.ext (hj y hy))]
    rfl
  rw [← e]
  exact cls_degenerate h _ (collapse_not_mono j) _

private theorem not_nondegMon_of_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : SurjOp θ) (hm : ¬ Mono θ)
    (a : Monom G n) : ¬ NondegMon (a.mapDomain (Gen.pb θ hθ)) := fun h => by
  obtain ⟨i, hi⟩ := exists_collapse θ hm
  obtain ⟨y, hy, hy'⟩ := h i
  obtain ⟨y', -, rfl⟩ := mem_mapDomain _ _ hy
  exact hy' (by rw [Gen.ht_pb, Gen.ht_pb, hi])

private theorem not_nondeg_of_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : SurjOp θ) (hm : ¬ Mono θ)
    (w : FormMon G n) : ¬ Nondeg (w.pb θ hθ) := fun h => by
  obtain ⟨i, hi⟩ := exists_collapse θ hm
  rcases h i with ⟨y, hy, hy'⟩ | hz
  · obtain ⟨y', -, rfl⟩ := mem_mapDomain _ _ hy
    exact hy' (by rw [Gen.ht_pb, Gen.ht_pb, hi])
  · exact hz (congrArg (fun t => (w.2.quot.toOrderHom t).val) hi)

private theorem nondeg_concat {p q : ℕ} {a : Monom G p} {w : FormMon G q} (h : NondegMon a)
    (h' : Nondeg w) : Nondeg (term (front p q) a w) := by
  intro i
  have hi : i.val < p + q := i.isLt
  by_cases hp : i.val < p
  · obtain ⟨y, hy, hy'⟩ := h ⟨i.val, hp⟩
    refine Or.inl ⟨_, mem_term_left _ a w hy, ?_⟩
    have e₁ : (leftProjection (front p q)).toOrderHom i.castSucc = (⟨i.val, hp⟩ : Fin p).castSucc :=
      Fin.ext (by rw [left_front]; simp only [Fin.val_castSucc]; omega)
    have e₂ : (leftProjection (front p q)).toOrderHom i.succ = (⟨i.val, hp⟩ : Fin p).succ :=
      Fin.ext (by rw [left_front]; simp only [Fin.val_succ]; omega)
    rw [Gen.ht_pb, Gen.ht_pb, e₁, e₂]
    exact hy'
  · let j : Fin q := ⟨i.val - p, by omega⟩
    have e₁ : (rightProjection (front p q)).toOrderHom i.castSucc = j.castSucc :=
      Fin.ext (by rw [right_front]; simp only [j, Fin.val_castSucc])
    have e₂ : (rightProjection (front p q)).toOrderHom i.succ = j.succ :=
      Fin.ext (by rw [right_front]; simp only [j, Fin.val_succ]; omega)
    rcases h' j with ⟨y, hy, hy'⟩ | hz
    · refine Or.inl ⟨_, mem_term_right _ a w hy, ?_⟩
      rwa [Gen.ht_pb, Gen.ht_pb, e₁, e₂]
    · refine Or.inr ?_
      unfold term
      rwa [Gen.ht_pb, Gen.ht_pb, e₁, e₂]

end Nondegenerate

section Coefficients

variable {G : ℕ → Type u}

private abbrev MonIdx (G : ℕ → Type u) : Type u := Σ m : ℕ, Monom G m

private abbrev FormIdx (G : ℕ → Type u) : Type u := Σ m : ℕ, FormMon G m

open Classical in
-- The coefficient of a monomial.
private def monCoeff (t : MonIdx G) (m : ℕ) : (free k G).obj (op ⦋m⦌) →ₗ[k] k :=
  (MvPolynomial.basisMonomials (Gen G ⦋m⦌) k).constr k
    fun a => if (⟨m, a⟩ : MonIdx G) = t then (1 : k) else 0

open Classical in
-- The coefficient of a monomial form.
private def formCoeff (t : FormIdx G) (m : ℕ) : (freeD k G).V.obj (op ⦋m⦌) →ₗ[k] k :=
  Finsupp.lsum k fun z => (MvPolynomial.basisMonomials (Gen G ⦋m⦌) k).constr k
    fun a => if (⟨m, (a, z)⟩ : FormIdx G) = t then (1 : k) else 0

open Classical in
private theorem monCoeff_monElt (t : MonIdx G) {m : ℕ} (a : Monom G m) :
    monCoeff t m (monElt k a) = if (⟨m, a⟩ : MonIdx G) = t then 1 else 0 := by
  have h := Module.Basis.constr_basis (MvPolynomial.basisMonomials (Gen G ⦋m⦌) k) k
    (fun a => if (⟨m, a⟩ : MonIdx G) = t then (1 : k) else 0) a
  rwa [MvPolynomial.coe_basisMonomials] at h

open Classical in
private theorem formCoeff_formElt (t : FormIdx G) {m : ℕ} (w : FormMon G m) :
    formCoeff t m (formElt k w) = if (⟨m, w⟩ : FormIdx G) = t then 1 else 0 := by
  refine (Finsupp.lsum_single (S := k) _ w.2 _).trans ?_
  have h := Module.Basis.constr_basis (MvPolynomial.basisMonomials (Gen G ⦋m⦌) k) k
    (fun a => if (⟨m, (a, w.2)⟩ : FormIdx G) = t then (1 : k) else 0) w.1
  rwa [MvPolynomial.coe_basisMonomials] at h

private theorem monCoeff_degenerate (t : MonIdx G) (ht : NondegMon t.2) {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : SurjOp θ) (hm : ¬ Mono θ) (y : (umod (free k G)).obj (op ⦋n⦌)) :
    monCoeff t m ((umod (free k G)).map θ.op y) = 0 := by
  classical
  have e : monCoeff t m ∘ₗ ((umod (free k G)).map θ.op).hom = 0 := free_hom_ext fun a => by
    change monCoeff t m (((free k G).map θ.op).hom (monElt k a)) = 0
    rw [map_monElt θ hθ, monCoeff_monElt, ite_eq_right]
    rintro rfl
    exact not_nondegMon_of_map θ hθ hm a ht
  exact congrArg (fun φ => φ y) e

private theorem formCoeff_degenerate (t : FormIdx G) (ht : Nondeg t.2) {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : SurjOp θ) (hm : ¬ Mono θ) (y : (freeD k G).V.obj (op ⦋n⦌)) :
    formCoeff t m ((freeD k G).V.map θ.op y) = 0 := by
  classical
  have e : formCoeff t m ∘ₗ ((freeD k G).V.map θ.op).hom = 0 := freeD_hom_ext fun w => by
    change formCoeff t m ((freeD k G).V.map θ.op (formElt k w)) = 0
    rw [map_formElt θ hθ, formCoeff_formElt, ite_eq_right]
    rintro rfl
    exact not_nondeg_of_map θ hθ hm w ht
  exact congrArg (fun φ => φ y) e

variable (N : ShuffleAlgebraFunctor k)

-- The coefficient functionals on normalized classes.
private def algCoeff (t : MonIdx G) (n : ℤ) : (N.functor.obj (free k G)).X.X n →ₗ[k] k :=
  if h : n ≤ 0 then monCoeff t (-n).toNat ∘ₗ algElt N (free k G) (-n).toNat n (by omega) else 0

private def clsCoeff (t : FormIdx G) (n : ℤ) : (normalizeModule (freeD k G).V).X n →ₗ[k] k :=
  if h : n ≤ 0 then formCoeff t (-n).toNat ∘ₗ elt (freeD k G).V (-n).toNat n (by omega) else 0

variable {N}

private theorem algCoeff_algCls (t : MonIdx G) (ht : NondegMon t.2) {m : ℕ} {n : ℤ}
    (h : n = -(m : ℤ)) (x : (free k G).obj (op ⦋m⦌)) :
    algCoeff N t n (algCls N _ m n h x) = monCoeff t m x := by
  have key (m' : ℕ) (h' : n = -(m' : ℤ)) :
      (monCoeff t m' ∘ₗ algElt N (free k G) m' n h') (algCls N _ m n h x) = monCoeff t m x := by
    obtain rfl : m' = m := by omega
    rw [LinearMap.comp_apply, algElt_algCls]
    exact factor (V := umod (free k G)) h (monCoeff t m') (monCoeff_degenerate t ht) x
  unfold algCoeff
  rw [dite_eq_left (by omega : n ≤ 0)]
  exact key _ _

private theorem clsCoeff_cls (t : FormIdx G) (ht : Nondeg t.2) {m : ℕ} {n : ℤ} (h : n = -(m : ℤ))
    (v : (freeD k G).V.obj (op ⦋m⦌)) : clsCoeff t n (cls _ m n h v) = formCoeff t m v := by
  have key (m' : ℕ) (h' : n = -(m' : ℤ)) :
      (formCoeff t m' ∘ₗ elt (freeD k G).V m' n h') (cls _ m n h v) = formCoeff t m v := by
    obtain rfl : m' = m := by omega
    exact factor h (formCoeff t m') (formCoeff_degenerate t ht) v
  unfold clsCoeff
  rw [dite_eq_left (by omega : n ≤ 0)]
  exact key _ _

-- The coefficients of nondegenerate monomials detect the elements of the shuffle algebra.
private theorem eq_zero_of_algCoeff {n : ℤ} (r : (N.functor.obj (free k G)).X.X n)
    (hr : ∀ t : MonIdx G, NondegMon t.2 → algCoeff N t n r = 0) : r = 0 := by
  classical
  rcases algCls_cases r with rfl | ⟨m, h, x, rfl⟩
  · rfl
  change MvPolynomial (Gen G ⦋m⦌) k at x
  have hx := MvPolynomial.support_sum_monomial_coeff x
  rw [← hx, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  have e : MvPolynomial.monomial a (x.coeff a) =
      x.coeff a • (monElt k a : MvPolynomial (Gen G ⦋m⦌) k) := by
    unfold monElt
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e]
  refine (map_smul (algCls N (free k G) m n h) _ _).trans ?_
  by_cases ha : NondegMon a
  · have hc : monCoeff ⟨m, a⟩ m = MvPolynomial.lcoeff k a := free_hom_ext fun b => by
      rw [monCoeff_monElt]
      refine Eq.trans ?_ (MvPolynomial.coeff_monomial a b (1 : k)).symm
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      simp [eq_comm]
    have := hr ⟨m, a⟩ ha
    rw [algCoeff_algCls _ ha, hc] at this
    rw [show x.coeff a = 0 from this, zero_smul]
  · exact (congrArg _ (congrArg ((shIso N (free k G)).inv.f n)
      (cls_monElt_eq_zero h a ha))).trans ((congrArg _ (map_zero _)).trans (smul_zero _))

end Coefficients

section Basis

variable {G : ℕ → Type u}

-- The graded basis: the nondegenerate uncut monomial forms.
private def BasisIdx (G : ℕ → Type u) : Type u := {w : FormIdx G // Uncut w.2 ∧ Nondeg w.2}

private def basisDeg (w : BasisIdx G) : ℤ := -(w.1.1 : ℤ)

private def basisElt (w : BasisIdx G) : (normalizeModule (freeD k G).V).X (basisDeg w) :=
  cls _ w.1.1 (basisDeg w) rfl (formElt k w.1.2)

-- A term equal to a concatenation is that concatenation, if its right factor is not shorter.
private theorem eq_of_term_eq_concat {p q p' q' : ℕ} (a : Monom G p) {w : FormMon G q}
    (a' : Monom G p') {w' : FormMon G q'} (hw : Uncut w) (hw' : Uncut w') (hq : q ≤ q')
    (s : Shuffle p' q')
    (h : (⟨p' + q', term s a' w'⟩ : FormIdx G) = ⟨p + q, term (front p q) a w⟩) :
    s = front p' q' ∧ (⟨p', a'⟩ : MonIdx G) = ⟨p, a⟩ ∧ (⟨q', w'⟩ : FormIdx G) = ⟨q, w⟩ := by
  have hc : ∃ t : Fin ((⟨p' + q', term s a' w'⟩ : FormIdx G).1 + 1), t.val = p ∧
      Cut (⟨p' + q', term s a' w'⟩ : FormIdx G).2 t := by
    rw [h]
    exact ⟨joint p q, rfl, cut_joint a w⟩
  obtain ⟨t, ht, hc⟩ := hc
  obtain ⟨h₁, h₂⟩ := cut_le s a' hw' hc
  have h₃ : p' + q' = p + q := congrArg Sigma.fst h
  obtain rfl : p = p' := by omega
  obtain rfl : q = q' := by omega
  obtain rfl := h₂ ht
  obtain ⟨rfl, rfl⟩ := concat_injective hw'.2 hw.2 (eq_of_heq (Sigma.mk.inj h).2)
  exact ⟨rfl, rfl, rfl⟩

variable (N : ShuffleAlgebraFunctor k)

private def concat (t : MonIdx G) (w : BasisIdx G) : FormIdx G :=
  ⟨t.1 + w.1.1, term (front _ _) t.2 w.1.2⟩

open Classical in
-- The coefficient of a concatenation in a multiple of a basis element that is not shorter.
private theorem clsCoeff_act (t : MonIdx G) (ht : NondegMon t.2) (w w' : BasisIdx G)
    (hq : w.1.1 ≤ w'.1.1) (n : ℤ) (r : (N.functor.obj (free k G)).X.X (n - basisDeg w')) :
    clsCoeff (concat t w) n (((freeD k G).action N).act (by omega) r (basisElt w')) =
      if w' = w then algCoeff N t _ r else 0 := by
  have hnd : Nondeg (concat t w).2 := nondeg_concat ht w.2.2
  rcases algCls_cases r with rfl | ⟨p, h, x, rfl⟩
  · simp only [map_zero, LinearMap.zero_apply, ite_self]
  have h₁ : n = -((p + w'.1.1 : ℕ) : ℤ) := by
    unfold basisDeg at h
    push_cast
    omega
  refine (congrArg (clsCoeff (concat t w) n) ((freeD k G).action_cls N h
    (show basisDeg w' = -(w'.1.1 : ℤ) from rfl) h₁ (sub_add_cancel n _) x _)).trans ?_
  rw [clsCoeff_cls _ hnd, algCoeff_algCls t ht]
  let F : (free k G).obj (op ⦋p⦌) →ₗ[k] k := if w' = w then monCoeff t p else 0
  have hF : F x = if w' = w then monCoeff t p x else 0 := by
    unfold F
    split_ifs <;> rfl
  rw [← hF]
  suffices h : formCoeff (concat t w) (p + w'.1.1) ∘ₗ
      ((freeD k G).pairing.shuffle p w'.1.1).flip (formElt k w'.1.2) = F from
    congrArg (fun φ => φ x) h
  refine free_hom_ext fun a => ?_
  change formCoeff (concat t w) (p + w'.1.1) ((freeD k G).pairing.shuffle p w'.1.1 _ _) = _
  rw [shuffle_monElt_formElt, map_sum]
  simp only [map_smul, formCoeff_formElt]
  have key (s) (h : (⟨p + w'.1.1, term s a w'.1.2⟩ : FormIdx G) = concat t w) :
      s = front p w'.1.1 ∧ (⟨p, a⟩ : MonIdx G) = t ∧ w' = w := by
    obtain ⟨h₁, h₂, h₃⟩ := eq_of_term_eq_concat t.2 a w.2.1 w'.2.1 hq s h
    exact ⟨h₁, h₂, Subtype.ext h₃⟩
  by_cases hh : (⟨p, a⟩ : MonIdx G) = t ∧ w' = w
  · obtain ⟨rfl, rfl⟩ := hh
    rw [Finset.sum_eq_single (front p w'.1.1)]
    · rw [inversions_front, pow_zero, one_smul, ite_eq_left (by rfl)]
      unfold F
      rw [ite_eq_left rfl, monCoeff_monElt, ite_eq_left rfl]
    · intro s _ hs
      rw [ite_eq_right fun h => hs (key s h).1, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · have hz : F (monElt k a) = 0 := by
      unfold F
      split_ifs with h
      · rw [monCoeff_monElt, ite_eq_right fun h' => hh ⟨h', h⟩]
      · rfl
    rw [hz]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [ite_eq_right fun h => hh (key s h).2, smul_zero]

variable [DecidableEq (BasisIdx G)]

private abbrev basisComb (n : ℤ) :
    DirectSum (BasisIdx G) (fun w => (N.functor.obj (free k G)).X.X (n - basisDeg w)) →ₗ[k]
      (normalizeModule (freeD k G).V).X n :=
  comb ((freeD k G).action N) basisDeg basisElt n

variable {N}

-- Compare the coefficients of the concatenations, by induction on the length of the basis element.
private theorem basisComb_injective (n : ℤ) : Function.Injective (basisComb (G := G) N n) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  have key (q : ℕ) (w : BasisIdx G) (hw : w.1.1 = q) : f w = 0 := by
    induction q using Nat.strong_induction_on generalizing w with
    | _ q ih =>
      refine eq_zero_of_algCoeff _ fun t ht => ?_
      by_cases hw0 : f w = 0
      · rw [hw0, map_zero]
      have h₀ : clsCoeff (concat t w) n (basisComb N n f) = 0 := by rw [hf, map_zero]
      have e (w') : basisComb N n (DirectSum.of _ w' (f w')) =
          ((freeD k G).action N).act (by omega) (f w') (basisElt w') :=
        comb_lof ((freeD k G).action N) basisDeg basisElt n w' (f w')
      rw [← DirectSum.sum_support_of f, map_sum, map_sum, Finset.sum_eq_single w] at h₀
      · rwa [e, clsCoeff_act N t ht w w le_rfl n, ite_eq_left rfl] at h₀
      · intro w' hw' hne
        have hle : w.1.1 ≤ w'.1.1 := by
          by_contra hlt
          exact (DFinsupp.mem_support_toFun _ _).mp hw' (ih _ (by omega) w' rfl)
        rw [e, clsCoeff_act N t ht w w' hle n, ite_eq_right hne]
      · exact fun h => absurd ((DFinsupp.mem_support_toFun _ _).mpr hw0) h
  exact DFinsupp.ext fun w => key _ w rfl

-- Generate the monomial forms, by induction on their last cut.
private theorem basisComb_surjective (n : ℤ) : Function.Surjective (basisComb (G := G) N n) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro v -
  rcases cls_cases v with rfl | ⟨m, h, x, rfl⟩
  · exact Submodule.zero_mem _
  let Q := LinearMap.range (basisComb (G := G) N n)
  have key (c : ℕ) (w : FormMon G m) (hc : ∀ t, Cut w t → t.val ≤ c) :
      cls (freeD k G).V m n h (formElt k w) ∈ Q := by
    induction c using Nat.strong_induction_on generalizing w with
    | _ c ih =>
      obtain ⟨t, ht, hmax⟩ := (Finset.univ.filter (Cut w)).exists_maximal ⟨0, by simp [cut_zero w]⟩
      replace ht : Cut w t := (Finset.mem_filter.mp ht).2
      obtain ⟨p, hp⟩ : ∃ p : ℕ, t.val = p := ⟨_, rfl⟩
      obtain ⟨q, rfl⟩ : ∃ q, m = p + q := ⟨m - p, by omega⟩
      obtain rfl : t = joint p q := Fin.ext hp
      obtain ⟨a, w', rfl, hw'⟩ := exists_decomp w ht fun t ht' => by
        by_contra hlt
        have hle : joint p q ≤ t := show p ≤ t.val by omega
        exact hlt (hmax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩) hle)
      have hq : n - -(q : ℤ) = -(p : ℤ) := by
        push_cast at h
        omega
      have e := (freeD k G).action_cls N (p := p) (q := q) (l := -(q : ℤ)) hq rfl h
        (sub_add_cancel n _) (monElt k a) (formElt k w')
      rw [shuffle_monElt_formElt, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (front p q)),
        map_smul, inversions_front, pow_zero, one_smul] at e
      rw [eq_sub_of_add_eq e.symm]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun s hs => ?_)
      · by_cases hnd : Nondeg w'
        · exact ⟨DirectSum.lof k _ _ ⟨⟨q, w'⟩, hw', hnd⟩ (algCls N (free k G) p _ hq (monElt k a)),
            comb_lof ((freeD k G).action N) basisDeg basisElt n _ _⟩
        · rw [cls_formElt_eq_zero rfl w' hnd, map_zero]
          exact Submodule.zero_mem _
      · rw [map_smul]
        refine Submodule.smul_mem _ _ ?_
        have hlt (t) (ht : Cut (term s a w') t) : t.val < p :=
          lt_of_le_of_ne (cut_le s a hw' ht).1 fun h =>
            Finset.ne_of_mem_erase hs ((cut_le s a hw' ht).2 h)
        have hp0 := hlt 0 (cut_zero _)
        have hpc : p ≤ c := hc _ ht
        exact ih (p - 1) (by omega) _ fun t ht => Nat.le_sub_one_of_lt (hlt t ht)
  have hz : Q.mkQ ∘ₗ cls (freeD k G).V m n h = 0 := freeD_hom_ext fun w =>
    (Submodule.Quotient.mk_eq_zero Q).mpr (key m w fun t _ => Nat.lt_succ_iff.mp t.isLt)
  exact (Submodule.Quotient.mk_eq_zero Q).mp (congrArg (fun φ => φ x) hz)

end Basis

/-! ### Transfer along degeneracy-compatible maps -/

section Transfer

-- Degreewise linear maps commuting with degeneracies.
private structure DegLin (V V' : SimplicialObject (ModuleCat.{u} k)) where
  app : ∀ n : ℕ, V.obj (op ⦋n⦌) →ₗ[k] V'.obj (op ⦋n⦌)
  comm : ∀ {m n : ℕ} (τ : ⦋m⦌ ⟶ ⦋n⦌), SurjOp τ → ∀ x : V.obj (op ⦋n⦌),
    app m (V.map τ.op x) = V'.map τ.op (app n x)

section Linear

variable {V V' : SimplicialObject (ModuleCat.{u} k)} (g : DegLin V V')

-- The induced map on normalized classes. It does not commute with the differentials.
private def DegLin.onCls (i : ℤ) : (normalizeModule V).X i →ₗ[k] (normalizeModule V').X i :=
  if h : i ≤ 0 then cls V' (-i).toNat i (by omega) ∘ₗ g.app _ ∘ₗ elt V (-i).toNat i (by omega)
  else 0

private theorem DegLin.onCls_cls {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (x : V.obj (op ⦋p⦌)) :
    g.onCls i (cls V p i h x) = cls V' p i h (g.app p x) := by
  have key (p' : ℕ) (h' : i = -(p' : ℤ)) : (cls V' p' i h' ∘ₗ g.app p' ∘ₗ elt V p' i h')
      (cls V p i h x) = cls V' p i h (g.app p x) := by
    obtain rfl : p' = p := by omega
    refine factor h (cls V' p' i h' ∘ₗ g.app p') (fun θ hθ hm y => ?_) x
    rw [LinearMap.comp_apply, g.comm θ hθ]
    exact cls_degenerate h θ hm _
  unfold DegLin.onCls
  rw [dite_eq_left (by omega : i ≤ 0)]
  exact key _ _

private theorem DegLin.onCls_onCls (g' : DegLin V' V) (h : ∀ n x, g'.app n (g.app n x) = x)
    {i : ℤ} (a : (normalizeModule V).X i) : g'.onCls i (g.onCls i a) = a := by
  rcases cls_cases a with rfl | ⟨p, hp, x, rfl⟩
  · rw [map_zero, map_zero]
  · rw [g.onCls_cls, g'.onCls_cls, h]

private theorem shuffle_compat {U W U' W' : SimplicialObject (ModuleCat.{u} k)}
    (β : Pairing U V W) (β' : Pairing U' V' W') (f : DegLin U U') (h : DegLin W W')
    (H : ∀ n x y, h.app n (β.β _ x y) = β'.β _ (f.app n x) (g.app n y)) (p q : ℕ)
    (x : U.obj (op ⦋p⦌)) (y : V.obj (op ⦋q⦌)) :
    h.app (p + q) (β.shuffle p q x y) = β'.shuffle p q (f.app p x) (g.app q y) := by
  rw [Pairing.shuffle_apply, Pairing.shuffle_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, H, f.comm _ (left_surjective s), g.comm _ (right_surjective s)]

end Linear

variable {N : ShuffleAlgebraFunctor k} {E E' : SAlg k} (f : DegHom E E')

private def DegHom.lin : DegLin (umod E) (umod E') where
  app n := (f.app n).toLinearMap
  comm τ hτ x := f.comm τ hτ x

variable (N) in
-- The induced map of shuffle algebras. It does not commute with the differentials.
private def DegHom.onAlg (i : ℤ) : (N.functor.obj E).X.X i →ₗ[k] (N.functor.obj E').X.X i :=
  ((shIso N E').inv.f i).hom ∘ₗ f.lin.onCls i ∘ₗ ((shIso N E).hom.f i).hom

private theorem DegHom.onAlg_algCls {p : ℕ} {i : ℤ} (h : i = -(p : ℤ)) (x : E.obj (op ⦋p⦌)) :
    f.onAlg N i (algCls N E p i h x) = algCls N E' p i h (f.app p x) :=
  congrArg ((shIso N E').inv.f i) ((congrArg (f.lin.onCls i) (inv_hom_apply _ _ _)).trans
    (f.lin.onCls_cls h x))

private theorem DegHom.onAlg_mul {i j l : ℤ} (h : i + j = l) (a : (N.functor.obj E).X.X i)
    (b : (N.functor.obj E).X.X j) :
    f.onAlg N l (algMul _ h a b) = algMul _ h (f.onAlg N i a) (f.onAlg N j b) := by
  rcases algCls_cases a with rfl | ⟨p, hp, x, rfl⟩
  · simp only [map_zero, LinearMap.zero_apply]
  rcases algCls_cases b with rfl | ⟨q, hq, y, rfl⟩
  · simp only [map_zero]
  have hl : l = -((p + q : ℕ) : ℤ) := by push_cast; omega
  rw [algMul_algCls hp hq hl, f.onAlg_algCls, f.onAlg_algCls, f.onAlg_algCls,
    algMul_algCls hp hq hl]
  exact congrArg _ (shuffle_compat f.lin (mulPairing E) (mulPairing E') f.lin f.lin
    (fun n x y => map_mul (f.app n) (show E.obj _ from x) (show E.obj _ from y)) p q x y)

private theorem DegHom.onAlg_onAlg (f' : DegHom E' E) (h : ∀ n x, f'.app n (f.app n x) = x)
    {i : ℤ} (a : (N.functor.obj E).X.X i) : f'.onAlg N i (f.onAlg N i a) = a := by
  rcases algCls_cases a with rfl | ⟨p, hp, x, rfl⟩
  · rw [map_zero, map_zero]
  · rw [f.onAlg_algCls, f'.onAlg_algCls, h]

private theorem onCls_act {M : SimpMod E} {M' : SimpMod E'} (g : DegLin M.V M'.V)
    (H : ∀ n x y, g.app n (M.smul _ x y) = M'.smul _ (f.app n x) (g.app n y)) {i j l : ℤ}
    (h : i + j = l) (a : (N.functor.obj E).X.X i) (v : (normalizeModule M.V).X j) :
    g.onCls l ((M.action N).act h a v) = (M'.action N).act h (f.onAlg N i a) (g.onCls j v) := by
  rcases algCls_cases a with rfl | ⟨p, hp, x, rfl⟩
  · simp only [map_zero, LinearMap.zero_apply]
  rcases cls_cases v with rfl | ⟨q, hq, y, rfl⟩
  · simp only [map_zero]
  have hl : l = -((p + q : ℕ) : ℤ) := by push_cast; omega
  rw [M.action_cls N hp hq hl, g.onCls_cls, g.onCls_cls, f.onAlg_algCls,
    M'.action_cls N hp hq hl]
  exact congrArg _ (shuffle_compat g M.pairing M'.pairing f.lin g H p q x y)

variable {G : ℕ → Type u} {B : SAlg k} (M : SimpMod B) (s : DegHom B (free k G))
  (π : DegHom (free k G) B) (s' : DegLin M.V (freeD k G).V) (π' : DegLin (freeD k G).V M.V)

private theorem comb_transfer [DecidableEq (BasisIdx G)]
    (hπ' : ∀ n x y, π'.app n ((freeD k G).smul _ x y) = M.smul _ (π.app n x) (π'.app n y)) (n : ℤ)
    (f : DirectSum (BasisIdx G) (fun w => (N.functor.obj (free k G)).X.X (n - basisDeg w))) :
    comb (actOf (M.action N).toModule) basisDeg (fun w => π'.onCls _ (basisElt w)) n
      (DirectSum.lmap (fun w => π.onAlg N (n - basisDeg w)) f) = π'.onCls n (basisComb N n f) := by
  induction f using directSum_induction with
  | zero => simp only [map_zero]
  | lof w b =>
    rw [DirectSum.lmap_lof, comb_lof, actOf_toModule, ← onCls_act π π' hπ']
    exact congrArg (π'.onCls n) (comb_lof _ basisDeg basisElt n w b).symm
  | add f g hf hg => simp only [map_add, hf, hg]

variable (N) in
-- The dual basis of a semilinear retract of the one-forms of the free algebra.
private def dualBasis (hπ : ∀ n x, π.app n (s.app n x) = x)
    (hs' : ∀ n x y, s'.app n (M.smul _ x y) = (freeD k G).smul _ (s.app n x) (s'.app n y))
    (hπ' : ∀ n x y, π'.app n ((freeD k G).smul _ x y) = M.smul _ (π.app n x) (π'.app n y))
    (h : ∀ n x, π'.app n (s'.app n x) = x) :
    DualBasis (N.functor.obj B) (M.action N).toModule :=
  letI : DecidableEq (BasisIdx G) := Classical.decEq _
  let e (n : ℤ) := LinearEquiv.ofBijective (basisComb N n)
    ⟨basisComb_injective n, basisComb_surjective n⟩
  { W := BasisIdx G
    deg := basisDeg
    deg_nonpos := fun w => by unfold basisDeg; omega
    x := fun w => π'.onCls _ (basisElt w)
    c := fun n => DirectSum.lmap (fun w => π.onAlg N (n - basisDeg w)) ∘ₗ
      (e n).symm.toLinearMap ∘ₗ s'.onCls n
    c_act := fun {p q n} h a v w => by
      let F : ∀ w : BasisIdx G, (N.functor.obj (free k G)).X.X (q - basisDeg w) →ₗ[k]
        (N.functor.obj (free k G)).X.X (n - basisDeg w) := fun w =>
          algMul (N.functor.obj (free k G)) (by omega) (s.onAlg N p a)
      have h₁ : (e n).symm (s'.onCls n ((actOf (M.action N).toModule).act h a v)) =
          DirectSum.lmap F ((e q).symm (s'.onCls q v)) := by
        apply (e n).injective
        rw [LinearEquiv.apply_symm_apply, actOf_toModule, onCls_act s s' hs']
        refine Eq.trans ?_ (comb_act _ basisDeg basisElt h (s.onAlg N p a)
          ((e q).symm (s'.onCls q v)) _ fun w => DirectSum.lmap_apply _ _ _).symm
        exact congrArg _ ((e q).apply_symm_apply (s'.onCls q v)).symm
      change π.onAlg N _ ((e n).symm
          (s'.onCls n ((actOf (M.action N).toModule).act h a v)) w) =
        algMul _ _ a (π.onAlg N _ ((e q).symm (s'.onCls q v) w))
      rw [h₁, DirectSum.lmap_apply]
      change π.onAlg N _ (algMul _ _ (s.onAlg N p a) _) = _
      rw [DegHom.onAlg_mul, DegHom.onAlg_onAlg s π hπ]
    sum := fun n v => by
      refine (comb_transfer M π π' hπ' n _).trans ?_
      refine (congrArg (π'.onCls n) ((e n).apply_symm_apply (s'.onCls n v))).trans ?_
      exact s'.onCls_onCls π' h v }

end Transfer

/-! ### Kähler one-forms -/

section Kaehler

variable {S : Type u} [CommRing S] [Algebra k S]

private theorem kaehler_induction {P : Ω[S⁄k] → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (gen : ∀ b c : S, P (b • KaehlerDifferential.D k S c)) (x : Ω[S⁄k]) : P x := by
  have h (b : S) : P (b • x) := by
    have hx : x ∈ Submodule.span S (Set.range (KaehlerDifferential.D k S)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hx using Submodule.span_induction generalizing b with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact gen b c
    | zero =>
      rw [smul_zero]
      exact zero
    | add x y _ _ hx hy =>
      rw [smul_add]
      exact add _ _ (hx b) (hy b)
    | smul a x _ hx =>
      rw [smul_smul]
      exact hx _
  simpa only [one_smul] using h 1

-- A derivation composed with an algebra map factors through the Kähler differentials.
private theorem exists_lift_comp {S' V : Type u} [CommRing S'] [Algebra k S'] [AddCommGroup V]
    [Module k V] [Module S' V] [IsScalarTower k S' V] (φ : S →ₐ[k] S') (d : Derivation k S' V) :
    ∃ F : Ω[S⁄k] →ₗ[k] V, ∀ b c, F (b • KaehlerDifferential.D k S c) = φ b • d (φ c) := by
  let _ : Module S V := Module.compHom V φ.toRingHom
  have hs (b : S) (v : V) : b • v = φ b • v := rfl
  have : IsScalarTower k S V := ⟨fun r b v => by rw [hs, hs, map_smul, smul_assoc]⟩
  let d' : Derivation k S V :=
    { toLinearMap := d.toLinearMap ∘ₗ φ.toLinearMap
      map_one_eq_zero' := (congrArg d (map_one φ)).trans d.map_one_eq_zero
      leibniz' := fun a b => (congrArg d (map_mul φ a b)).trans (d.leibniz _ _) }
  refine ⟨d'.liftKaehlerDifferential.restrictScalars k, fun b c => ?_⟩
  change d'.liftKaehlerDifferential (b • KaehlerDifferential.D k S c) = _
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

end Kaehler

section Universal

variable {G : ℕ → Type u}

variable (k G) in
private def polyD (n : SimplexCategory) :
    Derivation k (MvPolynomial (Gen G n) k) (Gen G n →₀ MvPolynomial (Gen G n) k) :=
  MvPolynomial.mkDerivation k fun y => Finsupp.single y 1

private theorem polyD_X (n : SimplexCategory) (y : Gen G n) :
    polyD k G n (MvPolynomial.X y) = Finsupp.single y 1 :=
  MvPolynomial.mkDerivation_X _ _ _

private theorem dMap_polyD {m n : SimplexCategory} (τ : m ⟶ n) (hτ : SurjOp τ)
    (P : MvPolynomial (Gen G n) k) :
    dMap k G τ (polyD k G n P) = polyD k G m (freeMap k G τ P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero, AlgHom.commutes,
      Derivation.map_algebraMap]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P y hP =>
    rw [Derivation.leibniz, map_add, dMap_smul, dMap_smul, hP, map_mul, Derivation.leibniz,
      polyD_X, dMap_single_of_surjective τ hτ, map_one, freeMap_X_of_surjective τ hτ, polyD_X]

end Universal

section Forms

variable {B : SAlg k} (F : SimplicialDRModel B)

private def toOmega (n : SimplexCategoryᵒᵖ) : (F.forms 1).obj n ≃ₗ[k] Ω[B.obj n⁄k] :=
  (F.termIso 1 n).toLinearEquiv.trans
    ((exteriorPower.oneEquiv (B.obj n) (Ω[B.obj n⁄k])).restrictScalars k)

private theorem toOmega_symm_apply (n : SimplexCategoryᵒᵖ) (b c : B.obj n) :
    (toOmega F n).symm (b • KaehlerDifferential.D k (B.obj n) c) =
      (F.termIso 1 n).inv (formGenerator B 1 n ![b, c]) := by
  rw [LinearEquiv.symm_apply_eq]
  change _ = exteriorPower.oneEquiv (B.obj n) _ ((F.termIso 1 n).hom ((F.termIso 1 n).inv _))
  rw [Iso.inv_hom_id_apply]
  unfold formGenerator
  change _ = exteriorPower.oneEquiv (B.obj n) (Ω[B.obj n⁄k]) (b • _)
  rw [map_smul, exteriorPower.oneEquiv_ιMulti]
  rfl

private theorem toOmega_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (b c : B.obj n) :
    toOmega F m ((F.forms 1).map f ((toOmega F n).symm
      (b • KaehlerDifferential.D k (B.obj n) c))) =
        (B.map f).hom b • KaehlerDifferential.D k (B.obj m) ((B.map f).hom c) := by
  rw [← LinearEquiv.eq_symm_apply, toOmega_symm_apply, toOmega_symm_apply]
  have e : (fun i => B.map f (![b, c] i)) = ![(B.map f).hom b, (B.map f).hom c] := by
    funext i
    fin_cases i <;> rfl
  have h := congrArg (F.termIso 1 m).inv (F.map_generator 1 n m f ![b, c])
  rw [e] at h
  exact (Iso.hom_inv_id_apply (F.termIso 1 m) _).symm.trans h

private def formMod : SimpMod B where
  V := F.forms 1
  smul n := LinearMap.mk₂ k (fun b v => (toOmega F n).symm (b • toOmega F n v))
    (fun a b v => by rw [add_smul, map_add])
    (fun c b v => by rw [smul_assoc, LinearEquiv.map_smul])
    (fun b v w => by rw [map_add, smul_add, map_add])
    (fun c b v => by rw [LinearEquiv.map_smul, smul_comm b c, LinearEquiv.map_smul])
  one_act n v := by
    change (toOmega F n).symm ((1 : B.obj n) • toOmega F n v) = v
    rw [one_smul, LinearEquiv.symm_apply_apply]
  mul_act n a b v := by
    change (toOmega F n).symm ((a * b) • toOmega F n v) =
      (toOmega F n).symm (a • toOmega F n ((toOmega F n).symm (b • toOmega F n v)))
    rw [LinearEquiv.apply_symm_apply, mul_smul]
  map_act {n m} f a v := by
    change (F.forms 1).map f ((toOmega F n).symm (a • toOmega F n v)) =
      (toOmega F m).symm ((B.map f).hom a • toOmega F m ((F.forms 1).map f v))
    rw [LinearEquiv.eq_symm_apply]
    obtain ⟨x, rfl⟩ := (toOmega F n).symm.surjective v
    rw [LinearEquiv.apply_symm_apply]
    induction x using kaehler_induction with
    | zero => simp only [smul_zero, map_zero]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | gen b c => rw [smul_smul, toOmega_map, toOmega_map, map_mul, mul_smul]

private theorem formMod_smul (n : SimplexCategoryᵒᵖ) (b : B.obj n) (x : Ω[B.obj n⁄k]) :
    (formMod F).smul n b ((toOmega F n).symm x) = (toOmega F n).symm (b • x) :=
  congrArg (fun y => (toOmega F n).symm (b • y)) ((toOmega F n).apply_symm_apply x)

variable (B) in
private abbrev Label (p : ℕ) : Type u := B.obj (op ⦋p⦌)

variable (B) in
-- The free algebra on the simplices of `B` covers `B`, compatibly with degeneracies.
private def cover : DegHom (free k (Label B)) B where
  app n := MvPolynomial.aeval fun y : Gen (Label B) ⦋n⦌ => (B.map y.quot.op).hom y.label
  comm {m n} τ hτ x := by
    have e : (MvPolynomial.aeval fun y : Gen (Label B) ⦋m⦌ => (B.map y.quot.op).hom y.label).comp
        (freeMap k (Label B) τ) = (B.map τ.op).hom.comp
          (MvPolynomial.aeval fun y : Gen (Label B) ⦋n⦌ => (B.map y.quot.op).hom y.label) :=
      MvPolynomial.algHom_ext fun y => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, freeMap_X_of_surjective τ hτ,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        change (B.map (τ ≫ y.quot).op).hom y.label = _
        rw [op_comp, B.map_comp]
        rfl
    exact congrArg (fun φ => φ x) e

private theorem cover_X (n : ℕ) (y : Gen (Label B) ⦋n⦌) :
    (cover B).app n (MvPolynomial.X y) = (B.map y.quot.op).hom y.label :=
  MvPolynomial.aeval_X _ _

private theorem cover_surjective (n : ℕ) : Function.Surjective ((cover B).app n) := fun b =>
  ⟨MvPolynomial.X ⟨n, 𝟙 _, fun x => ⟨x, rfl⟩, b⟩, by
    rw [cover_X]
    change (B.map (𝟙 (op ⦋n⦌))).hom b = b
    rw [B.map_id]
    rfl⟩

private def coverD (n : ℕ) : (Gen (Label B) ⦋n⦌ →₀ MvPolynomial (Gen (Label B) ⦋n⦌) k) →ₗ[k]
    (F.forms 1).obj (op ⦋n⦌) :=
  Finsupp.lsum k fun y => (toOmega F _).symm.toLinearMap ∘ₗ
    ((LinearMap.toSpanSingleton (B.obj (op ⦋n⦌)) _ (KaehlerDifferential.D k (B.obj (op ⦋n⦌))
      ((cover B).app n (MvPolynomial.X y)))).restrictScalars k) ∘ₗ ((cover B).app n).toLinearMap

private theorem coverD_single (n : ℕ) (y : Gen (Label B) ⦋n⦌)
    (P : MvPolynomial (Gen (Label B) ⦋n⦌) k) :
    coverD F n (Finsupp.single y P) = (toOmega F _).symm ((cover B).app n P •
      KaehlerDifferential.D k (B.obj (op ⦋n⦌)) ((cover B).app n (MvPolynomial.X y))) := by
  unfold coverD
  rw [Finsupp.lsum_single]
  rfl

private theorem coverD_smul (n : ℕ) (P : MvPolynomial (Gen (Label B) ⦋n⦌) k)
    (v : Gen (Label B) ⦋n⦌ →₀ MvPolynomial (Gen (Label B) ⦋n⦌) k) :
    coverD F n (P • v) = (formMod F).smul _ ((cover B).app n P) (coverD F n v) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, map_zero]
  | add f g hf hg => rw [smul_add, map_add, hf, hg, map_add, map_add]
  | single y Q =>
    rw [Finsupp.smul_single, coverD_single, coverD_single, formMod_smul, smul_smul]
    exact congrArg (fun b => (toOmega F _).symm (b • _)) (map_mul ((cover B).app n) P Q)

private theorem coverD_polyD (n : ℕ) (P : MvPolynomial (Gen (Label B) ⦋n⦌) k) :
    coverD F n (polyD k (Label B) ⦋n⦌ P) =
      (toOmega F _).symm (KaehlerDifferential.D k (B.obj (op ⦋n⦌)) ((cover B).app n P)) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have e : (cover B).app n (MvPolynomial.C r) = algebraMap k _ r := ((cover B).app n).commutes r
    rw [e, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero, map_zero]
  | add P Q hP hQ =>
    have e : (cover B).app n (P + Q) = (cover B).app n P + (cover B).app n Q :=
      map_add ((cover B).app n) P Q
    rw [map_add, map_add, hP, hQ, e, map_add, map_add]
  | mul_X P y hP =>
    have e : (cover B).app n (P * MvPolynomial.X y) =
      (cover B).app n P * (cover B).app n (MvPolynomial.X y) := map_mul ((cover B).app n) P _
    have e₁ : (cover B).app n (1 : MvPolynomial (Gen (Label B) ⦋n⦌) k) = 1 :=
      map_one ((cover B).app n)
    rw [Derivation.leibniz, map_add, coverD_smul, coverD_smul, hP, e, Derivation.leibniz, polyD_X,
      coverD_single, formMod_smul, formMod_smul, map_add, e₁, one_smul]

private def coverLin : DegLin (freeD k (Label B)).V (F.forms 1) where
  app n := coverD F n
  comm {m n} τ hτ x := by
    have e : coverD F m ∘ₗ dMap k (Label B) τ = ((F.forms 1).map τ.op).hom ∘ₗ coverD F n := by
      refine Finsupp.lhom_ext fun y P => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, dMap_single_of_surjective τ hτ,
        coverD_single, coverD_single]
      have h := (cover B).comm τ hτ (MvPolynomial.X y)
      rw [show ((free k (Label B)).map τ.op).hom (MvPolynomial.X y) =
        MvPolynomial.X (y.pb τ hτ) from freeMap_X_of_surjective τ hτ y] at h
      rw [LinearEquiv.symm_apply_eq, h]
      refine Eq.trans ?_ (toOmega_map F τ.op _ _).symm
      exact congrArg (· • _) ((cover B).comm τ hτ P)
    exact congrArg (fun φ => φ x) e

-- A section of the covering induces a section of the covering of one-forms.
private theorem exists_formSection (s : DegHom B (free k (Label B)))
    (hs : ∀ n x, (cover B).app n (s.app n x) = x) :
    ∃ s' : DegLin (F.forms 1) (freeD k (Label B)).V,
      (∀ n x y, s'.app n ((formMod F).smul _ x y) =
        (freeD k (Label B)).smul _ (s.app n x) (s'.app n y)) ∧
      ∀ n x, coverD F n (s'.app n x) = x := by
  let σ (n : ℕ) : B.obj (op ⦋n⦌) →ₐ[k] MvPolynomial (Gen (Label B) ⦋n⦌) k := s.app n
  have σ_map {m n : ℕ} (τ : ⦋m⦌ ⟶ ⦋n⦌) (hτ : SurjOp τ) (b : B.obj (op ⦋n⦌)) :
      σ m ((B.map τ.op).hom b) = freeMap k (Label B) τ (σ n b) := s.comm τ hτ b
  choose T hT using fun n => exists_lift_comp (σ n) (polyD k (Label B) ⦋n⦌)
  let s' : DegLin (F.forms 1) (freeD k (Label B)).V :=
    { app := fun n => T n ∘ₗ (toOmega F _).toLinearMap
      comm := fun {m n} τ hτ x => by
        obtain ⟨x, rfl⟩ := (toOmega F _).symm.surjective x
        induction x using kaehler_induction with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | gen b c =>
          change T m (toOmega F _ ((F.forms 1).map τ.op _)) =
            dMap k (Label B) τ (T n (toOmega F _ ((toOmega F _).symm _)))
          rw [toOmega_map, hT, LinearEquiv.apply_symm_apply, hT, dMap_smul, dMap_polyD τ hτ,
            σ_map τ hτ, σ_map τ hτ] }
  have hs' (n : ℕ) (b c : B.obj (op ⦋n⦌)) : s'.app n ((toOmega F _).symm
      (b • KaehlerDifferential.D k (B.obj (op ⦋n⦌)) c)) =
        σ n b • polyD k (Label B) ⦋n⦌ (σ n c) :=
    (congrArg (T n) ((toOmega F _).apply_symm_apply _)).trans (hT n b c)
  refine ⟨s', fun n b v => ?_, fun n v => ?_⟩
  · obtain ⟨x, rfl⟩ := (toOmega F _).symm.surjective v
    rw [formMod_smul]
    induction x using kaehler_induction with
    | zero => simp only [smul_zero, map_zero]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | gen c d =>
      have e := hs' n (b * c) d
      rw [map_mul, mul_smul (σ n b), ← hs' n c d] at e
      rw [smul_smul]
      exact e
  · obtain ⟨x, rfl⟩ := (toOmega F _).symm.surjective v
    induction x using kaehler_induction with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | gen b c =>
      refine (congrArg (coverD F n) (hs' n b c)).trans ?_
      have h (b : B.obj (op ⦋n⦌)) : (cover B).app n (σ n b) = b := hs n b
      rw [coverD_smul, coverD_polyD, formMod_smul, h, h]

-- The normalized one-forms of a cofibrant simplicial algebra form a cofibrant DG module.
private theorem isCofibrantModule_forms (N : ShuffleAlgebraFunctor k) (hB : IsAlgebraCofibrant B) :
    IsCofibrantModule ((formMod F).action N).toModule := by
  obtain ⟨s, hs⟩ := exists_section (cover B) cover_surjective hB
  obtain ⟨s', h, h'⟩ := exists_formSection F s hs
  exact (dualBasis N (formMod F) s (cover B) s' (coverLin F) hs h
    (coverD_smul F) h').isCofibrantModule fun p hp a => algebra_pos hp a

private theorem termIso_formMod_smul (n : SimplexCategoryᵒᵖ) (b : B.obj n)
    (v : (F.forms 1).obj n) : (F.termIso 1 n).hom ((formMod F).smul n b v) =
      (b • (show ⋀[B.obj n]^1 (Ω[B.obj n⁄k]) from (F.termIso 1 n).hom v) :
        ⋀[B.obj n]^1 (Ω[B.obj n⁄k])) := by
  apply (exteriorPower.oneEquiv (B.obj n) (Ω[B.obj n⁄k])).injective
  rw [map_smul]
  exact (toOmega F n).apply_symm_apply (b • toOmega F n v)

end Forms

set_option linter.style.longLine false in
/-- Construct the actual QA cotangent module with its fixed native Moore coefficients and scalar shuffle. -/
@[nolint unusedArguments] -- `Algebra ℚ k` belongs to the statement; see the module docstring.
public def resolved_native_cotangent_forms (k : Type u) [CommRing k] [Algebra ℚ k]
    (Q : AlgebraReplacementFunctor k) (N : ShuffleAlgebraFunctor k)
    (D : AffineDRSystem Q) (A : SAlg k) : ResolvedCotangentModule N D A where
  module := ⟨((formMod (D.forms A)).action N).toModule,
    isCofibrantModule_forms (D.forms A) N (Q.cofibrant A)⟩
  value := Iso.refl _
  action p q a z := by
    have h := (formMod (D.forms A)).elt_action N (p := p) (q := q) (i := -(p : ℤ))
      (l := -(q : ℤ)) (n := -((p + q : ℕ) : ℤ)) rfl rfl rfl (by push_cast; omega) a z
    rw [← actOf_toModule, Pairing.shuffle_apply] at h
    refine (congrArg ((D.forms A).termIso 1 (op ⦋p + q⦌)).hom h).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
    refine congrArg _ ((termIso_formMod_smul (D.forms A) _ _ _).trans (congrArg _ ?_))
    unfold formPull formCoefficient
    rw [Iso.hom_inv_id_apply]
    rfl

end WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
