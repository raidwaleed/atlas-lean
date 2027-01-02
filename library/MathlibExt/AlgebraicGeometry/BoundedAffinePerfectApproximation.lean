/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperComplexFamilySources
import MathlibExt.Algebra.Category.ModuleCat.TensorTruncation
import MathlibExt.Algebra.Homology.CyclicModuleHomology
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Flat.Stability

/-!
# Finite covers for a bounded affine presentation

Resolve a bounded, relatively flat presentation one degree at a time. At each degree
compare the cycles still to be covered with those of a strict perfect approximation.
The comparison is an isomorphism modulo incoming boundaries. Its source is finite
projective by splitting, even when the coefficient ring is not coherent.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

noncomputable section

namespace MathlibExt.AlgebraicGeometry.ProperComplexFamilySources

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A B : CommRingCat.{u}} {α : A ⟶ B}
  {Q K : CochainComplex (ModuleCat.{u} B) ℤ}

/-- Restriction along a flat ring map takes projective modules to flat modules. -/
public lemma flat_restrict_of_projective (h : RingHom.Flat α.hom) (X : ModuleCat.{u} B)
    [Module.Projective B X] : Module.Flat A ((ModuleCat.restrictScalars α.hom).obj X) := by
  let := α.hom.toAlgebra
  have : Module.Flat A B := h
  let : Module A X := Module.compHom X α.hom
  have : IsScalarTower A B X := ⟨fun a b x => mul_smul (α.hom a) b x⟩
  exact Module.Flat.trans A B X

private lemma approximation (h : IsPseudoCoherentComplex B K) (i : ℤ) :
    ∃ (P : StrictPerfectComplex B) (t : P.complex ⟶ K), ∀ j, i ≤ j → QuasiIsoAt t j := by
  obtain ⟨P, a, ha⟩ := h i
  have : P.complex.IsStrictlyLE P.upper := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun j hj => P.outside j (.inr hj)
  have : ∀ j, Projective (P.complex.X j) := fun j => by
    have := P.projective j
    infer_instance
  have := CochainComplex.isKProjective_of_projective P.complex P.upper
  let F := HomotopyCategory.quotient (ModuleCat.{u} B) (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso (ModuleCat.{u} B)
  obtain ⟨v, hv⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P.complex
    (F.obj K)).surjective (e.hom.app P.complex ≫ a ≫ e.inv.app K)
  obtain ⟨t, rfl⟩ := F.map_surjective v
  have ht : DerivedCategory.Q.map t = a := by
    rw [← cancel_epi (e.hom.app P.complex), ← e.hom.naturality, Functor.comp_map]
    rw [hv, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  refine ⟨P, t, fun j hj => (quasiIsoAt_iff_isIso_homologyMap t j).mpr ?_⟩
  apply (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ j) t).mp
  rw [Functor.comp_map, ht]
  exact ha j hj

private lemma onCycles (t : Q ⟶ K) {i j : ℤ} (hj : j + 1 = i) :
    QuasiIsoAt t i ↔
      (∀ q, Q.d i (i + 1) q = 0 → ∀ k, t.f i q = K.d j i k → ∃ x, Q.d j i x = q) ∧
      (∀ k, K.d i (i + 1) k = 0 → ∃ q x, Q.d i (i + 1) q = 0 ∧
        t.f i q + K.d j i x = k) := by
  have hp : (ComplexShape.up ℤ).prev i = j := ComplexShape.prev_eq' _ hj
  have hn : (ComplexShape.up ℤ).next i = i + 1 := ComplexShape.next_eq' _ rfl
  have eq (q : Q.cycles i) (k : K.cycles i) :
      K.homologyπ i k = homologyMap t i (Q.homologyπ i q) ↔
        ∃ x, K.d j i x = K.iCycles i k - t.f i (Q.iCycles i q) := by
    rw [moduleCat_homologyMap_homologyπ, K.moduleCat_homologyπ_eq_iff hp,
      moduleCat_iCycles_cyclesMap_apply]
  have zero (q : Q.cycles i) : Q.homologyπ i q = 0 ↔ ∃ x, Q.d j i x = Q.iCycles i q := by
    rw [← map_zero (Q.homologyπ i).hom, Q.moduleCat_homologyπ_eq_iff hp, map_zero, sub_zero]
  have image (q : Q.cycles i) : homologyMap t i (Q.homologyπ i q) = 0 ↔
      ∃ k, t.f i (Q.iCycles i q) = K.d j i k := by
    rw [moduleCat_homologyMap_homologyπ, ← map_zero (K.homologyπ i).hom,
      K.moduleCat_homologyπ_eq_iff hp, map_zero, sub_zero, moduleCat_iCycles_cyclesMap_apply]
    exact exists_congr fun _ => eq_comm
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro q hq k hk
      let z := Q.moduleCatCyclesMk q _ hn hq
      have hz : Q.iCycles i z = q := Q.iCycles_moduleCatCyclesMk ..
      rw [← hz] at hk ⊢
      exact (zero z).mp (hinj (((image z).mpr ⟨k, hk⟩).trans (map_zero _).symm))
    · intro k hk
      let z := K.moduleCatCyclesMk k _ hn hk
      obtain ⟨y, hy⟩ := hsurj (K.homologyπ i z)
      obtain ⟨q, rfl⟩ := Q.moduleCat_homologyπ_surjective i y
      obtain ⟨x, hx⟩ := (eq q z).mp hy.symm
      refine ⟨_, x, Q.moduleCat_d_iCycles_apply i _ q, ?_⟩
      rw [hx, add_sub_cancel, show K.iCycles i z = k from K.iCycles_moduleCatCyclesMk ..]
  · rintro ⟨hi, hs⟩
    constructor
    · apply (injective_iff_map_eq_zero (homologyMap t i).hom).mpr
      intro y hy
      obtain ⟨q, rfl⟩ := Q.moduleCat_homologyπ_surjective i y
      obtain ⟨k, hk⟩ := (image q).mp hy
      exact (zero q).mpr (hi _ (Q.moduleCat_d_iCycles_apply i _ q) k hk)
    · intro y
      obtain ⟨k, rfl⟩ := K.moduleCat_homologyπ_surjective i y
      obtain ⟨q, x, hq, hx⟩ := hs _ (K.moduleCat_d_iCycles_apply i _ k)
      let z := Q.moduleCatCyclesMk q _ hn hq
      refine ⟨_, ((eq z k).mpr ⟨x, ?_⟩).symm⟩
      rw [show Q.iCycles i z = q from Q.iCycles_moduleCatCyclesMk ..]
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hx)

private lemma splitKernel {X Y : Type u} [AddCommGroup X] [Module B X]
    [AddCommGroup Y] [Module B Y] [Module.Finite B X] [Module.Projective B X]
    [Module.Projective B Y] (f : X →ₗ[B] Y) (hf : Function.Surjective f) :
    Module.Finite B (LinearMap.ker f) ∧ Module.Projective B (LinearMap.ker f) := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  have h (y : Y) : f (g y) = y := DFunLike.congr_fun hg y
  let p := (LinearMap.id - g ∘ₗ f).codRestrict (LinearMap.ker f) (fun x => by
    change f (x - g (f x)) = 0
    rw [map_sub, h, sub_self])
  have hs (x : LinearMap.ker f) : p x = x := by
    apply Subtype.ext
    change (x : X) - g (f x) = x
    rw [LinearMap.mem_ker.mp x.2, map_zero, sub_zero]
  exact ⟨Module.Finite.of_surjective p fun x => ⟨x, hs x⟩,
    Module.Projective.of_split (LinearMap.ker f).subtype p (LinearMap.ext hs)⟩

private lemma topCycles (P : StrictPerfectComplex B) (t : P.complex ⟶ K)
    (i : ℤ) (h : ∀ j, i < j → IsZero (K.X j)) (ht : ∀ j, i ≤ j → QuasiIsoAt t j) :
    Module.Finite B (LinearMap.ker (P.complex.d i (i + 1)).hom) ∧
      Module.Projective B (LinearMap.ker (P.complex.d i (i + 1)).hom) := by
  by_cases hi : P.upper < i
  · have := ModuleCat.isZero_iff_subsingleton.mp (P.outside i (.inr hi))
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨_, hproj⟩ := topCycles P t (i + 1) (fun j hj => h j (by omega))
    (fun j hj => ht j (by omega))
  let g := (P.complex.d (i + 1) (i + 1 + 1)).hom
  let f := (P.complex.d i (i + 1)).hom.codRestrict (LinearMap.ker g)
    (fun x => P.complex.d_comp_d_apply _ _ _ x)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, hx⟩ := ((onCycles t (i := i + 1) (j := i) rfl).mp
      (ht _ (by omega))).1 z z.2 0 (by
        have := ModuleCat.isZero_iff_subsingleton.mp (h (i + 1) (by omega))
        exact Subsingleton.elim _ _)
    exact ⟨x, Subtype.ext hx⟩
  have := P.finite i
  have := P.projective i
  have he : LinearMap.ker f = LinearMap.ker (P.complex.d i (i + 1)).hom := by
    ext x
    exact ⟨fun h => congrArg Subtype.val (LinearMap.mem_ker.mp h),
      fun h => LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp h))⟩
  rw [← he]
  exact splitKernel (B := B) f hf
termination_by (P.upper + 1 - i).toNat

-- A boundary map with the same kernel as the incoming differential. Allow all
-- source degrees to keep the recursion free of transports between equal indices.
private structure Boundary (K : CochainComplex (ModuleCat.{u} B) ℤ) (i : ℤ) where
  Z : ModuleCat.{u} B
  b : ∀ j, K.X j →ₗ[B] Z
  ker : ∀ j x, b j x = 0 ↔ K.d j i x = 0

variable {i : ℤ}

-- Modulo the incoming maps, r is bijective. W models the cycles to be covered
-- when the target is replaced by the strict perfect approximation Q.
private structure Comparison (S : Boundary K i) (t : Q ⟶ K) where
  W : ModuleCat.{u} B
  finite : Module.Finite B W
  proj : Module.Projective B W
  a : ∀ j, Q.X j →ₗ[B] W
  ker : ∀ j x, a j x = 0 ↔ Q.d j i x = 0
  r : W →ₗ[B] S.Z
  comm : ∀ j x, r (a j x) = S.b j (t.f j x)
  inj : ∀ j, j + 1 = i → ∀ w k, r w = S.b j k → ∃ q, a j q = w
  surj : ∀ j, j + 1 = i → Function.Surjective (r.coprod (S.b j))

private def Boundary.Good (S : Boundary K i) : Prop :=
  ∀ (P : StrictPerfectComplex B) (t : P.complex ⟶ K),
    (∀ j, i ≤ j → QuasiIsoAt t j) → Nonempty (Comparison S t)

private def topBoundary (K : CochainComplex (ModuleCat.{u} B) ℤ) (i : ℤ) : Boundary K i where
  Z := K.X i
  b j := (K.d j i).hom
  ker _ _ := Iff.rfl

private lemma topGood (h : ∀ j, i ≤ j → IsZero (K.X j)) : (topBoundary K i).Good := by
  intro P t ht
  have hz := ModuleCat.isZero_iff_subsingleton.mp (h i le_rfl)
  obtain ⟨hfin, hproj⟩ := topCycles P t i (fun j hj => h j hj.le) ht
  let W := LinearMap.ker (P.complex.d i (i + 1)).hom
  refine ⟨⟨ModuleCat.of B W, hfin, hproj,
    fun j => (P.complex.d j i).hom.codRestrict W (fun x => P.complex.d_comp_d_apply _ _ _ x),
    fun j x => ?_, 0, fun j x => ?_, ?_, ?_⟩⟩
  · exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · exact hz.elim _ _
  · intro j hj w k _
    obtain ⟨q, hq⟩ := ((onCycles t hj).mp (ht i le_rfl)).1 w w.2 k (hz.elim _ _)
    exact ⟨q, Subtype.ext hq⟩
  · exact fun _ _ z => ⟨0, hz.elim _ _⟩

section Pullback

variable {X Y Z : ModuleCat.{u} B} (f : X →ₗ[B] Z) (g : Y →ₗ[B] Z)

private abbrev pairs := LinearMap.ker (f.coprod (-g))

private lemma mem_pairs (x : X) (y : Y) : (x, y) ∈ pairs f g ↔ f x = g y := by
  change f x + -g y = 0 ↔ _
  rw [← sub_eq_add_neg, sub_eq_zero]

private lemma pair_eq (z : pairs f g) : f z.val.1 = g z.val.2 :=
  (mem_pairs f g _ _).mp z.property

private def toPairs {L : Type u} [AddCommGroup L] [Module B L] (l : L →ₗ[B] X)
    (m : L →ₗ[B] Y) (h : ∀ x, f (l x) = g (m x)) : L →ₗ[B] pairs f g :=
  (l.prod m).codRestrict _ fun x => (mem_pairs f g _ _).mpr (h x)

end Pullback

private def Boundary.step (S : Boundary K (i + 1)) {Y : ModuleCat.{u} B} (c : Y →ₗ[B] S.Z) :
    Boundary K i where
  Z := ModuleCat.of B (pairs (S.b i) c)
  b j := toPairs (S.b i) c (K.d j i).hom 0 (fun x => by
    rw [LinearMap.zero_apply, map_zero, S.ker]
    exact K.d_comp_d_apply _ _ _ x)
  ker j x := ⟨fun h => congrArg (fun z => z.val.1) h, fun h => Subtype.ext (Prod.ext h rfl)⟩

private lemma stepComparison {S : Boundary K (i + 1)} {Y : ModuleCat.{u} B}
    [Module.Projective B Y] [Module.Finite B Y] (c : Y →ₗ[B] S.Z) (hc : Function.Surjective c)
    {t : Q ⟶ K} (C : Comparison S t) [Module.Projective B (Q.X i)] [Module.Finite B (Q.X i)]
    (ht : QuasiIsoAt t i) : Nonempty (Comparison (S.step c) t) := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property _ c (C.surj i rfl)
  let f := LinearMap.fst B _ _ ∘ₗ l
  let h := LinearMap.snd B _ _ ∘ₗ l
  have lift (p : Y) : C.r (f p) + S.b i (h p) = c p := DFunLike.congr_fun hl p
  -- The next comparison module is the kernel of a split surjection onto W.
  have onto : Function.Surjective ((C.a i).coprod (-f)) := by
    intro w
    obtain ⟨p, hp⟩ := hc (C.r w)
    obtain ⟨q, hq⟩ := C.inj i rfl (w - f p) (h p) (by
      rw [map_sub, ← hp, ← lift, add_sub_cancel_left])
    refine ⟨(q, -p), ?_⟩
    change C.a i q + -f (-p) = w
    rw [hq, map_neg, neg_neg, sub_add_cancel]
  have := C.proj
  obtain ⟨hfin, hproj⟩ := splitKernel (B := B) _ onto
  let W := pairs (C.a i) f
  let a (j : ℤ) := toPairs (C.a i) f (Q.d j i).hom 0 (fun x => by
    rw [LinearMap.zero_apply, map_zero, C.ker]
    exact Q.d_comp_d_apply _ _ _ x)
  let snd := LinearMap.snd B _ _ ∘ₗ W.subtype
  let fst := LinearMap.fst B _ _ ∘ₗ W.subtype
  let r := toPairs (S.b i) c ((t.f i).hom ∘ₗ fst + h ∘ₗ snd) snd (fun z => by
    change S.b i (t.f i z.val.1 + h z.val.2) = c z.val.2
    rw [map_add, ← C.comm, pair_eq (C.a i) f z, lift])
  refine ⟨⟨ModuleCat.of B W, hfin, hproj, a, ?_, r, ?_, ?_, ?_⟩⟩
  · exact fun j x => ⟨fun h => congrArg (fun z => z.val.1) h,
      fun h => Subtype.ext (Prod.ext h rfl)⟩
  · intro j x
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change t.f i (Q.d j i x) + h 0 = K.d j i (t.f j x)
    rw [map_zero, add_zero, t.comm_apply]
  · intro j hj w k hw
    obtain ⟨⟨q, p⟩, hw'⟩ := w
    have e := (mem_pairs _ _ _ _).mp hw'
    have he : (t.f i q + h p, p) = (K.d j i k, (0 : Y)) := congrArg Subtype.val hw
    have hp : p = 0 := congrArg Prod.snd he
    subst p
    rw [map_zero] at e he
    rw [add_zero] at he
    obtain ⟨x, hx⟩ := ((onCycles t hj).mp ht).1 q ((C.ker i q).mp e) k (congrArg Prod.fst he)
    exact ⟨x, Subtype.ext (Prod.ext hx rfl)⟩
  · intro j hj z
    obtain ⟨⟨k, p⟩, hz⟩ := z
    have ek := (mem_pairs _ _ _ _).mp hz
    obtain ⟨q, hq⟩ := C.inj i rfl (f p) (k - h p) (by
      rw [map_sub, ek, ← lift, add_sub_cancel_right])
    have cycle : K.d i (i + 1) (k - h p - t.f i q) = 0 := by
      rw [← S.ker, map_sub, map_sub, ← C.comm, hq, ek, ← lift, add_sub_cancel_right, sub_self]
    obtain ⟨v, x, hv, hx⟩ := ((onCycles t hj).mp ht).2 _ cycle
    have hv' := (C.ker i v).mpr hv
    let w : W := ⟨(q + v, p), (mem_pairs _ _ _ _).mpr (by rw [map_add, hv', add_zero, hq])⟩
    refine ⟨(w, x), Subtype.ext (Prod.ext ?_ (add_zero p))⟩
    change t.f i (q + v) + h p + K.d j i x = k
    rw [map_add]
    calc
      _ = t.f i v + K.d j i x + t.f i q + h p := by abel
      _ = k := by rw [hx, sub_add_cancel, sub_add_cancel]

private structure Stage (V : RelativePerfectComplex α) (i : ℤ) extends Boundary V.complex i where
  good : toBoundary.Good
  flat : Module.Flat A ((ModuleCat.restrictScalars α.hom).obj Z)
  P : ModuleCat.{u} B
  finite : Module.Finite B P
  proj : Module.Projective B P
  c : P →ₗ[B] Z
  onto : Function.Surjective c

variable {V : RelativePerfectComplex α}

-- A link identifies the lower cycle module with the pullback of the upper
-- boundary map and cover. Its two projections give the augmentation and d.
private structure Link (S : Stage V i) (T : Stage V (i + 1)) where
  u : S.Z →ₗ[B] V.complex.X i
  s : S.Z →ₗ[B] T.P
  fst : ∀ j x, u (S.b j x) = V.complex.d j i x
  snd : ∀ j x, s (S.b j x) = 0
  compat : ∀ z, T.b i (u z) = T.c (s z)
  joint : ∀ z w, u z = u w → s z = s w → z = w
  lift : ∀ k p, T.b i k = T.c p → ∃ z, u z = k ∧ s z = p

private lemma flatStep (h : RingHom.Flat α.hom) (T : Stage V (i + 1)) :
    Module.Flat A ((ModuleCat.restrictScalars α.hom).obj (T.toBoundary.step T.c).Z) := by
  let F := ModuleCat.restrictScalars α.hom
  let g := (T.b i).coprod (-T.c)
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨p, hp⟩ := T.onto (-z)
    refine ⟨(0, p), ?_⟩
    change T.b i 0 + -T.c p = z
    rw [map_zero, hp, neg_neg, zero_add]
  have := V.flat i
  have := T.proj
  have := flat_restrict_of_projective h T.P
  have := T.flat
  have : Module.Flat A (F.obj (ModuleCat.of B (V.complex.X i × T.P))) :=
    Module.Flat.of_prod_factors (A := A) (X := F.obj (V.complex.X i)) (Y := F.obj T.P)
  exact Module.Flat.kernel_of_surjective (F.map (ModuleCat.ofHom g)).hom hg

private lemma nextStage (h : RingHom.Flat α.hom) (T : Stage V (i + 1)) :
    ∃ S : Stage V i, Nonempty (Link S T) := by
  let D := T.toBoundary.step T.c
  have good : D.Good := by
    intro P t ht
    obtain ⟨C⟩ := T.good P t (fun j hj => ht j (by omega))
    have := T.proj
    have := T.finite
    have := P.projective i
    have := P.finite i
    exact stepComparison T.c T.onto C (ht i le_rfl)
  have : Module.Finite B D.Z := by
    obtain ⟨P, t, ht⟩ := approximation V.pseudoCoherent i
    obtain ⟨C⟩ := good P t ht
    have := C.finite
    have := V.finitePresentation (i - 1)
    exact Module.Finite.of_surjective _ (C.surj (i - 1) (by omega))
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin' B D.Z
  let S : Stage V i := ⟨D, good, flatStep h T, ModuleCat.of B (Fin n → B),
    inferInstanceAs (Module.Finite B (Fin n → B)),
    inferInstanceAs (Module.Projective B (Fin n → B)), c, hc⟩
  let ι := (pairs (T.b i) T.c).subtype
  refine ⟨S, ⟨⟨LinearMap.fst B _ _ ∘ₗ ι, LinearMap.snd B _ _ ∘ₗ ι,
    fun _ _ => rfl, fun _ _ => rfl, pair_eq _ _, ?_, ?_⟩⟩⟩
  · exact fun _ _ e₁ e₂ => Subtype.ext (Prod.ext e₁ e₂)
  · exact fun k p e => ⟨⟨(k, p), (mem_pairs _ _ _ _).mpr e⟩, rfl, rfl⟩

private def emptyStage (V : RelativePerfectComplex α) (i : ℤ) (hi : V.upper < i) :
    Stage V i := by
  have := ModuleCat.isZero_iff_subsingleton.mp (V.outside i (.inr hi))
  exact ⟨topBoundary V.complex i, topGood (fun j hj => V.outside j (.inr (by omega))),
    V.flat i, V.complex.X i, inferInstance, inferInstance, LinearMap.id, Function.surjective_id⟩

private def stages (V : RelativePerfectComplex α) (h : RingHom.Flat α.hom) (i : ℤ) :
    Stage V i :=
  if hi : V.upper < i then emptyStage V i hi
  else (nextStage h (stages V h (i + 1))).choose
termination_by (V.upper + 1 - i).toNat

private lemma stages_above (V : RelativePerfectComplex α) (h : RingHom.Flat α.hom)
    (i : ℤ) (hi : V.upper < i) : IsZero (stages V h i).P := by
  rw [stages, dite_eq_left hi]
  exact V.outside i (.inr hi)

private lemma stages_link (V : RelativePerfectComplex α) (h : RingHom.Flat α.hom) (i : ℤ) :
    Nonempty (Link (stages V h i) (stages V h (i + 1))) := by
  rw [stages]
  split
  · rename_i hi
    have hj : V.upper < i + 1 := by omega
    rw [stages, dite_eq_left hj]
    have := ModuleCat.isZero_iff_subsingleton.mp (V.outside i (.inr hi))
    have := ModuleCat.isZero_iff_subsingleton.mp (V.outside (i + 1) (.inr hj))
    refine ⟨⟨LinearMap.id, 0, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩⟩
    · exact fun _ => Subsingleton.elim (α := V.complex.X (i + 1)) _ _
    · exact fun _ _ h _ => h
    · exact fun k _ _ => ⟨k, rfl, Subsingleton.elim (α := V.complex.X (i + 1)) _ _⟩
  · exact (nextStage h (stages V h (i + 1))).choose_spec

section Assembly

variable (S : ∀ i, Stage V i) (L : ∀ i, Link (S i) (S (i + 1)))

private def differential (i : ℤ) : (S i).P ⟶ (S (i + 1)).P :=
  ModuleCat.ofHom ((L i).s ∘ₗ (S i).c)

private def resolutionComplex : CochainComplex (ModuleCat.{u} B) ℤ :=
  CochainComplex.of (fun i => (S i).P) (differential S L) (fun i => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change (L (i + 1)).s ((S (i + 1)).c ((L i).s ((S i).c p))) = 0
    rw [← (L i).compat, (L (i + 1)).snd])

private lemma resolution_d (i : ℤ) :
    (resolutionComplex S L).d i (i + 1) = differential S L i :=
  CochainComplex.of_d (fun j => (S j).P) (differential S L) i

private def augmentation : resolutionComplex S L ⟶ V.complex :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom ((L i).u ∘ₗ (S i).c)) (fun i => by
    rw [resolution_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    symm
    change V.complex.d i (i + 1) ((L i).u ((S i).c p)) =
      (L (i + 1)).u ((S (i + 1)).c ((L i).s ((S i).c p)))
    rw [← (L i).compat, (L (i + 1)).fst])

private lemma augmentation_quasiIso : QuasiIso (augmentation S L) := by
  constructor
  intro i
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, j + 1 = i := ⟨i - 1, by omega⟩
  apply (onCycles (augmentation S L) (j := j) rfl).mpr
  rw [resolution_d, resolution_d]
  constructor
  · intro q hq k hk
    have he : (S (j + 1)).b j k = (S (j + 1)).c q := by
      apply (L (j + 1)).joint
      · rw [(L (j + 1)).fst]
        exact hk.symm
      · rw [(L (j + 1)).snd]
        exact hq.symm
    obtain ⟨z, _, hz⟩ := (L j).lift k q he
    obtain ⟨p, hp⟩ := (S j).onto z
    refine ⟨p, ?_⟩
    change (L j).s ((S j).c p) = q
    rw [hp, hz]
  · intro k hk
    obtain ⟨z, hz, hzero⟩ := (L (j + 1)).lift k 0 (by
      rw [map_zero, Boundary.ker]
      exact hk)
    obtain ⟨q, hq⟩ := (S (j + 1)).onto z
    refine ⟨q, 0, ?_, ?_⟩
    · change (L (j + 1)).s ((S (j + 1)).c q) = 0
      rw [hq, hzero]
    · change (L (j + 1)).u ((S (j + 1)).c q) + V.complex.d j (j + 1) 0 = k
      rw [hq, hz, map_zero, add_zero]

private lemma projectionExact (i : ℤ) (hi : i < V.lower) :
    Function.Injective (L i).s ∧ Function.Exact (L i).s (S (i + 1)).c := by
  have := ModuleCat.isZero_iff_subsingleton.mp (V.outside i (.inl hi))
  refine ⟨fun z w e => (L i).joint z w (Subsingleton.elim _ _) e, fun p => ?_⟩
  constructor
  · intro hp
    obtain ⟨z, _, hz⟩ := (L i).lift 0 p (by rw [map_zero, hp])
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    rw [← (L i).compat, Subsingleton.elim ((L i).u z) 0, map_zero]

private lemma tensorBelow (M : ModuleCat.{u} A) (i : ℤ) (hi : i < V.lower) :
    (((tensorRight M).mapHomologicalComplex (.up ℤ)).obj
      (((ModuleCat.restrictScalars α.hom).mapHomologicalComplex (.up ℤ)).obj
        (resolutionComplex S L))).ExactAt i := by
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, j + 1 = i := ⟨i - 1, by omega⟩
  have hp : (ComplexShape.up ℤ).prev (j + 1) = j := ComplexShape.prev_eq' _ rfl
  have hn : (ComplexShape.up ℤ).next (j + 1) = j + 1 + 1 := ComplexShape.next_eq' _ rfl
  rw [HomologicalComplex.exactAt_iff' _ _ _ _ hp hn,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  let F := ModuleCat.restrictScalars α.hom
  let d := (F.map (differential S L j)).hom
  let c := (F.map (ModuleCat.ofHom (S (j + 1)).c)).hom
  let s := (F.map (ModuleCat.ofHom (L (j + 1)).s)).hom
  let p := (F.map (ModuleCat.ofHom (S (j + 1 + 1)).c)).hom
  have he : Function.Exact d c := by
    intro x
    change (S (j + 1)).c x = 0 ↔ ∃ y, (L j).s ((S j).c y) = x
    rw [(projectionExact S L j (by omega)).2 x]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := (S j).onto z
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
  have := (S (j + 1 + 1)).flat
  obtain ⟨hs, hex⟩ := projectionExact S L (j + 1) hi
  change Function.Exact ((F.map ((resolutionComplex S L).d j (j + 1))).hom.rTensor M)
    ((F.map ((resolutionComplex S L).d (j + 1) (j + 1 + 1))).hom.rTensor M)
  rw [resolution_d, resolution_d]
  exact LinearMap.rTensor_exact_of_flat_factor d c s p (S (j + 1)).onto he hs
    (S (j + 1 + 1)).onto hex M

end Assembly

/-- A relatively perfect affine presentation over a flat map has a bounded-above
finite-projective resolution whose relative tensor cohomology, for every coefficient,
vanishes outside the original term bounds. -/
public theorem RelativePerfectComplex.exists_resolution_with_bounds (V : RelativePerfectComplex α)
    (h : RingHom.Flat α.hom) :
    ∃ R : PseudoCoherentResolution B V.complex, ∀ (M : ModuleCat.{u} A) (i : ℤ),
      i < V.lower ∨ V.upper < i → (restrictedTensorComplex α R M).ExactAt i := by
  let S := stages V h
  let L : ∀ i, Link (S i) (S (i + 1)) := fun i => (stages_link V h i).some
  let R : PseudoCoherentResolution B V.complex :=
    ⟨resolutionComplex S L, V.upper, stages_above V h, fun i => (S i).finite,
      fun i => (S i).proj, augmentation S L, augmentation_quasiIso S L⟩
  refine ⟨R, fun M i hi => ?_⟩
  rcases hi with hi | hi
  · exact tensorBelow S L M i hi
  · exact ShortComplex.exact_of_isZero_X₂ _ ((tensorRight M).map_isZero
      ((ModuleCat.restrictScalars α.hom).map_isZero (R.above i hi)))

end MathlibExt.AlgebraicGeometry.ProperComplexFamilySources
