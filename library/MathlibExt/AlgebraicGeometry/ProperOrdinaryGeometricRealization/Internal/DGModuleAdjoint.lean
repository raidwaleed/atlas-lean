/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGModuleDetection

/-!
# Projectivity relative to tests and direct sums of right DG modules

The objects right-orthogonal to a family of tests also receive no classes
from its closure under the indicated shifts, cones and sums. For right DG
modules we construct the required sums objectwise and prove finite support
for maps from representables.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleAdjoint

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex CochainComplex.HomComplex

universe v u₁ u₂ w

section KProj

variable {R : Type v} [CommRing R] {M : Type u₁} [DGCategory R M] {I₀ : Type w} (h : I₀ → M)

/- `N` receives no nonzero map to an object which receives none from the objects `h r`. -/
def KProj (N : M) : Prop :=
  ∀ Z : M, (∀ (r : I₀) (n : ℤ) (x : DGExt R n (h r) Z), x = 0) → ∀ (n : ℤ) (x : DGExt R n N Z), x =
    0

variable {h}

/- The objects `h r` satisfy `KProj`. -/
theorem KProj.rep (r : I₀) : KProj (R := R) h (h r) := fun _ hZ n x => hZ r n x

/- The class `KProj` is closed under shifts. -/
theorem KProj.shift {N T : M} {n n' : ℤ} {hn : n + n' = 0} (hN : KProj (R := R) h N)
    (S : DGShift (R := R) N T n n' hn) : KProj (R := R) h T := fun Z hZ m x => by
  rw [← DGExt.id_comp x, ← S.hom_inv,
    DGExt.comp_assoc S.hom S.inv x hn rfl (by omega), hN Z hZ _ (S.inv.comp x rfl), DGExt.comp_zero]

/- The class `KProj` is closed under compact sums. -/
theorem KProj.sum {ι : Type w} {N : ι → M} {S : M} (K : CompactSum (R := R) h N S)
    (hN : ∀ i, KProj (R := R) h (N i)) : KProj (R := R) h S := fun Z hZ n x =>
  (K.bijective Z n).1 (funext fun i => by
    change (K.inj i).comp x _ = (K.inj i).comp 0 _
    rw [hN i Z hZ n ((K.inj i).comp x (zero_add n)), DGExt.comp_zero])

/- The class `KProj` is closed under cones. -/
theorem KProj.cone {N₁ N₂ N₃ : M} {f : DGHom R 0 N₁ N₂} (K : DGCone f N₃)
    (h₁ : KProj (R := R) h N₁) (h₂ : KProj (R := R) h N₂) : KProj (R := R) h N₃ :=
  fun Z hZ n x => by
    obtain ⟨y, rfl⟩ := K.exists_pi_comp_eq (show 1 + (n - 1) = n by omega) x (h₂ Z hZ _ _)
    rw [h₁ Z hZ _ y, DGExt.comp_zero]

end KProj

section Modules

variable {R : Type v} [CommRing R]

/- The projection of a coproduct of cochain complexes onto one of its terms. -/
def sigmaProj {ι : Type w} [HasColimitsOfShape (Discrete ι) (ModuleCat.{v} R)]
    (K : ι → Cochains R) (j : ι) : ∐ K ⟶ K j :=
  open Classical in Sigma.desc fun i => if h : i = j then eqToHom (congrArg K h) else 0

private theorem ι_sigmaProj {ι : Type w} [HasColimitsOfShape (Discrete ι) (ModuleCat.{v} R)]
    (K : ι → Cochains R) (j : ι) : Sigma.ι K j ≫ sigmaProj K j = 𝟙 _ := by
  simp [sigmaProj]

private theorem ι_sigmaProj_ne {ι : Type w} [HasColimitsOfShape (Discrete ι) (ModuleCat.{v} R)]
    (K : ι → Cochains R) {i j : ι} (h : i ≠ j) : Sigma.ι K i ≫ sigmaProj K j = 0 := by
  simp [sigmaProj, h]

/- An element of a coproduct of complexes of modules is a finite sum of elements of its terms. -/
theorem exists_finite_sum {ι : Type w} [HasColimitsOfShape (Discrete ι) (ModuleCat.{v} R)]
    (K : ι → Cochains R) (n : ℤ) (z : (∐ K : Cochains R).X n) :
    ∃ s : Finset ι, z = ∑ j ∈ s, ((Sigma.ι K j).f n).hom (((sigmaProj K j).f n).hom z) := by
  classical
  let ρ (j : ι) := ((Sigma.ι K j).f n).hom
  have htop : (⨆ j, LinearMap.range (ρ j)) = ⊤ := by
    set P := ⨆ j, LinearMap.range (ρ j)
    have h : (ModuleCat.ofHom P.mkQ : (∐ K : Cochains R).X n ⟶ ModuleCat.of R (_ ⧸ P)) = 0 := by
      let E := HomologicalComplex.eval (ModuleCat.{v} R) (ComplexShape.up ℤ) n
      apply (cancel_epi (PreservesCoproduct.iso E K).inv).mp
      apply Sigma.hom_ext
      intro j
      rw [PreservesCoproduct.iso_inv, ι_comp_sigmaComparison_assoc, comp_zero, comp_zero]
      ext w
      exact (Submodule.Quotient.mk_eq_zero P).2
        (Submodule.mem_iSup_of_mem j ⟨w, rfl⟩)
    have h' : P.mkQ = 0 := congrArg ModuleCat.Hom.hom h
    rw [← Submodule.ker_mkQ P, h', LinearMap.ker_zero]
  have hz : z ∈ ⨆ j, LinearMap.range (ρ j) := htop ▸ Submodule.mem_top
  suffices ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
      z = ∑ j ∈ t, ((Sigma.ι K j).f n).hom (((sigmaProj K j).f n).hom z) by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hs s subset_rfl⟩
  induction hz using Submodule.iSup_induction' with
  | mem i x hx =>
    obtain ⟨w, rfl⟩ := hx
    refine ⟨{i}, fun t ht => ?_⟩
    have h1 (j : ι) : ((sigmaProj K j).f n).hom (ρ i w) =
        ((Sigma.ι K i ≫ sigmaProj K j).f n).hom w := rfl
    rw [Finset.sum_eq_single i]
    · rw [h1, ι_sigmaProj]
      rfl
    · intro j _ hj
      rw [h1, ι_sigmaProj_ne K (Ne.symm hj)]
      exact map_zero _
    · exact fun h => (h (ht (Finset.mem_singleton_self i))).elim
  | zero => exact ⟨∅, fun t _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    refine ⟨s ∪ s', fun t ht => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [← hs t (Finset.union_subset_left ht), ← hs' t (Finset.union_subset_right ht)]

private theorem mk_sum {C : Type u₁} [DGCategory R C] {ι : Type*} (s : Finset ι) {n : ℤ} {X Y : C}
    (g : ι → DGHom R n X Y) (hg : ∀ i, dgDifferential R n (g i) = 0) :
    ∑ i ∈ s, DGExt.mk (g i) (hg i) =
      DGExt.mk (∑ i ∈ s, g i) (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hg i) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih, DGExt.mk_add]

variable {W : DGCat R}

private theorem dgApp_functorSum_inj {ι : Type*} (F : ι → RightModule R W) {S : Wᵒᵖ → Cochains R}
    (K : ∀ x, DGCoproduct (R := R) (fun i => (F i).toEnrichedFunctor.obj x) (S x)) (i : ι)
    (x : Wᵒᵖ) : DGFunctor.dgApp R 0 x ((functorSum F K).inj i) = (K x).inj i := by
  simp only [functorSum, dgApp_homOfNatural]

/- Direct sums of right DG modules, compact for maps out of representable modules. -/
theorem exists_moduleSum {I₀ : Type*} (r : I₀ → W) {ι : Type w}
    [HasColimitsOfShape (Discrete ι) (ModuleCat.{v} R)] (N : ι → RightModule R W) :
    ∃ (S : RightModule R W) (K : CompactSum (R := R) (fun i => rep (r i)) N S)
      (P : DGCoproduct (R := R) N S),
      (∀ x : Wᵒᵖ, S.toEnrichedFunctor.obj x = ∐ fun i => (N i).toEnrichedFunctor.obj x) ∧
      (∀ j, K.inj j = DGExt.mk (P.inj j) (P.d_inj j)) ∧
      ∀ i n (f : DGHom R n (rep (r i)) S), ∃ (s : Finset ι)
        (y : ∀ j, DGHom R n (rep (r i)) (N j)), f = ∑ j ∈ s, dgComp R (y j) (P.inj j)
          (add_zero n) := by
  let K := functorSum N fun x => cochainCoproduct R fun i => (N i).toEnrichedFunctor.obj x
  have eq (i₀ : I₀) (n : ℤ) (f : DGHom R n (rep (r i₀)) _) (z : (∐ (fun i =>
      (N i).toEnrichedFunctor.obj (op (r i₀))) : Cochains R).X n)
      (hz : dgRepresentableHomEquiv R (r i₀) _ n f = z)
      (s : Finset ι) (h : z = ∑ j ∈ s, ((Sigma.ι (fun i => (N i).toEnrichedFunctor.obj
        (op (r i₀))) j).f n).hom (((sigmaProj (fun i => (N i).toEnrichedFunctor.obj
          (op (r i₀))) j).f n).hom z)) :
      f = ∑ j ∈ s, dgComp R ((dgRepresentableHomEquiv R (r i₀) (N j).toEnrichedFunctor n).symm
        (((sigmaProj (fun i => (N i).toEnrichedFunctor.obj (op (r i₀))) j).f n).hom z))
          (K.inj j) (add_zero n) := by
    let V (i : ι) := (N i).toEnrichedFunctor.obj (op (r i₀))
    apply (dgRepresentableHomEquiv R (r i₀) _ n).injective
    refine hz.trans (h.trans ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [homEquiv_comp, LinearEquiv.apply_symm_apply]
    have h1 : DGFunctor.dgApp R 0 (op (r i₀)) (K.inj i) =
        (Cochain.ofHom (Sigma.ι V i) : DGHom R 0 (V i) (∐ V)) := dgApp_functorSum_inj N _ i _
    have h' := congrArg (fun c : Cochain (V i) (∐ V : Cochains R) 0 =>
      (c.v n n (add_zero n)).hom (((sigmaProj V i).f n).hom z)) h1
    simp only [Cochain.ofHom_v] at h'
    exact h'.symm
  refine ⟨_, ⟨fun i => DGExt.mk (K.inj i) (K.d_inj i), K.bijective_dgExt, ?_⟩, K,
    fun _ => rfl, fun _ => rfl, ?_⟩
  · intro i₀ n x
    obtain ⟨f, hf, rfl⟩ := x.exists_rep
    let V (i : ι) := (N i).toEnrichedFunctor.obj (op (r i₀))
    let z : (∐ V : Cochains R).X n := dgRepresentableHomEquiv R (r i₀) _ n f
    obtain ⟨s, hs⟩ := exists_finite_sum V n z
    have hz : ((∐ V : Cochains R).d n (n + 1)).hom z = 0 := closed_apply hf
    have hy (i : ι) : ((V i).d n (n + 1)).hom (((sigmaProj V i).f n).hom z) = 0 := by
      have h := congrArg (fun g => g.hom z) ((sigmaProj V i).comm n (n + 1))
      exact h.trans ((congrArg ((sigmaProj V i).f (n + 1)).hom hz).trans (map_zero _))
    refine ⟨s, fun i => DGExt.mk _ (closed_symm (N := N i) (((sigmaProj V i).f n).hom z) (hy i)),
      ?_⟩
    simp only [DGExt.mk_comp_mk]
    rw [mk_sum s (fun i => dgComp R _ (K.inj i) (add_zero n))]
    congr 1
    exact eq i₀ n f z rfl s hs
  · intro i n f
    let V (j : ι) := (N j).toEnrichedFunctor.obj (op (r i))
    let z : (∐ V : Cochains R).X n := dgRepresentableHomEquiv R (r i) _ n f
    obtain ⟨s, hs⟩ := exists_finite_sum V n z
    exact ⟨s, _, eq i n f z rfl s hs⟩

end Modules

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleAdjoint

end
