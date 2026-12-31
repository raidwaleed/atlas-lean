/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.GeneratedSheaves
import MathlibExt.RingTheory.Depth.QuotSMulTop
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Depth.Basic

/-!
# Associated points of coherent sheaves

The associated points of a sheaf of modules `F` on a scheme are the points `x` at which the maximal
ideal of the local ring is an associated prime of the stalk of `F` (`associatedPoints`). As in
Mathlib's `IsAssociatedPrime`, a prime ideal is associated to a module if it is the radical of the
annihilator of an element. So these are the weakly associated points of the Stacks project (Tag
056K). On a locally Noetherian scheme they are its associated points (Tag 02OJ), at which the
maximal ideal is the annihilator of an element (Tag 05AR).

Let `X` be locally Noetherian and `F` quasi-coherent.

* `mem_associatedPoints_iff`: on an affine open subset `U`, they are the points of the associated
  primes of the module of sections of `F` over `U`, since the stalks are its localizations.
* `eq_zero_of_germ_associatedPoints_eq_zero`: a section of `F` whose germs at the associated points
  are zero is zero.
* `mono_of_injective_stalkLin`: a morphism from `F` which is injective on the stalks at the
  associated points is a monomorphism.
* `finite_associatedPoints`: there are finitely many of them if `X` is Noetherian and `F` coherent.
* `notMem_associatedPoints_of_one_le_depth`: if `F` is coherent, a point at which its stalk has
  depth at least one is not associated.

## References

* [The Stacks project authors, *The Stacks Project* (Sections 31.2 and 31.5; Tags 02OJ, 02OK, 05AF,
  0AVL, 056K and 05AR)][stacks-project]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModulesCohomology.Internal
open MathlibExt.AlgebraicGeometry.PullbackStalk (stalkLin stalkLin_germ mono_iff_stalkLin)
open Module.associatedPrimes
  (preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}} {F G : X.Modules} {U : X.Opens}

/-- The associated points of a sheaf of modules `F` on a scheme: the points `x` at which the maximal
ideal of the local ring is an associated prime of the stalk of `F` in the sense of Mathlib's
`IsAssociatedPrime`, that is, the radical of the annihilator of an element of the stalk.

For a quasi-coherent sheaf these are the weakly associated points of [The Stacks project authors,
*The Stacks Project* (Tag 056K, Section 31.5)][stacks-project]. If the scheme is locally Noetherian,
they are the associated points of Definition 31.2.1 (Tag 02OJ) there, at which the maximal ideal is
the annihilator of an element (Tag 05AR, Lemma 31.5.8). In general the two notions differ. -/
def associatedPoints (F : X.Modules) : Set X :=
  {x | IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∈
    associatedPrimes (X.presheaf.stalk x) (F.presheaf.stalk x)}

-- The stalk of `F` at a point of `U` as a module over the functions on `U`.
private noncomputable abbrev stalkModule (F : X.Modules) (x : U) :
    Module Γ(X, U) (F.presheaf.stalk (x : X)) :=
  Module.compHom _ (algebraMap Γ(X, U) (X.presheaf.stalk (x : X)))

-- The germ at a point of `U`, as a linear map over the functions on `U`.
private noncomputable def germLin (F : X.Modules) (x : U) :
    letI := stalkModule F x
    Γ(F, U) →ₗ[Γ(X, U)] F.presheaf.stalk (x : X) :=
  letI := stalkModule F x
  { toFun := F.presheaf.germ U x x.2
    map_add' := map_add _
    map_smul' := fun a s ↦ by exact Scheme.Modules.germ_smul .. }

-- On an affine open subset, the stalk at `x` of a quasi-coherent sheaf is the localization of the
-- sections at the prime of `x`.
private theorem isLocalizedModule_germLin (hF : IsQC F) (hU : IsAffineOpen U) (x : U) :
    letI := stalkModule F x
    IsLocalizedModule (hU.primeIdealOf x).asIdeal.primeCompl (germLin F x) := by
  let _ := stalkModule F x
  have hloc := hU.isLocalization_stalk x
  constructor
  · intro s
    have hs : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk (x : X)) s) :=
      IsLocalization.map_units _ s
    refine (Module.End.isUnit_iff _).2 ⟨fun a b hab ↦ hs.smul_left_cancel.1 hab, fun b ↦ ?_⟩
    obtain ⟨v, hv⟩ := hs.exists_right_inv
    exact ⟨v • b, by
      change algebraMap Γ(X, U) (X.presheaf.stalk (x : X)) s • v • b = b
      rw [smul_smul, hv, one_smul]⟩
  · intro m
    obtain ⟨W, hW, a, rfl⟩ := F.presheaf.exists_germ_eq m
    obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le ⟨x, hW⟩ x.2
    obtain ⟨n, b, hb⟩ := hF.ext hU f (rs F hf a)
    have hfp : f ∈ (hU.primeIdealOf x).asIdeal.primeCompl :=
      (hU.mem_basicOpen_iff_notMem_primeIdealOf x f).1 hxf
    refine ⟨(b, ⟨f, hfp⟩ ^ n), ?_⟩
    have h₁ := congrArg (F.presheaf.germ (X.basicOpen f) x hxf) hb
    have h₂ : F.presheaf.germ (X.basicOpen f) x hxf (rs F (X.basicOpen_le f) b) =
        F.presheaf.germ U x x.2 b :=
      F.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) x hxf b
    have h₃ : F.presheaf.germ (X.basicOpen f) x hxf (ro (X.basicOpen_le f) f ^ n • rs F hf a) =
        X.presheaf.germ (X.basicOpen f) x hxf (ro (X.basicOpen_le f) f ^ n) •
          F.presheaf.germ W x hW a := by
      rw [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply]
    have h₄ : X.presheaf.germ (X.basicOpen f) x hxf (ro (X.basicOpen_le f) f ^ n) =
        X.presheaf.germ U x x.2 (f ^ n) := by
      rw [← ro_pow]
      exact X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) x hxf (f ^ n)
    exact (h₂.symm.trans (h₁.trans (h₃.trans (by rw [h₄]; rfl)))).symm
  · intro s t hst
    obtain ⟨W, hW, i, j, hij⟩ := F.presheaf.germ_eq (x : X) x.2 x.2 s t hst
    obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le ⟨x, hW⟩ x.2
    have h₀ : rs F (X.basicOpen_le f) (s - t) = 0 := by
      have h₁ := congrArg (rs F hf) (show rs F (leOfHom i) s = rs F (leOfHom i) t from hij)
      rw [rs_rs, rs_rs] at h₁
      rw [rs_sub, h₁, sub_self]
    obtain ⟨n, hn⟩ := hF.tors hU f (s - t) h₀
    have hfp : f ∈ (hU.primeIdealOf x).asIdeal.primeCompl :=
      (hU.mem_basicOpen_iff_notMem_primeIdealOf x f).1 hxf
    refine ⟨⟨f, hfp⟩ ^ n, ?_⟩
    have h₂ : f ^ n • s - f ^ n • t = 0 := by rw [← smul_sub, hn]
    exact sub_eq_zero.1 h₂

/-- On an affine open subset of a locally Noetherian scheme, the associated points of a
quasi-coherent sheaf are the points of the associated primes of its module of sections.

Source: [The Stacks project authors, *The Stacks Project* (Tag 02OK, Lemma
31.2.2)][stacks-project]. -/
theorem mem_associatedPoints_iff [IsLocallyNoetherian X] (hF : IsQC F) (hU : IsAffineOpen U)
    (x : U) : (x : X) ∈ associatedPoints F ↔
      (hU.primeIdealOf x).asIdeal ∈ associatedPrimes Γ(X, U) Γ(F, U) := by
  let _ := stalkModule F x
  have := isNoetherianRing_of_isAffineOpen hU
  have := hU.isLocalization_stalk x
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk (x : X)) (F.presheaf.stalk (x : X)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have := isLocalizedModule_germLin hF hU x
  have h₁ : (IsLocalRing.maximalIdeal (X.presheaf.stalk (x : X))).comap
      (algebraMap Γ(X, U) (X.presheaf.stalk (x : X))) = (hU.primeIdealOf x).asIdeal :=
    IsLocalization.AtPrime.under_maximalIdeal _ _
  have h₂ := Set.ext_iff.1 (preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
      (hU.primeIdealOf x).asIdeal.primeCompl (X.presheaf.stalk (x : X)) (germLin F x))
    (IsLocalRing.maximalIdeal (X.presheaf.stalk (x : X)))
  rw [Set.mem_preimage, h₁] at h₂
  exact h₂.symm

-- The point of an affine open subset given by a prime of its ring of functions.
private theorem exists_primeIdealOf_eq (hU : IsAffineOpen U) (P : PrimeSpectrum Γ(X, U)) :
    ∃ x : U, hU.primeIdealOf x = P := by
  have hP : hU.fromSpec P ∈ U := by
    have h : hU.fromSpec P ∈ Set.range hU.fromSpec := ⟨P, rfl⟩
    rwa [hU.range_fromSpec] at h
  exact ⟨⟨_, hP⟩, hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨_, hP⟩)⟩

/-- A section of a quasi-coherent sheaf on a locally Noetherian scheme is zero if its germs at the
associated points of the sheaf are zero. For a locally free sheaf of finite rank on an integral
scheme, one point suffices: `AlgebraicGeometry.Scheme.Modules.eq_zero_of_germ_eq_zero`. -/
theorem eq_zero_of_germ_associatedPoints_eq_zero [IsLocallyNoetherian X] (hF : IsQC F) {s : Γ(F, U)}
    (h : ∀ x ∈ associatedPoints F, ∀ hx : x ∈ U, F.presheaf.germ U x hx s = 0) : s = 0 := by
  refine eq_of_local fun x hx ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU'⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  have hWU : W ≤ U := hWU'
  refine ⟨W, hWU, hxW, ?_⟩
  rw [rs_zero]
  by_contra h₀
  have := isNoetherianRing_of_isAffineOpen hW
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing Γ(X, W) _ h₀
  obtain ⟨y, hy⟩ := exists_primeIdealOf_eq hW ⟨P, hP.isPrime⟩
  have hy' : (hW.primeIdealOf y).asIdeal = P := by rw [hy]
  have hyF : (y : X) ∈ associatedPoints F := (mem_associatedPoints_iff hF hW y).2 (hy' ▸ hP)
  let _ := stalkModule F y
  have := isLocalizedModule_germLin hF hW y
  have h₁ : germLin F y (rs F hWU s) = germLin F y 0 := by
    rw [map_zero]
    exact (F.presheaf.germ_res_apply (homOfLE hWU) y y.2 s).trans (h y hyF (hWU y.2))
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := (hW.primeIdealOf y).asIdeal.primeCompl) h₁
  have hc' : (c : Γ(X, W)) ∈ P := hle (by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact hc.trans (smul_zero _))
  rw [← hy'] at hc'
  exact c.2 hc'

/-- A morphism from a quasi-coherent sheaf on a locally Noetherian scheme is a monomorphism if it is
injective on the stalks at the associated points of the source.

Source: [The Stacks project authors, *The Stacks Project* (Tag 0AVL, Lemma
31.2.10)][stacks-project], for a morphism of quasi-coherent sheaves. -/
theorem mono_of_injective_stalkLin [IsLocallyNoetherian X] (hF : IsQC F) (φ : F ⟶ G)
    (h : ∀ x ∈ associatedPoints F, Function.Injective (stalkLin φ x)) : Mono φ := by
  refine Preadditive.mono_of_cancel_zero _ fun ψ hψ ↦ hom_eq_zero_of_affine _ fun U _ s ↦ ?_
  refine eq_zero_of_germ_associatedPoints_eq_zero hF fun x hx hxU ↦ h x hx ?_
  rw [map_zero, stalkLin_germ]
  have h₁ : φ.app U (ψ.app U s) = 0 := congrArg (fun θ ↦ Scheme.Modules.Hom.app θ U s) hψ
  rw [h₁, map_zero]

/-- A coherent sheaf on a Noetherian scheme has finitely many associated points.

Source: [The Stacks project authors, *The Stacks Project* (Tag 05AF, Lemma
31.2.5)][stacks-project]. -/
theorem finite_associatedPoints [IsNoetherian X] (hF : IsCoh F) : (associatedPoints F).Finite := by
  have key {U : X.Opens} (hU : IsAffineOpen U) : (associatedPoints F ∩ U).Finite := by
    have := isNoetherianRing_of_isAffineOpen hU
    have := hF.finite U hU
    have h := (associatedPrimes.finite Γ(X, U) Γ(F, U)).preimage
      (f := PrimeSpectrum.asIdeal) fun _ _ _ _ h ↦ PrimeSpectrum.ext h
    refine (h.image hU.fromSpec).subset fun x hx ↦ ⟨hU.primeIdealOf ⟨x, hx.2⟩, ?_, ?_⟩
    · exact (mem_associatedPoints_iff hF.isQC hU ⟨x, hx.2⟩).1 hx.1
    · exact hU.fromSpec_primeIdealOf ⟨x, hx.2⟩
  have hcov (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hx⟩
  choose U hU hxU using hcov
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩
  refine (t.finite_toSet.biUnion fun x _ ↦ key (hU x)).subset fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Set.mem_iUnion₂.2 ⟨y, hy, hx, hxy⟩

/-- A point of a locally Noetherian scheme at which the stalk of a coherent sheaf has depth at least
one is not an associated point of the sheaf. -/
theorem notMem_associatedPoints_of_one_le_depth [IsLocallyNoetherian X] (hF : IsCoh F) {x : X}
    (h : 1 ≤ IsLocalRing.depth
      (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x))) : x ∉ associatedPoints F := by
  intro hx
  have := finite_stalk hF x
  have : Nontrivial (F.presheaf.stalk x) := by
    by_contra h₀
    have := not_nontrivial_iff_subsingleton.1 h₀
    exact not_isAssociatedPrime_of_subsingleton hx
  obtain ⟨a, ha, hreg⟩ := IsLocalRing.one_le_depth_iff.1 h
  obtain ⟨hp, m, hm⟩ := isAssociatedPrime_iff.1 hx
  have h₁ : a • m = 0 := by
    have h₂ := hm ▸ ha
    rwa [Submodule.mem_colon_singleton, Submodule.mem_bot] at h₂
  have h₃ : m = 0 := hreg (h₁.trans (smul_zero a).symm)
  refine hp.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [hm, h₃, Submodule.mem_colon_singleton, smul_zero]
  exact zero_mem _

end MathlibExt.AlgebraicGeometry.ModulesCohomology
