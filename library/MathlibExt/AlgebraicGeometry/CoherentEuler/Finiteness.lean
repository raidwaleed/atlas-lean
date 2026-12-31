/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentCohomologyFinite.RankOne
public import MathlibExt.AlgebraicGeometry.CoherentEuler.FiniteSub

/-!
# Finiteness of coherent cohomology

* `finCoh_of_isProper`: the cohomology of a coherent sheaf on a proper scheme over a Noetherian ring
  is a finitely generated module in every degree and vanishes in large degrees.
* `chi_pushforward`: the direct image of a quasi-coherent sheaf along an affine morphism has the
  same Euler characteristic as the sheaf.

The finiteness theorem is classical. It is due to J.-P. Serre, *Faisceaux algébriques cohérents*,
Ann. of Math. 61 (1955), for projective varieties, and to A. Grothendieck, *Éléments de géométrie
algébrique III*, Publ. Math. IHÉS 11 (1961), Théorème (3.2.1), for proper morphisms.

## Proof of the finiteness theorem

The property has the two out of three property for short exact sequences, because the base ring is
Noetherian. So, by dévissage (`CoherentCohomologyFinite.devissage`), it is enough to find, for every
point `ξ`, one coherent sheaf of rank one on the closure of `ξ` which has the property. The sheaf of
`CoherentCohomologyFinite.exists_isRankOne_acyclic` has no cohomology in positive degrees, and its
global sections embed into a finitely generated module.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SectionExt AffineVanishing FlasqueModules
open MathlibExt.Topology.Sheaves
open LineSectionScalars (fromTop)

universe u

/-! ### Direct images -/

section Push

variable {X X' : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) (π : X' ⟶ X)

/-- **Euler characteristic of a direct image.** Let `π : X' ⟶ X` be an affine morphism of schemes
and `f : X ⟶ Spec K` a morphism with `K` a field. Let `F` be a sheaf of modules on `X'` whose
sections over affine open subsets localize as those of a quasi-coherent sheaf (`IsQC`). Then the
Euler characteristic of the direct image `π_* F` for `f` is that of `F` for the composite
`X' ⟶ X ⟶ Spec K` (`chi`). -/
theorem chi_pushforward [IsAffineHom π] {F : X'.Modules} (hF : IsQC F) :
    chi f ((Scheme.Modules.pushforward π).obj F) = chi (π ≫ f) F :=
  finsum_congr fun n ↦ by
    rw [(nonempty_pushforward_equiv (f := f) π F
      (fun U hU ↦ acy_of_isAffineOpen F hF.isQuasicoherent (hU.preimage π)) n).some.finrank_eq]

private theorem SuppIn.pushforward {F : X'.Modules} {T : Set X'} (h : SuppIn F T) :
    SuppIn ((Scheme.Modules.pushforward π).obj F) (π '' T) := fun U hU ↦
  h (π ⁻¹ᵁ U) (Set.disjoint_left.2 fun x hx hxT ↦ Set.disjoint_left.1 hU hx ⟨x, hxT, rfl⟩)

theorem suppIn_pushforward_structureModule (i : X' ⟶ X) :
    SuppIn ((Scheme.Modules.pushforward i).obj (structureModule X')) (Set.range i) := by
  have := (suppIn_univ (structureModule X')).pushforward i
  rwa [Set.image_univ] at this

theorem isIrreducible_range [IsIntegral X'] (i : X' ⟶ X) : IsIrreducible (Set.range i) := by
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ X').image _ i.continuous.continuousOn

end Push

/-! ### Finiteness -/

section Finiteness

variable {X : Scheme.{u}}

-- If the underlying sheaf of abelian groups has no cohomology in positive degrees, then the sheaf
-- of modules has none either.
private theorem acy_top_of_subsingleton {F : X.Modules}
    (h : ∀ n, Subsingleton (CoherentCohomologyFinite.CohomologyGroup F (n + 1))) : acy ⊤ F := by
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction n generalizing F with
  | zero =>
    refine van_one (injSC_shortExact F) (van_injective 0 ⊤ (injSC F).X₂) fun x ↦ ?_
    have : Subsingleton (Sheaf.H ((injSC F).map (toAb X)).X₁ 1) := h 0
    exact (mem_ker_deltaZero_iff (shortExact_toAb (injSC_shortExact F)) isTerminalTop x).1
      (Subsingleton.elim _ _)
  | succ n ih =>
    have hI : TopCat.Sheaf.IsFlasque ((injSC F).map (toAb X)).X₂ :=
      (flq_iff _).1 (flq_of_injective (injSC F).X₂)
    refine van_of_shift (injSC_shortExact F) (van_injective (n + 1) ⊤ (injSC F).X₂)
      (ih fun m ↦ ?_)
    have : Subsingleton (Sheaf.H ((injSC F).map (toAb X)).X₁ (m + 1 + 1)) := h (m + 1)
    exact (deltaAddEquivOfAcyclicMiddle (shortExact_toAb (injSC_shortExact F))
      (show 1 ≤ m + 1 by omega) fun k ↦
        subsingleton_sheafH_succ_of_isFlasque k _).injective.subsingleton

variable {K : Type u} [CommRing K] (f : X ⟶ Spec (.of K))

theorem isSeparated_of_isProper [IsProper f] : X.IsSeparated := by
  constructor
  rw [Subsingleton.elim (terminal.from X) (f ≫ terminal.from _)]
  infer_instance

theorem affInf_of_isSeparated [X.IsSeparated] : AffInf X := fun _ _ hU hV ↦ hU.inf hV

/-- A scheme locally of finite type over a Noetherian ring is locally Noetherian: this is a case of
`AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian`. -/
theorem isLocallyNoetherian_of_locallyOfFiniteType [IsNoetherianRing K] [LocallyOfFiniteType f] :
    IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

/-- A scheme quasi-compact over a ring is a compact space: this is a case of
`AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace`. -/
theorem compactSpace_of_quasiCompact [QuasiCompact f] : CompactSpace X :=
  QuasiCompact.compactSpace_of_compactSpace f

/-- **Finiteness of coherent cohomology.** Let `X` be a proper scheme over a Noetherian ring `K` and
`F` a coherent sheaf of modules on `X` in the sense that, over every affine open subset `U`, its
sections localize as those of a quasi-coherent sheaf and are a finitely generated module over the
functions on `U` (`IsCoh`). Then the cohomology of `F` (`H`), that is, the `K`-module
`Extⁿ(Zf ⊤, F)`, where `Zf ⊤` is the sheaf of modules that represents the global sections, is
finitely generated for every `n` and zero for all large `n`. In particular, if `K` is a field, the
cohomology spaces are finite-dimensional.

Source: A. Grothendieck, *Éléments de géométrie algébrique III. Étude cohomologique des faisceaux
cohérents, première partie*, Publ. Math. IHÉS 11 (1961), Théorème (3.2.1). -/
theorem finCoh_of_isProper [IsNoetherianRing K] [IsProper f] {F : X.Modules} (hF : IsCoh F) :
    FinCoh f F := by
  have := isSeparated_of_isProper f
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have := compactSpace_of_quasiCompact f
  have : IsNoetherian X := {}
  refine CoherentCohomologyFinite.devissage (P := FinCoh f)
    ⟨fun F hF ↦ ?_, fun _ hS ↦ .of_X₂_X₃ hS, fun _ hS ↦ .of_X₁_X₃ hS,
      fun _ hS ↦ Internal.finCoh_of_X₁_X₂ hS⟩
    (fun ξ ↦ ?_) F ⟨(CoherentClosure.isQuasicoherent_iff F).1 hF.isQC.isQuasicoherent, hF.finite⟩
  · have h (n : ℕ) : Subsingleton (H f F n) := H.subsingleton_of_isZero hF n
    exact ⟨fun n ↦ inferInstance, 0, fun n _ ↦ h n⟩
  · obtain ⟨G, hG, hac, V, _, _, φ, hV, hφ, hφ'⟩ :=
      CoherentCohomologyFinite.Internal.exists_isRankOne_acyclic_smul f ξ
    have h (n : ℕ) (hn : 1 ≤ n) : Subsingleton (H f G n) :=
      subsingleton_of_forall_eq 0 (acy_top_of_subsingleton hac n hn)
    refine ⟨G, hG, fun n ↦ ?_, 1, h⟩
    obtain _ | n := n
    · let ψ : H f G 0 →ₗ[K] V :=
        { toFun x := φ (FlatBaseChange.secAdd ⊤ G x)
          map_add' x y :=
            (congrArg φ (map_add (FlatBaseChange.secAdd ⊤ G) x y)).trans (map_add φ _ _)
          map_smul' c x := (congrArg φ (Internal.secAdd_smul f G c x)).trans (hφ' c _) }
      exact Module.Finite.of_injective ψ (hφ.comp (FlatBaseChange.secAdd ⊤ G).injective)
    · have := h (n + 1) n.succ_pos
      infer_instance

end Finiteness

end MathlibExt.AlgebraicGeometry.ModulesCohomology
