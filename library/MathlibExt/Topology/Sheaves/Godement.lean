/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sheaves.FlasqueAcyclic
public import Mathlib.Topology.Sheaves.Stalks

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The Godement flasque embedding

The Godement sheaf of a sheaf `F` of abelian groups on a topological space has as sections over
an open set `U` the arbitrary families of stalk elements indexed by the points of `U` — the
discontinuous sections of the stalk space. It is a sheaf because such a family glues uniquely, it
is flasque because a family extends by zero, and the map sending a section of `F` to its family
of germs embeds `F` into it.

Together with `MathlibExt/Topology/Sheaves/FlasqueAcyclic.lean` this gives a canonical flasque
resolution: the Godement complex `F ↪ God F ↠ God F / F`, and more generally the `n`-th complex
`Kₙ ↪ God Kₙ ↠ God Kₙ / Kₙ` of the Godement tower (`K₀ = F`, `Kₙ₊₁ = God Kₙ / Kₙ`), is short exact
with flasque middle term, and when these complexes are surjective on global sections at every
stage they form a dimension-shifting resolution in the sense of `FlasqueShiftResolution`.

## Main definitions

* `MathlibExt.Topology.Sheaves.godementSheaf`: the sheaf of discontinuous sections of the stalk
  space.
* `MathlibExt.Topology.Sheaves.godementUnit`: the embedding of `F` into it by germs.
* `MathlibExt.Topology.Sheaves.godementComplex`: the `n`-th short complex
  `Kₙ ↪ God Kₙ ↠ God Kₙ / Kₙ` of the Godement tower, which for `n = 0` is `F ↪ God F ↠ God F / F`.

## Main results

* `MathlibExt.Topology.Sheaves.godementUnit_mono` and
  `MathlibExt.Topology.Sheaves.godementSheaf_isFlasque`: the unit is a monomorphism and the
  Godement sheaf is flasque.
* `MathlibExt.Topology.Sheaves.godementComplex_shortExact` and
  `godementComplex_isFlasque_middle`: the Godement complex is short exact with flasque middle
  term.
* `MathlibExt.Topology.Sheaves.flasqueShiftResolution_of_godementGammaSurjective`: it is a flasque
  shift resolution when it is surjective on global sections.
* `MathlibExt.Topology.Sheaves.isFlasque_godementStage` and
  `MathlibExt.Topology.Sheaves.flasqueShiftResolution_of_isFlasque`: for a flasque sheaf every
  stage of the tower is flasque, so the tower is a flasque shift resolution.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Chapter II, §3 and §4.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open CategoryTheory Limits Opposite TopCat TopologicalSpace

universe w' w v u

namespace MathlibExt.Topology.Sheaves

section GodementSheaf

variable {X : TopCat.{u}}

/-- The stalk of a sheaf at a point, as a type. -/
abbrev stalkType
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (x : X) : Type u :=
  ↥(TopCat.Presheaf.stalk F.obj x)

/-- The Godement presheaf of `F`: its sections over `U` are the arbitrary families of stalk
elements indexed by the points of `U`, with restriction given by restricting the index set. -/
noncomputable def godementPresheaf
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (∀ x : ↥U.unop, stalkType F (x : X))
  map {U V} f := AddCommGrpCat.ofHom
    { toFun := fun a x => a ⟨(x : X), f.unop.le x.2⟩
      map_zero' := by funext x; rfl
      map_add' := by intro a b; funext x; rfl }
  map_id U := by
    ext a x
    rfl
  map_comp {U V W} f g := by
    ext a x
    rfl

/-- The presheaf-level morphism sending a section to its family of germs. -/
noncomputable def godementUnitPresheafHom
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    F.obj ⟶ godementPresheaf F where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s x => TopCat.Presheaf.germ F.obj U.unop (x : X) x.2 s
      map_zero' := by funext x; simp
      map_add' := by intro a b; funext x; simp }
  naturality {U V} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    funext x
    change TopCat.Presheaf.germ F.obj V.unop (x : X) x.2 (F.obj.map f s) =
      TopCat.Presheaf.germ F.obj U.unop (x : X) (f.unop.le x.2) s
    exact TopCat.Presheaf.germ_res_apply' F.obj f (x : X) x.2 s

/-- The Godement presheaf is a sheaf, since a family of stalk elements glues uniquely. -/
theorem godementPresheaf_isSheaf
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (godementPresheaf F).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcomp
  choose idx hidx using fun x : ↥(iSup U) => Opens.mem_iSup.mp x.2
  exact ⟨fun x => sf (idx x) ⟨x, hidx x⟩,
    fun i => funext fun y => congrFun (hcomp _ i) ⟨y, hidx ⟨y, le_iSup U i y.2⟩, y.2⟩,
    fun s' hs' => funext fun x => congrFun (hs' (idx x)) ⟨x, hidx x⟩⟩

/-- The Godement sheaf of `F`, the sheaf of discontinuous sections of its stalk space. -/
noncomputable def godementSheaf
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  ⟨godementPresheaf F, godementPresheaf_isSheaf F⟩

/-- The unit morphism sending a section of `F` to its family of germs. -/
noncomputable def godementUnit
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    F ⟶ godementSheaf F :=
  (CategoryTheory.Sheaf.homEquiv).symm (godementUnitPresheafHom F)

/-- The unit is a monomorphism: a section vanishing in every stalk is zero. -/
theorem godementUnit_mono
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    Mono (godementUnit F) := by
  rw [CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono, NatTrans.mono_iff_mono_app]
  exact fun U => (AddCommGrpCat.mono_iff_injective _).mpr fun s t hst =>
    TopCat.Presheaf.section_ext F U.unop s t fun x hx => congrFun hst ⟨x, hx⟩

/-- **The Godement sheaf is flasque**: a family of stalk elements on an open set extends by zero. -/
theorem godementSheaf_isFlasque
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    TopCat.Sheaf.IsFlasque (godementSheaf F) where
  epi {U V} i := by
    classical
    exact (AddCommGrpCat.epi_iff_surjective _).mpr fun b =>
      ⟨fun x => if hx : (x : X) ∈ V.unop then b ⟨x, hx⟩ else 0, funext fun y => dite_eq_left y.2⟩

end GodementSheaf

section GodementTower

variable {X : TopCat.{u}}

/-- The stages of the Godement tower: stage `0` is `F`, and each later stage is the cokernel of
the Godement unit of the previous one. -/
noncomputable def godementStage
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ℕ → CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  | 0 => F
  | n + 1 => cokernel (godementUnit (godementStage F n))

/-- The `n`-th Godement short complex `Kₙ ↪ God Kₙ ↠ God Kₙ / Kₙ`, where
`Kₙ = godementStage F n`; its third term is `godementStage F (n + 1)`, and for `n = 0` it is
`F ↪ God F ↠ God F / F`. -/
noncomputable def godementComplex
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  ShortComplex.mk (godementUnit (godementStage F n))
    (cokernel.π (godementUnit (godementStage F n))) (cokernel.condition _)

/-- The `n`-th Godement short complex `godementComplex F n` is short exact. -/
theorem godementComplex_shortExact
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    (godementComplex F n).ShortExact := by
  have : Mono (godementComplex F n).f := godementUnit_mono _
  have : Epi (godementComplex F n).g :=
    inferInstanceAs (Epi (cokernel.π (godementUnit (godementStage F n))))
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

/-- The middle term `God Kₙ` of the `n`-th Godement short complex is flasque. -/
theorem godementComplex_isFlasque_middle
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    TopCat.Sheaf.IsFlasque (godementComplex F n).X₂ :=
  godementSheaf_isFlasque _

/-- If the `n`-th Godement stage is flasque, the `n`-th Godement complex is surjective on global
sections. -/
theorem godementGammaSurjective_of_isFlasque_stage
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ)
    (hK : TopCat.Sheaf.IsFlasque (godementStage F n)) :
    Function.Surjective ((godementComplex F n).g.hom.app
      (Opposite.op (⊤ : TopologicalSpace.Opens X))) := by
  have : TopCat.Sheaf.IsFlasque (godementComplex F n).X₁ := hK
  exact (AddCommGrpCat.epi_iff_surjective _).mp
    (TopCat.Sheaf.IsFlasque.epi_of_shortExact (godementComplex_shortExact F n))

/-- The Godement complexes form a flasque shift resolution of `F` when every `godementComplex F n`
is surjective on global sections. -/
theorem flasqueShiftResolution_of_godementGammaSurjective
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hΓ : ∀ n, Function.Surjective ((godementComplex F n).g.hom.app
      (Opposite.op (⊤ : TopologicalSpace.Opens X)))) :
    FlasqueShiftResolution (X := X) F :=
  ⟨godementComplex F, godementComplex_shortExact F, rfl,
    fun _ => rfl, godementComplex_isFlasque_middle F, hΓ⟩

/-- The Godement complexes form a flasque shift resolution of `F` when `godementComplex F 0` is
surjective on global sections and every later stage `godementStage F (n + 1)` is flasque. -/
theorem flasqueShiftResolution_of_godementStageZero_and_flasqueStages
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (h₀ : Function.Surjective ((godementComplex F 0).g.hom.app
      (Opposite.op (⊤ : TopologicalSpace.Opens X))))
    (hK : ∀ n, TopCat.Sheaf.IsFlasque (godementStage F (n + 1))) :
    FlasqueShiftResolution (X := X) F :=
  flasqueShiftResolution_of_godementGammaSurjective F fun
    | 0 => h₀
    | n + 1 => godementGammaSurjective_of_isFlasque_stage F (n + 1) (hK n)

/-- Every Godement stage of a flasque sheaf is flasque: stage `0` is `F` itself, and each later
stage is the cokernel of a monomorphism between flasque sheaves. -/
theorem isFlasque_godementStage
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque F] (n : ℕ) : TopCat.Sheaf.IsFlasque (godementStage F n) := by
  induction n with
  | zero => assumption
  | succ n ih =>
    exact @TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ X _
      (godementComplex_shortExact F n) ih (godementComplex_isFlasque_middle F n)

/-- **A flasque sheaf admits a flasque shift resolution**, given by its Godement tower. -/
theorem flasqueShiftResolution_of_isFlasque
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque F] : FlasqueShiftResolution (X := X) F :=
  flasqueShiftResolution_of_godementStageZero_and_flasqueStages F
    (godementGammaSurjective_of_isFlasque_stage F 0 (isFlasque_godementStage F 0))
    (fun n => isFlasque_godementStage F (n + 1))

end GodementTower

end MathlibExt.Topology.Sheaves
