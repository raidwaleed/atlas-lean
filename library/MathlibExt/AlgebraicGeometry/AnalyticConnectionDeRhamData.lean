/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The analytic connection on the punctured line

Let `S : Finset ℂ` be a finite set and `A` an `r × r` matrix of rational functions whose finite
poles all lie in `S`. On `ℂ \ S`, the analytic de Rham data consists of the sheaf of holomorphic
vector functions, the sheaf of holomorphic vector one-forms, and the connection `f ↦ f' - A f`
in the trivialization by `dz`. Sections are extended by zero off their open set; the derivative
is taken only on that set.

## References

* [P. Deligne, *Équations différentielles à points singuliers réguliers*
  (LNM 163, 1970, Chapter II §5)][deligne1970equations] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open scoped Topology

variable {S : Finset ℂ} {r : ℕ} {U V : Opens (puncturedLine S)}

private theorem isOpen_ambient (U : Opens (puncturedLine S)) : IsOpen (ambientOpen S U) :=
  S.finite_toSet.isClosed.isOpen_compl.isOpenMap_subtype_val _ U.isOpen

private theorem sections_ext {s t : holomorphicSections S r U}
    (h : ∀ z ∈ ambientOpen S U, s.1 z = t.1 z) : s = t := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ ambientOpen S U
  · exact h z hz
  · exact (s.2.1 z hz).trans (t.2.1 z hz).symm

private def sectionOf (U : Opens (puncturedLine S)) (f : ℂ → EuclideanSpace ℂ (Fin r))
    (hf : ∀ i, DifferentiableOn ℂ (fun z ↦ f z i) (ambientOpen S U)) :
    holomorphicSections S r U := by
  classical
  refine ⟨(ambientOpen S U).indicator f, fun z hz ↦ Set.indicator_of_notMem hz _, ?_⟩
  intro z hz i
  exact (hf i).congr (fun t ht ↦ by rw [Set.indicator_of_mem ht]) z hz

private theorem sectionOf_apply {f : ℂ → EuclideanSpace ℂ (Fin r)} {hf}
    {z : ℂ} (hz : z ∈ ambientOpen S U) : (sectionOf U f hf).1 z = f z :=
  Set.indicator_of_mem hz _

private def restrictSections (h : V ≤ U) :
    holomorphicSections S r U →ₗ[ℂ] holomorphicSections S r V where
  toFun s := sectionOf V s.1 fun i z hz ↦
    (s.2.2 z (ambientOpen_mono S h hz) i).mono (ambientOpen_mono S h)
  map_add' s t := sections_ext fun z hz ↦ by
    simp [sectionOf, Set.indicator_of_mem hz]
  map_smul' c s := sections_ext fun z hz ↦ by
    simp [sectionOf, Set.indicator_of_mem hz]

private theorem restrict_apply (h : V ≤ U) (s : holomorphicSections S r U) {z : ℂ}
    (hz : z ∈ ambientOpen S V) : (restrictSections h s).1 z = s.1 z :=
  Set.indicator_of_mem hz _

private def holoPresheaf (S : Finset ℂ) (r : ℕ) : TopCat.Presheaf (ModuleCat.{0} ℂ)
    (puncturedLine S) where
  obj U := ModuleCat.of ℂ (holomorphicSections S r U.unop)
  map h := ModuleCat.ofHom (restrictSections h.unop.le)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ sections_ext fun _ hz ↦
    restrict_apply le_rfl s hz
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ sections_ext fun z hz ↦ by
    change (restrictSections (f ≫ g).unop.le s).1 z =
      (restrictSections g.unop.le (restrictSections f.unop.le s)).1 z
    rw [restrict_apply _ _ hz, restrict_apply _ _ hz,
      restrict_apply _ _ (ambientOpen_mono S g.unop.le hz)]

private theorem ambient_iSup {ι : Type*} (U : ι → Opens (puncturedLine S)) :
    ambientOpen S (iSup U) = ⋃ i, ambientOpen S (U i) := by
  simp only [ambientOpen, Opens.coe_iSup]
  exact Set.image_iUnion

private theorem agreeOnOverlap {ι : Type*} {U : ι → Opens (puncturedLine S)}
    {s : ∀ i, holomorphicSections S r (U i)}
    (hs : (holoPresheaf S r).IsCompatible U s) (i j : ι) {z : ℂ}
    (hi : z ∈ ambientOpen S (U i)) (hj : z ∈ ambientOpen S (U j)) :
    (s i).1 z = (s j).1 z := by
  have hij : z ∈ ambientOpen S (U i ⊓ U j) := by
    have e : ambientOpen S (U i ⊓ U j) = ambientOpen S (U i) ∩ ambientOpen S (U j) :=
      Set.image_inter Subtype.val_injective
    exact e.symm ▸ And.intro hi hj
  have eqv := congrArg (fun t : holomorphicSections S r (U i ⊓ U j) ↦ t.1 z) (hs i j)
  change (restrictSections inf_le_left (s i)).1 z = (restrictSections inf_le_right (s j)).1 z at eqv
  simpa only [restrict_apply _ _ hij] using eqv

private theorem isGluing_iff {ι : Type*} {U : ι → Opens (puncturedLine S)}
    {s : ∀ i, holomorphicSections S r (U i)} {t : holomorphicSections S r (iSup U)} :
    (holoPresheaf S r).IsGluing U s t ↔ ∀ i, Set.EqOn t.1 (s i).1 (ambientOpen S (U i)) := by
  constructor
  · intro h i z hz
    rw [← restrict_apply (le_iSup U i) t hz]
    exact congrArg (fun q : holomorphicSections S r (U i) ↦ q.1 z) (h i)
  · intro h i
    exact sections_ext fun z hz ↦ (restrict_apply (le_iSup U i) t hz).trans (h i hz)

private theorem holo_isSheaf (S : Finset ℂ) (r : ℕ) : (holoPresheaf S r).IsSheaf := by
  classical
  apply (holoPresheaf S r).isSheaf_iff_isSheafUniqueGluing.mpr
  intro ι U s hs
  let f (z : ℂ) : EuclideanSpace ℂ (Fin r) :=
    if h : ∃ i, z ∈ ambientOpen S (U i) then (s h.choose).1 z else 0
  have agrees (i : ι) : Set.EqOn f (s i).1 (ambientOpen S (U i)) := by
    intro z hz
    have h : ∃ j, z ∈ ambientOpen S (U j) := ⟨i, hz⟩
    simpa only [f, dite_eq_left h] using agreeOnOverlap hs h.choose i h.choose_spec hz
  have hf (k : Fin r) : DifferentiableOn ℂ (fun z ↦ f z k) (ambientOpen S (iSup U)) := by
    rw [ambient_iSup, differentiableOn_iUnion_iff_of_isOpen (fun i ↦ isOpen_ambient (U i))]
    intro i
    have h : DifferentiableOn ℂ (fun z ↦ (s i).1 z k) (ambientOpen S (U i)) :=
      fun z hz ↦ (s i).2.2 z hz k
    exact h.congr fun z hz ↦ congrArg (fun v : EuclideanSpace ℂ (Fin r) ↦ v k) (agrees i hz)
  refine ⟨sectionOf (iSup U) f hf, isGluing_iff.mpr ?_, ?_⟩
  · intro i z hz
    rw [sectionOf_apply (ambientOpen_mono S (le_iSup U i) hz)]
    exact agrees i hz
  · intro t ht
    apply sections_ext
    intro z hz
    rw [sectionOf_apply hz]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ambient_iSup U ▸ hz)
    exact (isGluing_iff.mp ht i hi).trans (agrees i hi).symm

variable {A : Matrix (Fin r) (Fin r) RationalFunctions}

private theorem component_diff (s : holomorphicSections S r U) (i : Fin r) :
    DifferentiableOn ℂ (fun z ↦ s.1 z i) (ambientOpen S U) := fun z hz ↦ s.2.2 z hz i

private theorem coeff_diff (hA : PolesWithin S A) (i j : Fin r) :
    DifferentiableOn ℂ (fun z ↦ evaluatedAt hA z i j) (ambientOpen S U) := by
  apply (A i j).num.differentiableOn.div (A i j).denom.differentiableOn
  rintro _ ⟨z, _, rfl⟩
  exact hA z.1 z.2 i j

private def covariantSection (hA : PolesWithin S A) (s : holomorphicSections S r U) :
    holomorphicSections S r U :=
  sectionOf U (fun z ↦ WithLp.toLp 2 fun i ↦
    deriv (fun t ↦ s.1 t i) z - (evaluatedAt hA z).mulVec (s.1 z) i) fun i ↦
      ((component_diff s i).deriv (isOpen_ambient U)).sub
        (DifferentiableOn.fun_sum (u := Finset.univ) fun j _ ↦
          (coeff_diff hA i j).mul (component_diff s j))

private theorem covariantSection_apply (hA : PolesWithin S A) (s : holomorphicSections S r U)
    {z : ℂ} (hz : z ∈ ambientOpen S U) (i : Fin r) :
    (covariantSection hA s).1 z i =
      deriv (fun t ↦ s.1 t i) z - (evaluatedAt hA z).mulVec (s.1 z) i := by
  unfold covariantSection
  rw [sectionOf_apply hz]

private def covariantMap (hA : PolesWithin S A) (U : Opens (puncturedLine S)) :
    Module.End ℂ (holomorphicSections S r U) where
  toFun := covariantSection hA
  map_add' s t := sections_ext fun z hz ↦ PiLp.ext fun i ↦ by
    change (covariantSection hA (s + t)).1 z i =
      (covariantSection hA s).1 z i + (covariantSection hA t).1 z i
    simp only [covariantSection_apply hA _ hz, Submodule.coe_add, Pi.add_apply, WithLp.ofLp_add,
      Matrix.mulVec_add, deriv_fun_add ((component_diff s i).differentiableAt
        ((isOpen_ambient U).mem_nhds hz)) ((component_diff t i).differentiableAt
        ((isOpen_ambient U).mem_nhds hz))]
    abel
  map_smul' c s := sections_ext fun z hz ↦ PiLp.ext fun i ↦ by
    change (covariantSection hA (c • s)).1 z i = c * (covariantSection hA s).1 z i
    simp only [covariantSection_apply hA _ hz, Submodule.coe_smul, Pi.smul_apply,
      WithLp.ofLp_smul, Matrix.mulVec_smul, smul_eq_mul, deriv_const_mul_field, mul_sub]

private def covariantDifferential (hA : PolesWithin S A) : holoPresheaf S r ⟶ holoPresheaf S r where
  app U := ModuleCat.ofHom (covariantMap hA U.unop)
  naturality {U V} h := ModuleCat.hom_ext <| LinearMap.ext fun s ↦ sections_ext fun z hz ↦ by
    change holomorphicSections S r U.unop at s
    let t := restrictSections h.unop.le s
    change (covariantSection hA t).1 z = (restrictSections h.unop.le (covariantSection hA s)).1 z
    rw [restrict_apply _ _ hz]
    apply PiLp.ext
    intro i
    have heq : t.1 =ᶠ[𝓝 z] s.1 :=
      Filter.mem_of_superset ((isOpen_ambient V.unop).mem_nhds hz) fun _ hx ↦
        restrict_apply h.unop.le s hx
    rw [covariantSection_apply hA t hz i,
      covariantSection_apply hA s (ambientOpen_mono S h.unop.le hz) i, heq.eq_of_nhds]
    congr 1
    exact (heq.fun_comp (fun v : EuclideanSpace ℂ (Fin r) ↦ v i)).deriv_eq

/-- The analytic connection de Rham data of a rational matrix connection on the punctured line:
the sheaves of holomorphic vector functions and of holomorphic vector one-forms (trivialized by
`dz`), with their restrictions, and the connection operator `f ↦ f' - A f`. Any two such data are
canonically isomorphic, since the structure pins every section and the differential. -/
@[nolint defsWithUnderscore]
public def analytic_connection_deRham_data (S : Finset ℂ) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) RationalFunctions) (hA : PolesWithin S A) :
  AnalyticConnectionDeRhamData S r A hA where
  functions := ⟨holoPresheaf S r, holo_isSheaf S r⟩
  forms := ⟨holoPresheaf S r, holo_isSheaf S r⟩
  functionSections _ := LinearEquiv.refl ℂ _
  formSections _ := LinearEquiv.refl ℂ _
  function_restriction _ _ h s _ hz := restrict_apply h s hz
  form_restriction _ _ h s _ hz := restrict_apply h s hz
  differential := ⟨covariantDifferential hA⟩
  differential_normalization U s z hz i := by
    rw [derivWithin_of_isOpen (isOpen_ambient U) hz]
    exact covariantSection_apply hA s hz i

end WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted
