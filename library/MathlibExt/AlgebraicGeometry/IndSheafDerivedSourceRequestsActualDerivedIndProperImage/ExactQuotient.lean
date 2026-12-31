/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Observations
public import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualCompactSheafSource
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Acyclic quotients detected by observations

For an acyclic complex of sheaves of vector spaces, take a family of maps to sheaves
with bounded section cardinalities. Sheafifying the quotients by the invisible
subspaces gives a single acyclic quotient through which all these maps factor.
We use surjectivity of quotient maps only on stalks.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafObservations

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf Cardinal
open CompactSupportIndSheaves
open WantedExt.AlgebraicGeometry.IndSheafSourceRequests (stalkAt)

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : TopCat.{0}}

section

variable (A : CochainComplex (OrdinarySheaf k X) ℤ)
  {B : ℤ → OrdinarySheaf k X} (φ : ∀ i, A.X i ⟶ B i)

private abbrev δ (i j : ℤ) : (A.X i).presheaf ⟶ (A.X j).presheaf := (A.d i j).hom

private abbrev obs (i : ℤ) : (A.X i).presheaf ⟶ (B i).presheaf := (φ i).hom

private abbrev K (i : ℤ) := invisible (δ A) (obs A φ) i

/-- The presheaf of quotients of the sections of `A.X i` by the sections invisible for the
differentials of `A` and the observations `φ`. -/
private def quot (i : ℤ) : X.Presheaf (ModuleCat.{0} k) where
  obj U := ModuleCat.of k ((A.X i).obj.obj U ⧸ K A φ i U.unop)
  map {U V} f := ModuleCat.ofHom ((K A φ i U.unop).mapQ (K A φ i V.unop)
    ((A.X i).obj.map f).hom fun _ hs => restrict (δ A) (obs A φ) f.unop hs)
  map_id U := by
    ext s
    exact congrArg (Submodule.mkQ _) (ConcreteCategory.congr_hom ((A.X i).obj.map_id U) s)
  map_comp f g := by
    ext s
    exact congrArg (Submodule.mkQ _) (ConcreteCategory.congr_hom ((A.X i).obj.map_comp f g) s)

/-- The quotient map from `A.X i` to the presheaf `quot A φ i`. -/
private def toQuot (i : ℤ) : (A.X i).presheaf ⟶ quot A φ i where
  app U := ModuleCat.ofHom (K A φ i U.unop).mkQ
  naturality _ _ _ := rfl

/-- The sheafification of the presheaf `quot A φ i`. -/
private abbrev Q (i : ℤ) : OrdinarySheaf k X :=
  (presheafToSheaf (Opens.grothendieckTopology X) _).obj (quot A φ i)

/-- The quotient map followed by the sheafification map. -/
private def q (i : ℤ) : A.X i ⟶ Q A φ i := ⟨toQuot A φ i ≫ toSheafify _ _⟩

/-- The map `q A φ i` is an epimorphism of sheaves. -/
private instance (i : ℤ) : Epi (q A φ i) where
  left_cancellation {Z} f g h := by
    refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ Z.property (NatTrans.ext (funext fun U =>
      ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun s => ?_)))))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) h) U) s

private lemma q_zero (i : ℤ) (U : Opens X) (s : (A.X i).obj.obj (op U))
    (hs : s ∈ K A φ i U) : (q A φ i).hom.app (op U) s = 0 :=
  (congrArg ((toSheafify _ (quot A φ i)).app (op U))
    ((Submodule.Quotient.mk_eq_zero _).mpr hs)).trans (map_zero _)

/-- The map out of `Q A φ i` induced by a map `f` to a sheaf killing all invisible sections. -/
private def desc (i : ℤ) {C : OrdinarySheaf k X} (f : A.X i ⟶ C)
    (h : ∀ U, ∀ s ∈ K A φ i U, f.hom.app (op U) s = 0) : Q A φ i ⟶ C where
  hom := sheafifyLift _
    { app U := ModuleCat.ofHom ((K A φ i U.unop).liftQ (f.hom.app U).hom (h U.unop))
      naturality _ _ a := ModuleCat.hom_ext (Submodule.linearMap_qext _
        (LinearMap.ext (ConcreteCategory.congr_hom (f.hom.naturality a)))) } C.property

/-- If `f` kills all invisible sections, then `q A φ i` followed by `desc A φ i f h` is `f`. -/
private lemma q_desc (i : ℤ) {C : OrdinarySheaf k X} (f : A.X i ⟶ C)
    (h : ∀ U, ∀ s ∈ K A φ i U, f.hom.app (op U) s = 0) : q A φ i ≫ desc A φ i f h = f :=
  Sheaf.hom_ext ((Category.assoc _ _ _).trans
    (congrArg _ (toSheafify_sheafifyLift _ _ C.property)))

/-- On stalks at `x`, `q A φ i` kills the germ of any invisible section `s` over `U ∋ x`. -/
private lemma quotient_germ (i : ℤ) (x : X) (U : Opens X) (hx : x ∈ U)
    (s : (A.X i).obj.obj (op U)) (hs : s ∈ K A φ i U) :
    (stalkAt k x).map (q A φ i) ((A.X i).presheaf.germ U x hx s) = 0 :=
  (stalkFunctor_map_germ_apply U x hx (q A φ i).hom s).trans
    ((congrArg _ (q_zero A φ i U s hs)).trans (map_zero _))

/-- If `q A φ i` kills `a` on stalks at `x`, then `a` is the germ of an invisible section. -/
private lemma exists_germ_of_quotient_zero (i : ℤ) (x : X) (a : (A.X i).presheaf.stalk x)
    (ha : (stalkAt k x).map (q A φ i) a = 0) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : (A.X i).obj.obj (op U)),
      s ∈ K A φ i U ∧ (A.X i).presheaf.germ U x hx s = a := by
  obtain ⟨U, hx, s, rfl⟩ := (A.X i).presheaf.exists_germ_eq a
  let F := stalkFunctor (ModuleCat k) x
  let e : F.obj (quot A φ i) ⟶ F.obj (Q A φ i).presheaf := F.map (toSheafify _ _)
  have : IsIso e := stalkFunctor_map_unit_toSheafify_isIso _ _ _
  have h : e ((quot A φ i).germ U x hx ((toQuot A φ i).app (op U) s)) = 0 :=
    (stalkFunctor_map_germ_apply U x hx _ _).trans
      ((stalkFunctor_map_germ_apply U x hx (q A φ i).hom s).symm.trans ha)
  obtain ⟨W, hw, f, _, h⟩ := (quot A φ i).germ_eq x hx hx _ 0
    ((ModuleCat.mono_iff_injective e).mp inferInstance (h.trans (by rw [map_zero, map_zero])))
  exact ⟨W, hw, (A.X i).obj.map f.op s,
    (Submodule.Quotient.mk_eq_zero _).mp (h.trans (map_zero _)), germ_res_apply _ f x hw s⟩

private def quotientD (i j : ℤ) : Q A φ i ⟶ Q A φ j :=
  desc A φ i (A.d i j ≫ q A φ j) fun U _ hs =>
    q_zero A φ j U _ (forward (δ A) (obs A φ) j hs)

private lemma comm (i j : ℤ) : q A φ i ≫ quotientD A φ i j = A.d i j ≫ q A φ j :=
  q_desc A φ i _ _

private def quotientComplex : CochainComplex (OrdinarySheaf k X) ℤ where
  X := Q A φ
  d := quotientD A φ
  shape i j hij := by
    apply (cancel_epi (q A φ i)).mp
    rw [comm, A.shape _ _ hij, zero_comp, comp_zero]
  d_comp_d' i j l _ _ := by
    apply (cancel_epi (q A φ i)).mp
    rw [← Category.assoc, comm, Category.assoc, comm, ← Category.assoc,
      A.d_comp_d, zero_comp, comp_zero]

private def projection : A ⟶ quotientComplex A φ where
  f := q A φ
  comm' i j _ := comm A φ i j

private lemma comm_apply (i j : ℤ) (x : X) (a : (stalkAt k x).obj (A.X i)) :
    (stalkAt k x).map (quotientD A φ i j) ((stalkAt k x).map (q A φ i) a) =
      (stalkAt k x).map (q A φ j) ((stalkAt k x).map (A.d i j) a) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, comm]

private lemma correct (i j : ℤ) (x : X) (a : (stalkAt k x).obj (A.X i))
    (ha : (stalkAt k x).map (q A φ j) ((stalkAt k x).map (A.d i j) a) = 0) :
    ∃ b : (stalkAt k x).obj (A.X i), (stalkAt k x).map (q A φ i) b = 0 ∧
      (stalkAt k x).map (A.d i j) b = (stalkAt k x).map (A.d i j) a := by
  obtain ⟨U, hx, s, hs, he⟩ := exists_germ_of_quotient_zero A φ j x _ ha
  obtain ⟨W, hw, t, ht, h⟩ :=
    stalk_primitive (δ A) (obs A φ) (i := i) (j := j) x hx hs a he.symm
  exact ⟨_, quotient_germ A φ i x W hw t ht, h.trans he⟩

private lemma quotient_acyclic (hA : A.Acyclic) : (quotientComplex A φ).Acyclic := by
  intro i
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  let F := stalkAt k x
  let l := (ComplexShape.up ℤ).prev i
  let j := (ComplexShape.up ℤ).next i
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  change F.map (quotientD A φ i j) z = 0 at hz
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (F.map (q A φ i))).mp inferInstance z
  have h := (comm_apply A φ i j x a).symm.trans
    ((congrArg (fun u => F.map (quotientD A φ i j) u) ha).trans hz)
  obtain ⟨b, hb, he⟩ := correct A φ i j x a h
  have hc : F.map (A.d i j) (a - b) = 0 := by
    rw [map_sub, he, sub_self]
  obtain ⟨c, hc'⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (ShortComplex.Exact.map (hA i) F) (a - b) hc
  change F.map (A.d l i) c = a - b at hc'
  refine ⟨F.map (q A φ l) c, ?_⟩
  refine (comm_apply A φ l i x c).trans ?_
  rw [hc', map_sub, hb, sub_zero, ha]

end

section

variable {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (ho : #(Opens X) ≤ μ)

/-- A sheaf of vector spaces whose stalks have size at most `2 ^ μ` has at most
`2 ^ μ` sections on each open if `μ` is infinite and bounds the number of points. -/
public lemma mk_sections_le (hμ : ℵ₀ ≤ μ) (hx : #X ≤ μ) (F : OrdinarySheaf k X)
    (h : ∀ x, #((stalkAt k x).obj F) ≤ 2 ^ μ) (U : Opens X) :
    #(F.obj.obj (op U)) ≤ 2 ^ μ := by
  let g : F.obj.obj (op U) → ∀ x : U, F.presheaf.stalk x.val :=
    fun s x => F.presheaf.germ U x.val x.property s
  refine le_trans (mk_le_of_injective (f := g) ?_)
    (mk_pi_le_two_power hμ ((mk_subtype_le _).trans hx) (fun x => h x.val))
  intro s t e
  exact section_ext F U s t fun x h => congrFun e ⟨x, h⟩

include hμ ho in
private lemma mk_stalk_of_epi {F G : OrdinarySheaf k X} (p : F ⟶ G) [Epi p] (x : X)
    (h : ∀ (U : Opens X) (hx : x ∈ U),
      #(Set.range fun s => (stalkAt k x).map p (F.presheaf.germ U x hx s)) ≤ 2 ^ μ) :
    #((stalkAt k x).obj G) ≤ 2 ^ μ := by
  let I := {U : Opens X // x ∈ U}
  let E (i : I) := Set.range fun s =>
    (stalkAt k x).map p (F.presheaf.germ i.val x i.property s)
  let g : (Σ i, ↥(E i)) → (stalkAt k x).obj G := fun z => z.2.val
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective ((stalkAt k x).map p)).mp inferInstance y
    obtain ⟨U, hx, s, rfl⟩ := F.presheaf.exists_germ_eq t
    exact ⟨⟨⟨U, hx⟩, _, s, rfl⟩, rfl⟩
  apply (mk_le_of_surjective hg).trans
  rw [mk_sigma]
  apply (sum_le_sum (fun i : I => #(E i)) (fun _ => 2 ^ μ) (fun i => h i.val i.property)).trans
  rw [sum_const']
  exact mul_le_of_le (hμ.trans (cantor μ).le)
    (((mk_subtype_le _).trans ho).trans (cantor μ).le) le_rfl

include hμ ho in
/-- On a space with at most `μ` opens, for infinite `μ`, at most `2 ^ μ` sections on
each open suffice to bound every stalk by `2 ^ μ`. -/
public lemma mk_stalk_le (F : OrdinarySheaf k X)
    (h : ∀ U, #(F.obj.obj (op U)) ≤ 2 ^ μ) (x : X) : #((stalkAt k x).obj F) ≤ 2 ^ μ :=
  mk_stalk_of_epi hμ ho (𝟙 F) x fun U _ => mk_range_le.trans (h U)

include hμ ho in
/-- For infinite `μ` bounding the opens, any family of observations of an acyclic complex
of sheaves of vector spaces into sheaves with at most `2 ^ μ` sections per open factors
degreewise through one termwise epimorphism to an acyclic complex with all stalks of
size at most `2 ^ μ`. -/
public theorem exists_acyclic_quotient (A : CochainComplex (OrdinarySheaf k X) ℤ)
    (hA : A.Acyclic) {B : ℤ → OrdinarySheaf k X} (φ : ∀ i, A.X i ⟶ B i)
    (hB : ∀ i U, #((B i).obj.obj (op U)) ≤ 2 ^ μ) :
    ∃ (Q : CochainComplex (OrdinarySheaf k X) ℤ) (p : A ⟶ Q),
      Q.Acyclic ∧ (∀ i, Epi (p.f i)) ∧ (∀ i x, #((stalkAt k x).obj (Q.X i)) ≤ 2 ^ μ) ∧
      ∀ i, ∃ f : Q.X i ⟶ B i, p.f i ≫ f = φ i := by
  refine ⟨quotientComplex A φ, projection A φ, quotient_acyclic A φ hA,
    fun i => inferInstanceAs (Epi (q A φ i)), ?_, ?_⟩
  · intro i x
    apply mk_stalk_of_epi hμ ho (q A φ i)
    intro U hx
    apply mk_range_le_two_power (δ A) (obs A φ) (i := i) (U := U) hμ ho hB
    intro s t hst
    have hz := quotient_germ A φ i x U hx (s - t) hst
    rw [map_sub, map_sub, sub_eq_zero] at hz
    exact hz
  · exact fun i => ⟨_, q_desc A φ i (φ i) fun _ _ hs => observed (δ A) (obs A φ) hs⟩

end

end MathlibExt.AlgebraicGeometry.IndSheafObservations
