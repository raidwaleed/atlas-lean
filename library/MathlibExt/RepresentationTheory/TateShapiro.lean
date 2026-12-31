/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import MathlibExt.RepresentationTheory.Homological.TateCohomology.CoindLowDegree
import MathlibExt.RepresentationTheory.Homological.TateCohomology.CoindNegative
import MathlibExt.RepresentationTheory.Homological.TateCohomology.FiniteIndexChangeOfGroup

/-!
# Shapiro's lemma for Tate cohomology

For a commutative ring `k`, a finite group `G`, and a subgroup `H`, coinduction induces natural
isomorphisms on Tate cohomology in every integer degree `n` commuting with connecting
homomorphisms and agreeing with ordinary group-cohomology Shapiro in positive degrees (established
by dimension shifting from positive degrees via projective presentations).

## References

* [J. S. Milne, *Class Field Theory* (Ch. II, §3, p. 79)][milne2020classfield]
  (not read; unverified).
-/

universe u

namespace MathlibExt.RepresentationTheory.TateShapiroWanted

open CategoryTheory

noncomputable section

open Limits Rep TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

-- Point masses generate the representation coinduced from the trivial subgroup.
open Classical in
private def singleOne (B : Rep.{u} k (⊥ : Subgroup G)) : B →ₗ[k] coind (⊥ : Subgroup G).subtype B :=
  (LinearMap.single k (fun _ : G => ↑B) (1 : G)).codRestrict (B.ρ.coindV (⊥ : Subgroup G).subtype)
    fun b (h : (⊥ : Subgroup G)) x => by simp [Subsingleton.elim h 1]

-- In the coinvariants every point mass may be translated back to the identity.
-- Its coefficient there is the sum of the values of the original function.
private lemma ker_norm_bot (B : Rep.{u} k (⊥ : Subgroup G))
    (f : coind (⊥ : Subgroup G).subtype B) (hf : (coind _ B).ρ.norm f = 0) :
    f ∈ Representation.Coinvariants.ker (coind (⊥ : Subgroup G).subtype B).ρ := by
  classical
  let A := coind (⊥ : Subgroup G).subtype B
  have expand : f = ∑ g : G, A.ρ g⁻¹ (singleOne B (f.1 g)) := by
    apply Subtype.ext
    funext x
    change f.1 x = (∑ g : G, A.ρ g⁻¹ (singleOne B (f.1 g)) : B.ρ.coindV _).1 x
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    change f.1 x = ∑ g : G, Pi.single (M := fun _ : G => ↑B) 1 (f.1 g) (x * g⁻¹)
    simp [Pi.single_apply, mul_inv_eq_one]
  have hs : ∑ g : G, f.1 g = 0 := by
    have e := congrArg (fun z : A => z.1 1) hf
    simp only [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply] at e
    change (∑ g : G, f.1 (1 * g)) = 0 at e
    simpa using e
  change f ∈ Representation.Coinvariants.ker A.ρ
  rw [← Representation.Coinvariants.mk_eq_zero, expand, map_sum]
  simp only [Representation.Coinvariants.mk_self_apply]
  rw [← map_sum, ← map_sum, hs, map_zero, map_zero]

private lemma negOne_vanish (B : Rep.{u} k (⊥ : Subgroup G)) :
    IsZero (tateCohomology (coind (⊥ : Subgroup G).subtype B) (-1)) := by
  let A := coind (⊥ : Subgroup G).subtype B
  let S := ShortComplex.mk (groupHomology.d₁₀ A) A.norm.asHom.toModuleCatHom (Rep.comp_eq_zero A)
  have e : (tateComplex A).sc' (-2) (-1) 0 ≅ S :=
    ShortComplex.isoMk (groupHomology.chainsIso₁ A) (groupHomology.chainsIso₀ A)
      (groupCohomology.cochainsIso₀ A) (groupHomology.comp_d₁₀_eq A) (by
        change _ = A.tateNorm ≫ (groupCohomology.cochainsIso₀ A).hom
        simp only [Rep.tateNorm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl)
  have hS : S.Exact := (ShortComplex.moduleCat_exact_iff S).2 fun x hx =>
    (groupHomology.range_d₁₀_eq_coinvariantsKer A).ge (ker_norm_bot B x hx)
  exact (S.exact_iff_isZero_homology.1 hS).of_iso
    ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
      ShortComplex.homologyMapIso e)

private lemma zero_vanish {T : Type u} [Group T] [Fintype T] [Subsingleton T] (B : Rep.{u} k T) :
    IsZero (tateCohomology B 0) := by
  refine .of_iso ((zeroSC B).exact_iff_isZero_homology.1 ?_) (zeroBridge B)
  exact (ShortComplex.moduleCat_exact_iff _).2 fun b _ => ⟨b, show B.ρ.norm b = b by
    simp [Representation.norm, Fintype.sum_subsingleton _ (1 : T)]⟩

private lemma bot_vanish (B : Rep.{u} k (⊥ : Subgroup G)) (n : ℤ) :
    IsZero (tateCohomology (coind (⊥ : Subgroup G).subtype B) n) := by
  classical
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact (zero_vanish B).of_iso (coindIsoZero _ B)
    | succ n =>
      exact (isZero_groupCohomology_succ_of_subsingleton B n).of_iso
        (TateCohomology.coindIso _ B (n + 1) ≪≫ (isoGroupCohomology (n + 1)).app B)
  | negSucc n =>
    cases n with
    | zero => exact negOne_vanish B
    | succ n =>
      exact (isZero_groupHomology_succ_of_subsingleton B n).of_iso
        (coindIsoNeg _ B (n + 1) ≪≫ (isoGroupHomology _ (n + 1) rfl).app B)

-- The counit from a coinduced representation splits over a projective object.
private lemma projective_vanish (P : Rep.{u} k G) [Projective P] (n : ℤ) :
    IsZero (tateCohomology P n) := by
  classical
  let adj := coindResAdjunction k (⊥ : Subgroup G)
  have hpEpi : Epi (adj.counit.app P) := adj.counit_epi_of_R_faithful P
  have hpSplit := IsSplitEpi.mk' ⟨_, Projective.factorThru_comp (𝟙 P) (adj.counit.app P)⟩
  exact (bot_vanish _ n).of_epi ((tateCohomologyFunctor n).map (adj.counit.app P))

-- Use a projective presentation, without assuming the choice of presentation is functorial.
private abbrev cover (A : Rep.{u} k G) : ShortComplex (Rep k G) :=
  ShortComplex.mk _ _ (kernel.condition (Projective.π A))

omit [Fintype G] in
private lemma cover_exact (A : Rep.{u} k G) : (cover A).ShortExact where
  exact := ShortComplex.exact_kernel _

private def coverLift (A : Rep.{u} k G) {S : ShortComplex (Rep k G)} (hs : S.ShortExact)
    (f : A ⟶ S.X₃) : cover A ⟶ S := by
  have hgEpi := hs.epi_g
  have hfMono := hs.mono_f
  have hb := Projective.factorThru_comp (Projective.π A ≫ f) S.g
  exact ⟨hs.exact.lift ((cover A).f ≫ Projective.factorThru _ S.g) (by simp [hb]), _, f,
    hs.exact.lift_f _ _, hb⟩

private lemma delta_isIso {S : ShortComplex (Rep.{u} k G)} (hs : S.ShortExact)
    (hp : Projective S.X₂) (n : ℤ) : IsIso (δ hs n) :=
  ShortComplex.SnakeInput.isIso_δ _ (projective_vanish S.X₂ n)
    (projective_vanish S.X₂ (n + 1))

variable (H : Subgroup G) [Fintype H]

private abbrev coindF := coindFunctor.{u} k H.subtype
private abbrev subTate (n : ℤ) := tateCohomologyFunctor (R := k) (G := H) n
private abbrev coindTate (n : ℤ) := coindF (k := k) H ⋙ tateCohomologyFunctor (R := k) (G := G) n
private abbrev Comparison (n : ℤ) := coindTate (k := k) H n ≅ subTate (k := k) H n

private abbrev mappedδ {S : ShortComplex (Rep.{u} k H)} (hs : S.ShortExact) (n : ℤ) :=
  δ (hs.map_of_exact (coindF H)) n

omit [Fintype G] in
private lemma cover_iso (A : Rep.{u} k H) (n : ℤ) : IsIso (δ (cover_exact A) n) :=
  delta_isIso _ (Projective.projective_over _) n

omit [Fintype H] in
private lemma mapped_cover_iso (A : Rep.{u} k H) (n : ℤ) : IsIso (mappedδ H (cover_exact A) n) := by
  classical
  apply delta_isIso
  exact (coindResAdjunction k H).map_projective _ (Projective.projective_over A)

-- Transport the comparison on the kernel back along the two connecting isomorphisms.
private def downApp (n : ℤ) (e : Comparison (k := k) H (n + 1)) (A : Rep.{u} k H) :
    (coindTate H n).obj A ≅ (subTate H n).obj A :=
  @asIso _ _ _ _ _ (mapped_cover_iso H A n) ≪≫ e.app (cover A).X₁ ≪≫
    (@asIso _ _ _ _ _ (cover_iso H A n)).symm

private lemma downApp_fac (n : ℤ) (e : Comparison (k := k) H (n + 1)) (A : Rep.{u} k H) :
    (downApp H n e A).hom ≫ δ (cover_exact A) n =
      mappedδ H (cover_exact A) n ≫ e.hom.app (cover A).X₁ := by
  simp [downApp]

-- Lift a map to the last term of any short exact sequence. Naturality upstairs then gives
-- both naturality of the comparison downstairs and compatibility with that sequence.
private lemma downApp_square (n : ℤ) (e : Comparison (k := k) H (n + 1)) {A : Rep.{u} k H}
    {S : ShortComplex (Rep k H)} (hs : S.ShortExact) (f : A ⟶ S.X₃) :
    (coindTate H n).map f ≫ mappedδ H hs n ≫ e.hom.app S.X₁ =
      (downApp H n e A).hom ≫ (subTate H n).map f ≫ δ hs n := by
  let l := coverLift A hs f
  have h₁ : mappedδ H (cover_exact A) n ≫ (coindTate H (n + 1)).map l.τ₁ =
      (coindTate H n).map f ≫ mappedδ H hs n :=
    δ_naturality _ _ ((coindF H).mapShortComplex.map l) n
  have h₂ : δ (cover_exact A) n ≫ (subTate H (n + 1)).map l.τ₁ = (subTate H n).map f ≫ δ hs n :=
    δ_naturality _ _ l n
  rw [← Category.assoc, ← h₁, Category.assoc, e.hom.naturality, ← h₂,
    ← reassoc_of% (downApp_fac H n e A)]

private def down (n : ℤ) (e : Comparison (k := k) H (n + 1)) : Comparison (k := k) H n :=
  NatIso.ofComponents (downApp H n e) fun {A B} f => by
    have hδIso := cover_iso H B n
    apply (cancel_mono (δ (cover_exact B) n)).1
    rw [Category.assoc, downApp_fac, Category.assoc]
    exact downApp_square H n e (cover_exact B) f

private abbrev Compatible (n : ℤ) (a : Comparison (k := k) H n)
    (b : Comparison (k := k) H (n + 1)) :=
  ∀ (S : ShortComplex (Rep.{u} k H)) (hs : S.ShortExact),
    mappedδ H hs n ≫ b.hom.app S.X₁ = a.hom.app S.X₃ ≫ δ hs n

private lemma down_compatible (n : ℤ) (e : Comparison (k := k) H (n + 1)) :
    Compatible H n (down H n e) e := fun S hs => by
  have h := downApp_square H n e hs (𝟙 S.X₃)
  rwa [(coindTate H n).map_id, (subTate H n).map_id, Category.id_comp, Category.id_comp] at h

-- Replace the norm by zero. The resulting complex maps to either Tate complex by using
-- zero on chains and the appropriate comparison on cochains.
private def separated (A : Rep.{u} k G) : CochainComplex.ConnectData
    (groupHomology.inhomogeneousChains A) (groupCohomology.inhomogeneousCochains A) where
  d₀ := 0
  comp_d₀ := comp_zero
  d₀_comp := zero_comp

/-- For a commutative ring `k` and a group `G`, the functor sending a `k`-linear representation of
`G` to its inhomogeneous chains and cochains, connected by the zero map. -/
private def sepFunctor : Rep.{u} k G ⥤ CochainComplex (ModuleCat k) ℤ where
  obj A := (separated A).cochainComplex
  map f := (separated _).map (separated _) (groupHomology.chainsMap (.id G) f)
    (groupCohomology.cochainsMap (.id G) f) (by simp [separated])
  map_comp f g := by
    simp [CochainComplex.ConnectData.map_comp_map, ← groupHomology.chainsMap_comp]
    rfl

/-- For a commutative ring `k` and a group `G`, `sepFunctor` sends zero maps to zero. -/
private instance sepFunctor_preservesZeroMorphisms :
    (sepFunctor (k := k) (G := G)).PreservesZeroMorphisms where
  map_zero A B := by
    ext (i | i) : 1
    exacts [rfl, HomologicalComplex.congr_hom (groupHomology.chainsMap_zero (.id G)) i]

omit [Fintype G] in
/-- For a commutative ring `k` and a group `G`, `sepFunctor` sends every short exact sequence of
`k`-linear representations of `G` to a short exact sequence of complexes. -/
private lemma sepFunctor_exact {S : ShortComplex (Rep.{u} k G)} (hs : S.ShortExact) :
    (S.map sepFunctor).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  rintro (i | i)
  · exact groupCohomology.map_cochainsFunctor_eval_shortExact hs i
  · exact groupHomology.map_chainsFunctor_eval_shortExact hs i

/-- Let `k` be a commutative ring, `φ : K →* G` a homomorphism of groups with `K` finite, `F` a
functor from `k`-linear representations of `K` to those of `G`, and `η` a natural transformation
from `F` followed by restriction along `φ` to the identity. This is the natural map from
`sepFunctor` of `F.obj A` to the Tate complex of `A`, zero on chains and induced by `φ` and `η` on
cochains. -/
private def toTate {K : Type u} [Group K] [Fintype K] (φ : K →* G) (F : Rep.{u} k K ⥤ Rep k G)
    (η : F ⋙ resFunctor φ ⟶ 𝟭 _) : F ⋙ sepFunctor ⟶ tateComplexFunctor k K where
  app A := (separated _).map (tateComplexConnectData A) 0
    (groupCohomology.cochainsMap φ (η.app A)) (by simp [separated])
  naturality A B f := by
    ext (i | i) : 1
    · exact HomologicalComplex.congr_hom (congrArg (groupCohomology.cochainsMap φ)
        (η.naturality f)) i
    · exact comp_zero.trans zero_comp.symm

omit [Fintype G] in
/-- Let `k` be a commutative ring, `φ : K →* G` a homomorphism of groups with `K` finite, and `F`
and `η` as in `toTate`. For a natural number `n ≠ 0`, the map `toTate φ F η` induces on homology in
degree `n` the map `groupCohomology.map` of `φ` and `η`, under the identifications of both sides
with group cohomology. -/
private lemma toTate_homology {K : Type u} [Group K] [Fintype K] (φ : K →* G)
    (F : Rep.{u} k K ⥤ Rep k G) (η : F ⋙ resFunctor φ ⟶ 𝟭 _) (A : Rep k K) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap ((toTate φ F η).app A) (n : ℤ) =
      ((separated (F.obj A)).homologyIsoPos n _ rfl).hom ≫ groupCohomology.map φ (η.app A) n ≫
        ((isoGroupCohomology n).app A).inv :=
  CochainComplex.ConnectData.homologyMap_map_of_eq_succ _ _ _ _ (by simp [separated]) n _ rfl

private def positive (n : ℕ) [NeZero n] : Comparison (k := k) H n :=
  NatIso.ofComponents (fun A => TateCohomology.coindIso H A n)
    (fun f => TateCohomology.coindIso_hom_naturality H f n)

-- Both comparisons act on short exact sequences of complexes. In positive degrees the first
-- is invertible and the second is evaluation, so their ratio commutes with the boundary.
open HomologicalComplex in
private lemma positive_compatible (n : ℕ) [NeZero n] :
    Compatible H (n : ℤ) (positive (k := k) H n) (positive H (n + 1)) := by
  intro S hs
  let t := toTate (k := k) (.id G) (𝟭 _) (𝟙 _)
  let ev := toTate H.subtype (coindF (k := k) H) (resCoindAdjunction k H.subtype).counit
  have ht (A : Rep k G) (m : ℕ) [NeZero m] : homologyMap (t.app A) (m : ℤ) =
      ((separated A).homologyIsoPos m _ rfl).hom ≫ ((isoGroupCohomology m).app A).inv :=
    (toTate_homology _ _ _ A m).trans (by erw [groupCohomology.map_id, Category.id_comp]; rfl)
  have hev (A : Rep k H) (m : ℕ) [NeZero m] : homologyMap (t.app (coind H.subtype A)) (m : ℤ) ≫
      (positive H m).hom.app A = homologyMap (ev.app A) (m : ℤ) := by
    have h := ht (coind H.subtype A) m
    have h' := toTate_homology H.subtype _ (resCoindAdjunction k H.subtype).counit A m
    refine (congrArg (· ≫ (TateCohomology.coindIso H A m).hom) h).trans (.trans ?_ h'.symm)
    simp only [TateCohomology.coindIso, Iso.trans_hom, Iso.symm_hom,
      groupCohomology.coindIso_hom_eq]
    exact (Category.assoc ..).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc ..))
  have hX := hs.map_of_exact (coindF H)
  have hi := HomologySequence.δ_naturality ((S.map (coindF H)).mapNatTrans t)
    (sepFunctor_exact hX) (map_tateComplexFunctor_shortExact hX) (n : ℤ) (n + 1) rfl
  have he := HomologySequence.δ_naturality (S.mapNatTrans ev)
    (sepFunctor_exact hX) (map_tateComplexFunctor_shortExact hs) (n : ℤ) (n + 1) rfl
  have hu : IsIso (homologyMap (t.app (coind H.subtype S.X₃)) (n : ℤ)) := by
    rw [ht]; exact IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_inv _)
  apply (cancel_epi (homologyMap (t.app (coind H.subtype S.X₃)) (n : ℤ))).1
  erw [← Category.assoc, ← hi, Category.assoc, hev S.X₁ (n + 1), he,
    ← Category.assoc _ _ (δ hs n), hev S.X₃ n]
  rfl

/-- For a commutative ring `k`, a finite group `G` and a subgroup `H`, the comparison in degree
`-(m + 1)`, obtained by shifting the degree-one comparison down `m + 2` times. -/
private def negative : (m : ℕ) → Comparison (k := k) H (.negSucc m)
  | 0 => down H (-1) (down H 0 (positive H 1))
  | m + 1 => down H (.negSucc (m + 1)) (negative m)

-- Use the ordinary Shapiro comparison above zero and dimension shifting everywhere else.
private def family : (n : ℤ) → Comparison (k := k) H n
  | .ofNat 0 => down H 0 (positive H 1)
  | .ofNat (m + 1) => positive H (m + 1)
  | .negSucc m => negative H m

private lemma family_compatible : (n : ℤ) → Compatible H n (family (k := k) H n) (family H (n + 1))
  | .ofNat 0 => down_compatible H 0 (positive H 1)
  | .ofNat (m + 1) => positive_compatible H (m + 1)
  | .negSucc 0 => down_compatible H (.negSucc 0) (family H (.ofNat 0))
  | .negSucc (m + 1) => down_compatible H (.negSucc (m + 1)) (family H (.negSucc m))

end

open Classical in
/-- **Shapiro's lemma for Tate cohomology.** For a commutative ring `k`, a finite group `G`
and a subgroup `H`, coinduction gives isomorphisms
`sh : tateCohomology (Rep.coind H.subtype A) n ≅ tateCohomology A n`
for every `k`-linear representation `A` of `H` and every integer `n`. They are natural in `A`,
commute with the connecting homomorphisms of short exact sequences, and agree in positive
degrees with `groupCohomology.coindIso` through `TateCohomology.isoGroupCohomology`.
Since `H` has finite index, `Rep.indCoindIso` also identifies coinduction with induction.

Source: [J. S. Milne, *Class Field Theory*, version 4.03 (2020)
(Ch. II, §3, p. 79)][milne2020classfield] (not read; unverified). -/
public theorem shapiro (k G : Type u) [CommRing k] [Group G] [Fintype G]
    (H : Subgroup G) :
    ∃ sh : ∀ n : ℤ,
      Rep.coindFunctor.{u} k H.subtype ⋙ tateCohomologyFunctor (R := k) (G := G) n ≅
        tateCohomologyFunctor (R := k) (G := H) n,
      (∀ (S : ShortComplex (Rep.{u} k H)) (hS : S.ShortExact) (n : ℤ),
        TateCohomology.δ (hS.map_of_exact (Rep.coindFunctor k H.subtype)) n ≫
            ((sh (n + 1)).app S.X₁).hom =
          ((sh n).app S.X₃).hom ≫ TateCohomology.δ hS n) ∧
      (∀ (A : Rep.{u} k H) (n : ℕ) [NeZero n],
        ((sh n).app A).hom ≫
            ((TateCohomology.isoGroupCohomology (R := k) (G := H) n).app A).hom =
          ((TateCohomology.isoGroupCohomology (R := k) (G := G) n).app
            (Rep.coind H.subtype A)).hom ≫ (groupCohomology.coindIso A n).hom) := by
  classical
  refine ⟨family H, fun S hS n => family_compatible H n S hS, ?_⟩
  intro A n hn
  obtain _ | n := n
  · exact (NeZero.ne 0 rfl).elim
  exact TateCohomology.coindIso_hom_comp_isoGroupCohomology_hom H A (n + 1)

end MathlibExt.RepresentationTheory.TateShapiroWanted
