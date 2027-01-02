/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ShortComplex.LiftFiberNaturality
public import MathlibExtTest.Algebra.Homology.HomologyExtensionObstructionTests
meta import Lean.Elab.Tactic.Omega

/-!
# Actual lift-fiber transport from the order-two to the order-four sequence

Use lifted integer modules in universe one. The map
(ℤ--2→ℤ→ℤ/2) → (ℤ--4→ℤ→ℤ/4) has components
(identity, multiplication by two, inclusion of ℤ/2 as 2ℤ/4).
Both short exact sequences are earned and nonsplit. The map on middle
terms sends the affine lift with integer value3 to the lift with value6.
The dual map sends an extension with value2 modulo4 to value0.

The client also consumes the native based-fiber functor and its identity
and composition laws, domain precomposition and mixed coherence.
A domain map of multiplication by three gives the same integer18 on both
actual transport routes. No desired square, Ext or flatness premise is supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ShortComplex CategoryTheory.ShortComplex.ShortExact
open MathlibExtTest.HomologyExtensionObstruction

namespace MathlibExtTest.LiftFiberNaturality

private abbrev S := coefficients
private theorem hS : S.ShortExact := coefficients_exact
private abbrev unit4 : Four := ULift.up (1 : ZMod 4)

private def quadruple : Z ⟶ Z := double ≫ double

private def modFourAdd : Z →+ Four where
  toFun z := ULift.up (z.down : ZMod 4)
  map_zero' := rfl
  map_add' x y := ULift.ext (Int.cast_add x.down y.down)

private def modFour : Z ⟶ Four := ModuleCat.ofHom modFourAdd.toIntLinearMap

private lemma quadruple_apply (z : Z) :
    quadruple.hom z = ULift.up (4 * z.down) := by
  apply ULift.ext
  change (z.down + z.down) + (z.down + z.down) = 4 * z.down
  omega

private lemma modFour_apply (z : Z) :
    modFour.hom z = ULift.up (z.down : ZMod 4) := rfl

private lemma quadruple_modFour : quadruple ≫ modFour = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply,
    quadruple_apply, modFour_apply]
  apply ULift.ext
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * z.down) 4).2 ⟨z.down, rfl⟩

private lemma quadruple_mono : Mono quadruple := by
  letI : Mono double := double_mono
  change Mono (double ≫ double)
  infer_instance

private lemma modFour_epi : Epi modFour := by
  apply (ModuleCat.epi_iff_surjective modFour).mpr
  intro y
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective y.down
  exact ⟨ULift.up z, (modFour_apply (ULift.up z)).trans (ULift.ext hz)⟩

private abbrev T := ShortComplex.mk quadruple modFour quadruple_modFour

private theorem hT : T.ShortExact where
  exact := by
    apply (ShortComplex.moduleCat_exact_iff T).mpr
    intro z hz
    have hc : (z.down : ZMod 4) = 0 :=
      (congrArg ULift.down (modFour_apply z)).symm.trans (congrArg ULift.down hz)
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.down 4).mp hc
    refine ⟨ULift.up a, ?_⟩
    apply ULift.ext
    exact (congrArg ULift.down (quadruple_apply (ULift.up a))).trans ha.symm
  mono_f := quadruple_mono
  epi_g := modFour_epi

private lemma int_smul_unit (n : ℤ) : n • oneZ = ULift.up n := by
  have h := map_zsmul (AddEquiv.ulift : Z ≃+ ℤ) n oneZ
  change (n • oneZ).down = n • (1 : ℤ) at h
  apply ULift.ext
  change (n • oneZ).down = n
  exact h.trans (by rw [zsmul_eq_mul, mul_one, Int.cast_id])

private lemma integer_hom_ext {M : C} (f g : Z ⟶ M)
    (h : f.hom oneZ = g.hom oneZ) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hz : z = z.down • oneZ := (int_smul_unit z.down).symm
  calc
    f.hom z = f.hom (z.down • oneZ) := congrArg f.hom hz
    _ = z.down • f.hom oneZ := map_zsmul f.hom.toAddMonoidHom z.down oneZ
    _ = z.down • g.hom oneZ := congrArg (fun y : M => z.down • y) h
    _ = g.hom (z.down • oneZ) := (map_zsmul g.hom.toAddMonoidHom z.down oneZ).symm
    _ = g.hom z := congrArg g.hom hz.symm

private lemma right_square : double ≫ modFour = residue ≫ includeTwo :=
  integer_hom_ext _ _ (by rfl)

private def φ : S ⟶ T := ShortComplex.homMk (𝟙 Z) double includeTwo
  (by simp only [T, quadruple, Category.id_comp])
  right_square

private lemma reverse_right_square : (𝟙 Z) ≫ residue = modFour ≫ reduceFour :=
  integer_hom_ext _ _ (by rfl)

private def ψ : T ⟶ S := ShortComplex.homMk double (𝟙 Z) reduceFour
  (by simp only [T, quadruple, Category.comp_id])
  reverse_right_square

private lemma no_section_of_torsion {M : C} (g : Z ⟶ M) (x : M)
    (hx : x ≠ 0) (n : ℕ) (hn : n ≠ 0) (ht : n • x = 0) :
    ¬ ∃ s : M ⟶ Z, s ≫ g = 𝟙 M := by
  rintro ⟨s, hs⟩
  have hv : n • s.hom x = 0 :=
    (map_nsmul s.hom n x).symm.trans ((congrArg s.hom ht).trans s.hom.map_zero)
  have hdown := congrArg ULift.down hv
  change n • (s.hom x).down = (0 : ℤ) at hdown
  have hm : (n : ℤ) * (s.hom x).down = 0 := by
    simpa only [nsmul_eq_mul] using hdown
  have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hz : s.hom x = 0 := ULift.ext ((mul_eq_zero.mp hm).resolve_left hn')
  have hc := ConcreteCategory.congr_hom hs x
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hc
  exact hx (hc.symm.trans ((congrArg g.hom hz).trans g.hom.map_zero))

private lemma source_nonsplit : ¬ ∃ s : N ⟶ Z, s ≫ residue = 𝟙 N :=
  no_section_of_torsion residue oneN
    (fun h => one_ne_zero (congrArg ULift.down h)) 2 (by decide)
    (by apply ULift.ext; decide)

private lemma target_nonsplit : ¬ ∃ s : Four ⟶ Z, s ≫ modFour = 𝟙 Four :=
  no_section_of_torsion modFour unit4
    (fun h => (by decide : (1 : ZMod 4) ≠ 0) (congrArg ULift.down h)) 4 (by decide)
    (by apply ULift.ext; decide)

private abbrev sourceLift := liftEquiv hS (𝟙 Z) (𝟙 Z)
private abbrev transportedLift := liftFiberMap φ (𝟙 Z) sourceLift
private def triple : Z ⟶ Z := double + 𝟙 Z
private abbrev targetExtension := extensionEquiv hT modFour (𝟙 Four)
private abbrev pulledExtension := extensionFiberMap φ modFour targetExtension

private lemma source_lift_map : sourceLift.val = triple := by
  have h : sourceLift.val = ((𝟙 Z) ≫ double) + 𝟙 Z :=
    liftEquiv_val hS (𝟙 Z) (𝟙 Z)
  exact h.trans (congrArg (fun f : Z ⟶ Z => f + 𝟙 Z) (Category.id_comp double))

private lemma triple_apply (z : Z) :
    triple.hom z = ULift.up (z.down + z.down + z.down) := by
  change ModuleCat.Hom.hom (double + (𝟙 Z) : Z ⟶ Z) z = _
  rw [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_id, LinearMap.id_apply,
    double_apply] <;> rfl

private lemma source_lift_apply (z : Z) :
    sourceLift.val.hom z = ULift.up (z.down + z.down + z.down) :=
  (congrArg (fun f : Z ⟶ Z => f.hom z) source_lift_map).trans (triple_apply z)

private lemma source_lift_value : sourceLift.val.hom oneZ = ULift.up (3 : ℤ) := by
  exact (source_lift_apply oneZ).trans (ULift.ext (by decide : (1 : ℤ) + 1 + 1 = 3))

private lemma double_unit : double.hom oneZ = ULift.up (2 : ℤ) :=
  (double_apply oneZ).trans (ULift.ext (by decide : (1 : ℤ) + 1 = 2))

private lemma transported_lift_value : transportedLift.val.hom oneZ = ULift.up (6 : ℤ) := by
  change double.hom (sourceLift.val.hom oneZ) = _
  exact (congrArg double.hom source_lift_value).trans
    ((double_apply (ULift.up (3 : ℤ) : Z)).trans (ULift.ext (by decide : (3 : ℤ) + 3 = 6)))

private lemma target_extension_readout (z : Z) :
    targetExtension.val.hom z = ULift.up ((z.down : ZMod 4) + (z.down : ZMod 4)) := by
  have h : targetExtension.val = (modFour ≫ 𝟙 Four) + modFour :=
    extensionEquiv_val hT modFour (𝟙 Four)
  have hm : targetExtension.val = modFour + modFour :=
    h.trans (congrArg (fun f : Z ⟶ Four => f + modFour) (Category.comp_id modFour))
  apply (congrArg (fun f : Z ⟶ Four => f.hom z) hm).trans
  rw [ModuleCat.hom_add, LinearMap.add_apply, modFour_apply] <;> rfl

private lemma target_extension_value : targetExtension.val.hom oneZ = ULift.up (2 : ZMod 4) := by
  exact (target_extension_readout oneZ).trans (ULift.ext (by decide : (1 : ZMod 4) + 1 = 2))

private lemma pulled_extension_value : pulledExtension.val.hom oneZ = (0 : Four) := by
  change targetExtension.val.hom (double.hom oneZ) = (0 : Four)
  exact (congrArg targetExtension.val.hom double_unit).trans
    ((target_extension_readout (ULift.up (2 : ℤ) : Z)).trans
      (ULift.ext (by decide : (2 : ZMod 4) + 2 = 0)))

private lemma mixed_value :
    (liftFiberPrecomp triple ((𝟙 Z) ≫ φ.τ₂) transportedLift).val.hom oneZ =
      ULift.up (18 : ℤ) := by
  change double.hom (sourceLift.val.hom (triple.hom oneZ)) = _
  have h3 : triple.hom oneZ = (ULift.up (3 : ℤ) : Z) :=
    (triple_apply oneZ).trans (ULift.ext (by decide : (1 : ℤ) + 1 + 1 = 3))
  have h9 : sourceLift.val.hom (triple.hom oneZ) = (ULift.up (9 : ℤ) : Z) :=
    (congrArg sourceLift.val.hom h3).trans
      ((source_lift_apply (ULift.up (3 : ℤ) : Z)).trans
        (ULift.ext (by decide : (3 : ℤ) + 3 + 3 = 9)))
  exact (congrArg double.hom h9).trans
    ((double_apply (ULift.up (9 : ℤ) : Z)).trans (ULift.ext (by decide : (9 : ℤ) + 9 = 18)))

private def basedS : StructuredArrow Z (π₂ : ShortComplex C ⥤ C) :=
  StructuredArrow.mk (Y := S) (𝟙 Z)
private def basedT : StructuredArrow Z (π₂ : ShortComplex C ⥤ C) :=
  StructuredArrow.mk (Y := T) double
private def basedU : StructuredArrow Z (π₂ : ShortComplex C ⥤ C) :=
  StructuredArrow.mk (Y := S) double

private def basedφ : basedS ⟶ basedT :=
  StructuredArrow.homMk φ (Category.id_comp _)
private def basedψ : basedT ⟶ basedU :=
  StructuredArrow.homMk ψ (Category.comp_id _)

private def basedExtensionT : CostructuredArrow (π₂ : ShortComplex C ⥤ C) Four :=
  CostructuredArrow.mk (Y := T) modFour
private def basedExtensionS : CostructuredArrow (π₂ : ShortComplex C ⥤ C) Four :=
  CostructuredArrow.mk (Y := S) (double ≫ modFour)
private def basedExtensionφ : basedExtensionS ⟶ basedExtensionT :=
  CostructuredArrow.homMk φ rfl

example : S.Exact ∧ T.Exact := ⟨hS.exact, hT.exact⟩

example : (¬ ∃ s : N ⟶ Z, s ≫ residue = 𝟙 N) ∧
    (¬ ∃ s : Four ⟶ Z, s ≫ modFour = 𝟙 Four) :=
  ⟨source_nonsplit, target_nonsplit⟩

example : φ.τ₂.hom oneZ = ULift.up (2 : ℤ) := rfl

example : φ.τ₃.hom oneN = ULift.up (2 : ZMod 4) := rfl

example : φ.τ₂ ≠ 𝟙 Z := by
  intro h
  have hv := congrArg (fun f : Z ⟶ Z => (f.hom oneZ).down) h
  exact (by decide : (2 : ℤ) ≠ 1) hv

example : sourceLift.val.hom oneZ = ULift.up (3 : ℤ) := source_lift_value

example : transportedLift.val.hom oneZ = ULift.up (6 : ℤ) := transported_lift_value

example : transportedLift.val =
    (liftEquiv hT ((𝟙 Z) ≫ φ.τ₂) ((𝟙 Z) ≫ φ.τ₁)).val :=
  liftEquiv_naturality_val φ hS hT (𝟙 Z) (𝟙 Z)

example : (liftEquiv hT ((𝟙 Z) ≫ φ.τ₂)).symm transportedLift = 𝟙 Z := by
  have h := liftEquiv_naturality_coordinate φ hS hT (𝟙 Z) sourceLift
  have hsource : (liftEquiv hS (𝟙 Z)).symm sourceLift = 𝟙 Z :=
    Equiv.symm_apply_apply (liftEquiv hS (𝟙 Z)) (𝟙 Z)
  have hleft : (𝟙 Z) ≫ φ.τ₁ = 𝟙 Z := by
    change (𝟙 Z) ≫ (𝟙 Z) = 𝟙 Z
    exact Category.id_comp (𝟙 Z)
  exact h.trans ((congrArg (fun f : Z ⟶ Z => f ≫ φ.τ₁) hsource).trans hleft)

example : (liftFiberPrecomp (S := S) double (𝟙 Z) sourceLift).val.hom oneZ =
    ULift.up (6 : ℤ) := by
  change sourceLift.val.hom (double.hom oneZ) = _
  exact (congrArg sourceLift.val.hom double_unit).trans
    ((source_lift_apply (ULift.up (2 : ℤ) : Z)).trans
      (ULift.ext (by decide : (2 : ℤ) + 2 + 2 = 6)))

example : (liftFiberFunctor Z).map basedφ sourceLift =
    (liftFiberFunctor Z).map basedφ ((liftFiberFunctor Z).map (𝟙 basedS) sourceLift) := by
  let L := liftFiberFunctor Z
  let x : L.obj basedS := sourceLift
  have h : L.map (𝟙 basedS) x = x :=
    (ConcreteCategory.congr_hom (L.map_id basedS) x).trans (types_id_apply (L.obj basedS) x)
  change L.map basedφ x = L.map basedφ (L.map (𝟙 basedS) x)
  exact (congrArg (fun y : L.obj basedS => L.map basedφ y) h).symm

example : ((liftFiberFunctor Z).map basedφ sourceLift).val.hom oneZ =
    ULift.up (6 : ℤ) := transported_lift_value

example : ((liftFiberFunctor Z).map (basedφ ≫ basedψ) sourceLift).val.hom oneZ =
    ULift.up (6 : ℤ) := by
  change ModuleCat.Hom.hom (sourceLift.val ≫ (φ.τ₂ ≫ ψ.τ₂)) oneZ = _
  have h : sourceLift.val ≫ (φ.τ₂ ≫ ψ.τ₂) = transportedLift.val := by
    change sourceLift.val ≫ (double ≫ 𝟙 Z) = sourceLift.val ≫ double
    exact congrArg (fun f : Z ⟶ Z => sourceLift.val ≫ f) (Category.comp_id double)
  exact (congrArg (fun f : Z ⟶ Z => f.hom oneZ) h).trans transported_lift_value

example : (liftFiberFunctor Z).map (basedφ ≫ basedψ) =
    (liftFiberFunctor Z).map basedφ ≫ (liftFiberFunctor Z).map basedψ :=
  (liftFiberFunctor Z).map_comp basedφ basedψ

example : targetExtension.val.hom oneZ = ULift.up (2 : ZMod 4) := target_extension_value

example : pulledExtension.val.hom oneZ = (0 : Four) := pulled_extension_value

example : pulledExtension.val =
    (extensionEquiv hS (φ.τ₂ ≫ modFour) (φ.τ₃ ≫ (𝟙 Four))).val :=
  extensionEquiv_naturality_val φ hS hT modFour (𝟙 Four)

example : (extensionEquiv hS (φ.τ₂ ≫ modFour)).symm pulledExtension = includeTwo := by
  have h := extensionEquiv_naturality_coordinate φ hS hT modFour targetExtension
  have htarget : (extensionEquiv hT modFour).symm targetExtension = 𝟙 Four :=
    Equiv.symm_apply_apply (extensionEquiv hT modFour) (𝟙 Four)
  have hright : φ.τ₃ ≫ 𝟙 Four = includeTwo := by
    change includeTwo ≫ 𝟙 Four = includeTwo
    exact Category.comp_id includeTwo
  exact h.trans ((congrArg (fun f : Four ⟶ Four => φ.τ₃ ≫ f) htarget).trans hright)

example : ((extensionFiberFunctor Four).map basedExtensionφ.op targetExtension).val.hom
    oneZ = (0 : Four) := pulled_extension_value

example : (liftFiberPrecomp triple ((𝟙 Z) ≫ φ.τ₂) transportedLift).val.hom oneZ =
    ULift.up (18 : ℤ) := mixed_value

example : (liftFiberMap φ (triple ≫ (𝟙 Z))
    (liftFiberPrecomp (S := S) triple (𝟙 Z) sourceLift)).val.hom oneZ =
      ULift.up (18 : ℤ) :=
  (congrArg (fun f : Z ⟶ Z => f.hom oneZ)
    (liftFiberMap_precomp φ triple (𝟙 Z) sourceLift)).symm.trans mixed_value

example : (extensionFiberPostcomp (S := S) reduceFour (φ.τ₂ ≫ modFour) pulledExtension).val =
    (extensionFiberMap φ (modFour ≫ reduceFour)
      (extensionFiberPostcomp (S := T) reduceFour modFour targetExtension)).val :=
  extensionFiberMap_postcomp (S := S) (T := T) φ reduceFour modFour targetExtension

end MathlibExtTest.LiftFiberNaturality
