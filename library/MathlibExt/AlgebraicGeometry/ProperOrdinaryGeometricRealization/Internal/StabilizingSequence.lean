/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DerivedSumTransport
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Telescopes for sequences which stabilize degreewise

If a sequence of complexes agrees with a fixed complex from some stage on in each degree,
the difference map on its direct sum has that complex as cokernel and is degreewise split
monic. The threshold is allowed to depend on the degree.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.StabilizingSequence

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open HomologicalComplex

universe v u t

section Split

variable {A : Type u} [Category.{v} A] [Preadditive A] {V : ℕ → A} {B U : A}
    (f : ∀ i, V i ⟶ V (i + 1)) (g : ∀ i, V i ⟶ B)
    (hg : ∀ i, f i ≫ g (i + 1) = g i)
    (ι : ∀ i, V i ⟶ U) (h : IsColimit (Cofan.mk U ι))
    (n : ℕ) (hn : ∀ i, n ≤ i → IsIso (g i))

include hn in
private def part (j : ℕ) : V j ⟶ U :=
  if hj : j < n then ι j + f j ≫ part (j + 1)
  else if h' : n < j then
    have := hn (j - 1) (by omega)
    g j ≫ inv (g (j - 1)) ≫ (part (j - 1) - ι (j - 1))
  else 0
termination_by (n - j) + (j - n)
decreasing_by all_goals omega

include hn in
private theorem part_start : part f g ι n hn n = 0 := by
  rw [part, dite_eq_right (lt_irrefl _), dite_eq_right (lt_irrefl _)]

include hn hg in
private theorem part_step (i : ℕ) : part f g ι n hn i - f i ≫ part f g ι n hn (i + 1) = ι i := by
  by_cases hi : i < n
  · rw [part, dite_eq_left hi, add_sub_cancel_right]
  have := hn i (by omega)
  conv_lhs => rhs; rhs; rw [part, dite_eq_right (by omega), dite_eq_left (by omega)]
  erw [← Category.assoc, hg, IsIso.hom_inv_id_assoc, sub_sub_cancel]
  rfl

include hn hg in
omit [Preadditive A] in
private theorem compatible {Z : A} (a b : ∀ i, V i ⟶ Z) (ha : ∀ i, f i ≫ a (i + 1) = a i)
    (hb : ∀ i, f i ≫ b (i + 1) = b i) (e : a n = b n) (j : ℕ) : a j = b j := by
  rcases le_total j n with h | h
  · induction h using Nat.decreasingInduction with
    | self => exact e
    | of_succ i _ ih => rw [← ha i, ← hb i, ih]
  · induction j, h using Nat.le_induction with
    | base => exact e
    | succ i hi ih =>
      have := hn i hi
      have := hn (i + 1) (by omega)
      have : IsIso (f i) := IsIso.of_isIso_fac_right (hg i)
      rw [← cancel_epi (f i), ha, hb, ih]

include hg h hn in
private def split (d : U ⟶ U) (p : U ⟶ B) (hd : d ≫ p = 0)
    (hf : ∀ i, ι i ≫ d = ι i - f i ≫ ι (i + 1)) (hp : ∀ i, ι i ≫ p = g i) :
    (ShortComplex.mk d p hd).Splitting := by
    have := hn n le_rfl
    let r : U ⟶ U := Cofan.IsColimit.desc h (part f g ι n hn)
    let s := inv (g n) ≫ ι n
    have hr (i : ℕ) : ι i ≫ r = part f g ι n hn i := Cofan.IsColimit.fac h _ i
    have dr : d ≫ r = 𝟙 _ := by
      refine Cofan.IsColimit.hom_ext h _ _ fun i => ?_
      change ι i ≫ d ≫ r = ι i ≫ 𝟙 _
      rw [← Category.assoc, hf, Preadditive.sub_comp, hr, Category.assoc, hr,
        part_step f g hg ι n hn, Category.comp_id]
    refine ⟨r, s, dr, by change (inv (g n) ≫ ι n) ≫ p = 𝟙 _; rw [Category.assoc, hp,
      IsIso.inv_hom_id], ?_⟩
    let a := 𝟙 U - r ≫ d
    have ha : d ≫ a = 0 := by
      rw [show a = 𝟙 U - r ≫ d from rfl, Preadditive.comp_sub, ← Category.assoc, dr,
        Category.id_comp, Category.comp_id, sub_self]
    have he : a = p ≫ s := by
      refine Cofan.IsColimit.hom_ext h _ _ ?_
      refine compatible f g hg n hn (fun i => ι i ≫ a) (fun i => ι i ≫ p ≫ s) ?_ ?_ ?_
      · intro i
        have hh : ι i ≫ d ≫ a = 0 := by rw [ha, comp_zero]
        rw [← Category.assoc, hf, Preadditive.sub_comp, sub_eq_zero, Category.assoc] at hh
        exact hh.symm
      · intro i
        rw [← Category.assoc (ι (i + 1)), hp, ← Category.assoc, hg, ← hp, Category.assoc]
      · change ι n ≫ (𝟙 U - r ≫ d) = ι n ≫ p ≫ inv (g n) ≫ ι n
        rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, part_start,
          zero_comp, sub_zero, ← Category.assoc (ι n), hp, IsIso.hom_inv_id_assoc]
    change r ≫ d + p ≫ s = 𝟙 U
    exact add_comm _ _ |>.trans (sub_eq_iff_eq_add.mp he).symm

end Split

section Complexes

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [Category.{v} A] [Abelian A]
    [HasColimitsOfShape (Discrete (ULift.{t} ℕ)) A]
    (V : ℕ → CochainComplex A ℤ) (K : CochainComplex A ℤ)
    (f : ∀ i, V i ⟶ V (i + 1)) (g : ∀ i, V i ⟶ K)
    (hg : ∀ i, f i ≫ g (i + 1) = g i)

/- The terms of the sequence, indexed by the lift of `ℕ`. -/
private abbrev terms (j : ULift.{t} ℕ) := V j.down

/- The inclusion of the `i`-th term into the sum. -/
private abbrev leg (i : ℕ) : V i ⟶ ∐ terms.{v, u, t} V := Sigma.ι (terms V) ⟨i⟩

private def difference : (∐ terms.{v, u, t} V) ⟶ ∐ terms.{v, u, t} V :=
  Sigma.desc fun j => leg V j.down - f j.down ≫ leg V (j.down + 1)

private def project : (∐ terms.{v, u, t} V) ⟶ K := Sigma.desc fun j => g j.down

@[reassoc] private theorem leg_difference (i : ℕ) :
    leg.{v, u, t} V i ≫ difference V f = leg V i - f i ≫ leg V (i + 1) :=
  Sigma.ι_comp_desc _ _

@[reassoc] private theorem leg_project (i : ℕ) : leg.{v, u, t} V i ≫ project V K g = g i :=
  Sigma.ι_comp_desc _ _

include hg in
private theorem zero : difference.{v, u, t} V f ≫ project V K g = 0 := by
  apply Sigma.hom_ext
  rintro ⟨i⟩
  change leg V i ≫ _ = leg V i ≫ _
  rw [leg_difference_assoc, Preadditive.sub_comp, leg_project, Category.assoc, leg_project,
    hg, sub_self, comp_zero]

include hg in
private def sequence := ShortComplex.mk _ _ (zero.{v, u, t} V K f g hg)

private def degree (a : ℤ) : IsColimit (Cofan.mk ((∐ terms.{v, u, t} V).X a)
    (fun i : ℕ => (leg V i).f a)) := by
  let H := eval A (.up ℤ) a
  let h := isColimitCofanMkObjOfIsColimit H (terms.{v, u, t} V) (Sigma.ι _) (coproductIsCoproduct _)
  refine Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc h (fun j => s.inj j.down))
    (fun s i => Cofan.IsColimit.fac h (fun j => s.inj j.down) ⟨i⟩) ?_
  intro s m hm
  refine Cofan.IsColimit.hom_ext h _ _ fun j => ?_
  exact (hm j.down).trans (Cofan.IsColimit.fac h (fun l => s.inj l.down) j).symm

include hg in
private theorem sequence_exact (hs : ∀ a, ∃ n, ∀ i, n ≤ i → IsIso ((g i).f a)) :
    (sequence.{v, u, t} V K f g hg).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro a
  obtain ⟨n, hn⟩ := hs a
  let S := (sequence.{v, u, t} V K f g hg).map (eval A (.up ℤ) a)
  have h₁ (i : ℕ) : (f i).f a ≫ (g (i + 1)).f a = (g i).f a := by rw [← comp_f, hg]
  have h₂ (i : ℕ) : (leg.{v, u, t} V i).f a ≫ S.f =
      (leg V i).f a - (f i).f a ≫ (leg V (i + 1)).f a := by
    change _ ≫ (difference V f).f a = _
    rw [← comp_f, leg_difference, sub_f_apply, comp_f]
  have h₃ (i : ℕ) : (leg.{v, u, t} V i).f a ≫ S.g = (g i).f a := by
    change _ ≫ (project V K g).f a = _
    rw [← comp_f, leg_project]
  exact (split _ _ h₁ _ (degree V a) n hn S.f S.g S.zero h₂ h₃).shortExact

include hg in
/- The colimit of a sequence that stabilizes in each degree lies in `P` if its terms do. -/
theorem closed (sums : DerivedSum.ExactSums A (ULift.{t} ℕ))
    (hs : ∀ a, ∃ n, ∀ i, n ≤ i → IsIso ((g i).f a))
    (P : ObjectProperty (DerivedCategory A)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{t} ℕ))]
    (h : ∀ i, P (DerivedCategory.Q.obj (V i))) : P (DerivedCategory.Q.obj K) := by
  have ha : P (DerivedCategory.Q.obj (∐ terms.{v, u, t} V)) :=
    P.prop_of_isColimit (DerivedSum.isColimit sums (terms V))
      (fun j => h j.as.down)
  exact P.ext_of_isTriangulatedClosed₃ _ (DerivedCategory.triangleOfSES_distinguished
    (sequence_exact V K f g hg hs)) ha ha

end Complexes

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.StabilizingSequence
