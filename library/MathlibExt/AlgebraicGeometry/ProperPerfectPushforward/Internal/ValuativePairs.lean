/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedStage
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.RootClosed
import MathlibExt.AlgebraicGeometry.ExtendedAmitsur

/-!
# Exactness of complexes of bounded families

For a class of pairs of an algebra and a subring that is stable under localizations of the algebra
and under larger subrings, the complexes of bounded families are exact if they are exact for the
valuative pairs in the class.

## Main declarations

* `BoundedFamily.IsValPair`: the valuative pairs, that is, the pairs of a nonzero ring and a local
  subring that, for every element, contains it or an inverse of it.
* `BoundedFamily.exact_of_valPair`: for such a class, exactness of complexes of bounded families is
  checked on the valuative pairs.
* `BoundedFamily.CData.ex_of_retraction`: exactness descends along split extensions.
* `BoundedFamily.am_rTensor_exact`, `BoundedFamily.am_rTensor_injective`: the Amitsur complex of a
  faithfully flat algebra is exact.
-/

@[expose] public section

/-! ## Exactness is checked on valuative pairs

A subring `P` of `S` is *valuative* if `S` is not zero, every element of `S` lies in `P` or has its
inverse in `P`, and `P` is local. Let a class of pairs of a `k`-algebra and a subring be stable
under localizations of the algebra and under larger subrings. Exactness of the complexes of bounded
families for all pairs in the class follows from exactness for the valuative pairs in the class. -/

open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily

universe u w v

attribute [local instance] tmod

variable {k : Type u} [CommRing k]

/- The ring `S` is not zero, every element of `S` lies in `P` or has its inverse in `P`, and `P` is
local. -/
structure IsValPair {S : Type u} [CommRing S] (P : Subring S) : Prop where
  nontrivial : Nontrivial S
  mem_or : ∀ f : S, f ∈ P ∨ ∃ u ∈ P, f * u = 1
  local_or : ∀ a ∈ P, ∀ b ∈ P, a + b = 1 → (∃ u ∈ P, a * u = 1) ∨ ∃ u ∈ P, b * u = 1

variable {S : Type u} [CommRing S] [Algebra k S]

section StageOf

variable (W : Submonoid S) {S' : Type u} [CommRing S'] [Algebra k S'] [Algebra S S']
  [IsScalarTower k S S'] [IsLocalization W S'] (Q : Subring S')

/- The fractions `a / w` with `w ∈ W` that lie in `Q`. -/
private def stageOf : Set (S × S) := {e | ∃ h : e.2 ∈ W,
    IsLocalization.mk' S' e.1 (⟨e.2, h⟩ : W) ∈ Q}

/- The fractions that lie in a subring of a localization form a stage. -/
private theorem isStage_stageOf : IsStage (stageOf W Q) where
  zero := ⟨W.one_mem, by rw [IsLocalization.mk'_zero]; exact zero_mem _⟩
  one := ⟨W.one_mem, by
    rw [show (⟨((1 : S), (1 : S)).2, W.one_mem⟩ : W) = 1 from rfl, IsLocalization.mk'_one, map_one]
    exact one_mem _⟩
  neg := by
    rintro a w ⟨h, hq⟩
    refine ⟨h, ?_⟩
    have e : IsLocalization.mk' S' (-a) (⟨w, h⟩ : W) = -IsLocalization.mk' S' a (⟨w, h⟩ : W) := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, map_neg, neg_mul, IsLocalization.mk'_spec]
    exact e ▸ neg_mem hq
  add := by
    rintro a w b v ⟨h, hq⟩ ⟨h', hq'⟩
    refine ⟨W.mul_mem h h', ?_⟩
    have := add_mem hq hq'
    rw [← IsLocalization.mk'_add] at this
    convert this using 2
  mul := by
    rintro a w b v ⟨h, hq⟩ ⟨h', hq'⟩
    refine ⟨W.mul_mem h h', ?_⟩
    have := mul_mem hq hq'
    rw [← IsLocalization.mk'_mul] at this
    exact this
  den := by
    rintro a w ⟨h, -⟩
    exact ⟨h, by rw [IsLocalization.mk'_zero]; exact zero_mem _⟩

/- A family that dies over the stage of `(W, Q)` becomes a coboundary over `Q`. -/
private theorem isBdry_of_dies {D : CData.{u, w} k} {I : Type v} {n : ℕ}
    {x : I → S ⊗[k] D.N (n + 1)}
    (h : Dies D (isStage_stageOf W Q) x) :
    D.IsBdry Q (bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k S S') ∘ x) := by
  let hE := isStage_stageOf W Q
  have hunit : ∀ w : hE.W, IsUnit (algebraMap S S' w) := fun w => by
    obtain ⟨hw, -⟩ := w.2
    exact IsLocalization.map_units S' (⟨w.1, hw⟩ : W)
  let g : hE.L →ₐ[k] S' :=
    { IsLocalization.lift (M := hE.W) (g := algebraMap S S') hunit with
      commutes' r := by
        change IsLocalization.lift _ (algebraMap k hE.L r) = _
        rw [IsScalarTower.algebraMap_apply k S hE.L, IsLocalization.lift_eq,
          ← IsScalarTower.algebraMap_apply] }
  have hg : g.comp (toLoc k S hE.L) = toLoc k S S' := AlgHom.ext fun a => by
    change IsLocalization.lift _ (algebraMap S hE.L a) = _
    rw [IsLocalization.lift_eq]; rfl
  have hQ : hE.Q.map g.toRingHom ≤ Q := by
    rintro _ ⟨_, ⟨a, w, ⟨hw, hq⟩, rfl⟩, rfl⟩
    convert hq using 1
    change IsLocalization.lift _ _ = _
    rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec, mul_comm]
    exact (IsLocalization.mk'_spec S' a (⟨w, hw⟩ : W)).symm
  obtain ⟨y, hy, ey⟩ := h
  refine ⟨bc (C := D.C n) (D.N n) g ∘ y, hy.bc g hQ, funext fun i => ?_⟩
  have e := congrFun ey i
  simp only [Function.comp_apply] at e ⊢
  rw [← D.bc_dS, e, bc_comp, hg]

end StageOf

section Exact

private theorem away_of_eq {L L' : Type u} [CommRing L] [CommRing L'] [Algebra L L'] {c : L}
    [H : IsLocalization.Away c L'] (φ : L →+* L') (e : ∀ l, φ l = algebraMap L L' l) :
    letI := φ.toAlgebra; IsLocalization.Away c L' := by
  have h₁ : ∀ y : Submonoid.powers c, IsUnit (φ y) := fun y => by
    rw [e]; exact IsLocalization.map_units L' y
  have h₂ : ∀ z : L', ∃ x : L × Submonoid.powers c, z * φ x.2 = φ x.1 := fun z => by
    obtain ⟨x, hx⟩ := IsLocalization.surj (Submonoid.powers c) z
    exact ⟨x, by rw [e, e]; exact hx⟩
  have h₃ : ∀ x y : L, φ x = φ y → ∃ d : Submonoid.powers c, ↑d * x = ↑d * y := fun x y hxy =>
    IsLocalization.exists_of_eq (M := Submonoid.powers c) (S := L') (by rw [← e, ← e]; exact hxy)
  let := φ.toAlgebra
  exact ⟨h₁, h₂, fun {x y} => h₃ x y⟩

variable (D : CData.{u, w} k) (I : Type v)
  (Good : ∀ (S : Type u) [CommRing S] [Algebra k S], Subring S → Prop)
  (hstab : ∀ (S : Type u) [CommRing S] [Algebra k S] (P : Subring S), Good S P →
    ∀ (W : Submonoid S) (S' : Type u) [CommRing S'] [Algebra k S'] [Algebra S S']
      [IsScalarTower k S S'] [IsLocalization W S'] (P' : Subring S'),
        P.map (algebraMap S S') ≤ P' → Good S' P')

include hstab in
/- The step in the maximality argument. Let the class be stable under localizations and larger
subrings, let it contain `(S, P)`, and let the complexes for its pairs be exact one degree lower.
Take a stage whose subring contains the image of `P`, and suppose that `x` survives over it, but
over no larger stage. Then the pair of the stage is valuative. -/
private theorem isValPair_of_maximal {n : ℕ} (ih : ∀ (S : Type u) [CommRing S] [Algebra k S]
      (P : Subring S), Good S P → D.Ex S P I n)
    {P : Subring S} (hP : Good S P) {x : I → S ⊗[k] D.N (n + 1)}
    {m : Set (S × S)} (h : IsStage m) (hPm : P.map (algebraMap S h.L) ≤ h.Q) (hd : ¬ Dies D h x)
    (hmax : ∀ (E : Set (S × S)) (hE : IsStage E), m ⊆ E → ¬ Dies D hE x → E ⊆ m) :
    IsValPair h.Q := by
  have hmem : ∀ {a w : S} (e : (a, w) ∈ m), Localization.mk a (⟨w, h.den e⟩ : h.W) ∈ h.Q :=
    fun e => h.mem_Q e
  -- enlarging the pair `(W, Q)` kills `x` unless nothing changes
  have grow : ∀ (W' : Submonoid S) (S' : Type u) [CommRing S'] [Algebra k S'] [Algebra S S']
      [Algebra h.L S'] [IsScalarTower k S S'] [IsScalarTower k h.L S'] [IsScalarTower S h.L S']
      [IsLocalization W' S'] (Q' : Subring S'), h.W ≤ W' → h.Q.map (algebraMap h.L S') ≤ Q' →
      ¬ D.IsBdry Q' (bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k S S') ∘ x) →
        stageOf W' Q' ⊆ m := by
    intro W' S' _ _ _ _ _ _ _ _ Q' hW hQ hb
    refine hmax _ (isStage_stageOf W' Q') ?_ fun hd' => hb (isBdry_of_dies W' Q' hd')
    rintro ⟨a, w⟩ e
    refine ⟨hW (h.den e), ?_⟩
    have := hQ (Subring.mem_map.mpr ⟨_, hmem e, rfl⟩)
    convert this using 1
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul,
      IsScalarTower.algebraMap_apply S h.L S', IsScalarTower.algebraMap_apply S h.L S', ← map_mul,
      IsLocalization.mk'_spec]
  let x' := bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k S h.L) ∘ x
  have hx' : ¬ D.IsBdry h.Q x' := hd
  have hGood : ∀ (f : h.L) (Q' : Subring (Localization.Away f)),
      h.Q.map (algebraMap h.L (Localization.Away f)) ≤ Q' → Good (Localization.Away f) Q' :=
    fun f Q' hQ' => hstab h.L h.Q (hstab S P hP h.W h.L h.Q hPm) (Submonoid.powers f) _ Q' hQ'
  have hcomp : ∀ f : h.L, bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k h.L (Localization.Away f)) ∘
      x' = bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k S (Localization.Away f)) ∘ x := fun f => by
    funext i
    change bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k h.L (Localization.Away f))
      (bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k S h.L) (x i)) = _
    rw [bc_comp]
    congr 1
  -- a class that survives after inverting `f` shows that `f` has its inverse in `Q`
  have inv : ∀ f : h.L, ¬ D.IsBdry (h.Q.map (algebraMap h.L (Localization.Away f)) ⊔
      Subring.closure {IsLocalization.Away.invSelf (S := Localization.Away f) f})
        (bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k h.L (Localization.Away f)) ∘ x') →
          ∃ u ∈ h.Q, f * u = 1 := by
    intro f hf
    let W' := IsLocalization.localizationLocalizationSubmodule h.W (Submonoid.powers f)
    have : IsLocalization W' (Localization.Away f) :=
      IsLocalization.localization_localization_isLocalization h.W (Submonoid.powers f) _
    rw [hcomp] at hf
    have sub := grow W' (Localization.Away f) _ (fun w hw =>
      IsLocalization.mem_localizationLocalizationSubmodule.mpr ⟨1, ⟨w, hw⟩, by simp⟩)
      (le_sup_left) hf
    obtain ⟨a, w, rfl⟩ := IsLocalization.exists_mk'_eq h.W f
    have ha : a ∈ W' := IsLocalization.mem_localizationLocalizationSubmodule.mpr
      ⟨⟨_, 1, pow_one _⟩, w, (IsLocalization.mk'_spec h.L a w).symm⟩
    have e : ((w : S), a) ∈ m := sub ⟨ha, by
      refine (le_sup_right : _ ≤ h.Q.map _ ⊔ Subring.closure _) (Subring.subset_closure ?_)
      rw [Set.mem_singleton_iff, IsLocalization.mk'_eq_iff_eq_mul,
        IsScalarTower.algebraMap_apply S h.L (Localization.Away (IsLocalization.mk' h.L a w)),
        IsScalarTower.algebraMap_apply S h.L (Localization.Away (IsLocalization.mk' h.L a w)) a,
        ← IsLocalization.mk'_spec h.L a w, map_mul, ← mul_assoc,
        mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, one_mul]⟩
    refine ⟨_, hmem e, ?_⟩
    rw [Localization.mk_eq_mk', ← IsLocalization.mk'_mul]
    exact (IsLocalization.mk'_eq_iff_eq_mul.mpr (by
      rw [one_mul]; congr 1; exact mul_comm _ _))
  constructor
  · by_contra hn
    have : Subsingleton h.L := not_nontrivial_iff_subsingleton.mp hn
    have hs : ∀ z : h.L ⊗[k] D.N (n + 1), z = 0 := fun z => by
      rw [← one_smul h.L z, Subsingleton.elim (1 : h.L) 0, zero_smul]
    exact hx' ⟨0, bdd_zero _, funext fun i => (hs _).trans (hs _).symm⟩
  · intro f
    by_cases hf : D.IsBdry (h.Q.map (algebraMap h.L (Localization.Away f)) ⊔
      Subring.closure {IsLocalization.Away.invSelf (S := Localization.Away f) f})
        (bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k h.L (Localization.Away f)) ∘ x')
    · left
      have h₁ : ¬ D.IsBdry (h.Q ⊔ Subring.closure {f}) x' := fun h₁ =>
        hx' (CData.IsBdry.of_laurent h₁ hf (ih _ _ (hGood f _ le_sup_left)))
      have sub := grow h.W h.L (h.Q ⊔ Subring.closure {f}) le_rfl (by
        rintro _ ⟨q, hq, rfl⟩; exact (le_sup_left : h.Q ≤ _) hq) h₁
      obtain ⟨a, w, rfl⟩ := IsLocalization.exists_mk'_eq h.W f
      have e : (a, (w : S)) ∈ m := sub ⟨w.2,
        (le_sup_right : _ ≤ h.Q ⊔ Subring.closure _) (Subring.subset_closure rfl)⟩
      have := hmem e
      rwa [Localization.mk_eq_mk'] at this
    · exact Or.inr (inv f hf)
  · intro a ha b hb hab
    by_contra hn
    rw [not_or] at hn
    have h₁ := not_not.mp fun hf => hn.1 (inv a hf)
    have h₂ := not_not.mp fun hf => hn.2 (inv b hf)
    let L' := Localization.Away (a * b)
    have hu : IsUnit (algebraMap h.L L' (a * b)) := IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul, IsUnit.mul_iff] at hu
    have mk : ∀ c : h.L, IsUnit (algebraMap h.L L' c) → ∃ g : Localization.Away c →ₐ[k] L',
        ∀ l, g (algebraMap h.L _ l) = algebraMap h.L L' l := fun c hc =>
      ⟨{ IsLocalization.Away.lift (S := Localization.Away c) c hc with
          commutes' := fun r => by
            change IsLocalization.Away.lift c hc (algebraMap k _ r) = _
            rw [IsScalarTower.algebraMap_apply k h.L (Localization.Away c),
              IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply] },
        fun l => IsLocalization.Away.lift_eq c hc l⟩
    obtain ⟨g₁, hg₁⟩ := mk a hu.1
    obtain ⟨g₂, hg₂⟩ := mk b hu.2
    refine hx' (CData.IsBdry.of_partition hab ha hb g₁ g₂
      (AlgHom.ext fun l => (hg₁ l).trans (hg₂ l).symm) (away_of_eq _ hg₁) h₁ h₂ (ih _ _ ?_))
    refine hGood (a * b) _ (le_sup_of_le_left ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq, hg₁ q⟩

include hstab in
/- **Exactness is checked on valuative pairs.** Let `Good` be a property of the pairs of a
`k`-algebra `S` and a subring that passes to localizations of `S` and to larger subrings. If the
complexes of bounded families are exact for all valuative pairs with this property, they are exact
for all pairs with this property. -/
theorem exact_of_valPair
    (hloc : ∀ (S : Type u) [CommRing S] [Algebra k S] (P : Subring S), Good S P → IsValPair P →
      ∀ n, D.Ex S P I n) (n : ℕ) :
    ∀ (S : Type u) [CommRing S] [Algebra k S] (P : Subring S), Good S P → D.Ex S P I n := by
  induction n with
  | zero => exact fun _ _ _ _ _ => trivial
  | succ n ih =>
    intro S _ _ P hP x hx hdx
    by_contra hb
    have : IsLocalization (⊥ : Submonoid S) S :=
      IsLocalization.self fun y hy => (Submonoid.mem_bot.mp hy) ▸ isUnit_one
    have hsub : ∀ {E : Set (S × S)} (h : IsStage E), stageOf (⊥ : Submonoid S) P ⊆ E →
        P.map (algebraMap S h.L) ≤ h.Q := by
      rintro E h hE _ ⟨p, hp, rfl⟩
      have e : (p, (1 : S)) ∈ stageOf (⊥ : Submonoid S) P := ⟨Submonoid.one_mem _, by
        have : IsLocalization.mk' S p (1 : (⊥ : Submonoid S)) = p := IsLocalization.mk'_one S p
        exact this.symm ▸ hp⟩
      have h1 := h.mem_Q (hE e)
      rwa [show (Localization.mk p (⟨1, h.den (hE e)⟩ : h.W) : h.L) = algebraMap S h.L p from
        Localization.mk_one_eq_algebraMap p] at h1
    let Surv : Set (Set (S × S)) :=
      {E | stageOf (⊥ : Submonoid S) P ⊆ E ∧ ∃ h : IsStage E, ¬ Dies D h x}
    have h₀ : stageOf (⊥ : Submonoid S) P ∈ Surv := by
      refine ⟨subset_rfl, isStage_stageOf _ _, fun hd => hb ?_⟩
      have := isBdry_of_dies (k := k) (⊥ : Submonoid S) P hd
      have e : bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k S S) ∘ x = x := funext fun i => by
        change bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k S S) (x i) = x i
        induction x i with
        | add x y hx hy => rw [map_add, hx, hy]
        | tmul s m => rw [bc_tmul]; rfl
      rwa [e] at this
    obtain ⟨m, hm, hmax⟩ := zorn_subset_nonempty Surv (fun c hc hch hne => by
      have hst : ∀ E ∈ c, IsStage E := fun E hE => (hc hE).2.1
      have hU := IsStage.sUnion hst hch hne
      refine ⟨⋃₀ c, ⟨?_, hU, fun hd => ?_⟩, fun E hE => Set.subset_sUnion_of_mem hE⟩
      · obtain ⟨E, hE⟩ := hne
        exact (hc hE).1.trans (Set.subset_sUnion_of_mem hE)
      · obtain ⟨E, hE, hd'⟩ := exists_dies_of_sUnion hst hch hne hU
          (fun E hE => hsub _ (hc hE).1) hx hd
        obtain ⟨_, h, hn⟩ := hc hE
        exact hn hd') _ h₀
    obtain ⟨hPm, h, hd⟩ := hmax.prop
    have hv := isValPair_of_maximal D I Good hstab ih hP h (hsub h hPm) hd fun E hE hmE hd' =>
      hmax.le_of_ge (y := E) ⟨hPm.trans hmE, hE, hd'⟩ hmE
    refine hd (hloc h.L h.Q (hstab S P hP h.W h.L h.Q (hsub h hPm)) hv (n + 1) _
      (hx.bc _ (hsub h hPm)) fun i => ?_)
    rw [Function.comp_apply, ← D.bc_dS, hdx, map_zero]

end Exact

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily

end

@[expose] public section

/-! ## Exactness from a contraction, and descent along a split extension

The complexes of bounded families are exact if there is a contraction by maps that are semilinear
over ring maps respecting the subrings. Exactness descends along an algebra `S → S'` with an
`S`-linear retraction, from the image of a subring of `S` to this subring. -/

open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily

universe u w v

attribute [local instance] tmod

variable {k : Type u} [CommRing k] {D : CData.{u, w} k} {S : Type u} [CommRing S] [Algebra k S]
  {P : Subring S} {I : Type v}

/- **Exactness from a contraction.** The complex of bounded families is exact if there are
semilinear maps `s n`, over ring maps that respect the subrings, with `d (s x) = x` for every
cocycle `x`. -/
theorem CData.ex_of_contraction (ρ : ∀ n, S ⊗[k] D.C (n + 1) →+* S ⊗[k] D.C n)
    (s : ∀ n, S ⊗[k] D.N (n + 1) →ₛₗ[ρ n] S ⊗[k] D.N n)
    (hρ : ∀ n, ∀ r ∈ stageRing (k := k) P (D.R (n + 1)), ρ n r ∈ stageRing (k := k) P (D.R n))
    (hs : ∀ n x, D.dS S (n + 1) x = 0 → D.dS S n (s n x) = x) : ∀ n, D.Ex S P I n
  | 0 => trivial
  | n + 1 => fun x hx hdx =>
    ⟨s n ∘ x, Bdd.map (hρ n) (s n) hx, funext fun i => hs n (x i) (hdx i)⟩

/- **Descent along a split extension.** The complex of families that are bounded over `P` is exact
if this holds for the image of `P` in an `S`-algebra that has an `S`-linear retraction to `S`. -/
theorem CData.ex_of_retraction {S' : Type u} [CommRing S'] [Algebra k S'] [Algebra S S']
    [IsScalarTower k S S'] (r : S' →ₗ[S] S) (hr : r 1 = 1) {n : ℕ}
    (h : D.Ex S' (P.map (algebraMap S S')) I n) : D.Ex S P I n := by
  classical
  cases n with
  | zero => trivial
  | succ n =>
    intro x hx hdx
    obtain ⟨y, ⟨s, t, hs, hy⟩, ey⟩ := h (bc (C := D.C (n + 1)) (D.N (n + 1)) (toLoc k S S') ∘ x)
      (hx.bc _ le_rfl) fun i => by
        rw [Function.comp_apply, ← D.bc_dS, hdx, map_zero]
    -- the retraction on `S' ⊗ N`
    let rk : S' →ₗ[k] S := r.restrictScalars k
    have hrd : ∀ (m : ℕ) (z : S' ⊗[k] D.N m), rk.rTensor (D.N (m + 1)) (D.dS S' m z) =
        D.dS S m (rk.rTensor (D.N m) z) := fun m z => by
      induction z with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        rw [CData.dS, CData.dS, LinearMap.baseChange_tmul, LinearMap.rTensor_tmul,
          LinearMap.rTensor_tmul, LinearMap.baseChange_tmul]
    have hrb : ∀ (m : ℕ) (z : S ⊗[k] D.N m), rk.rTensor (D.N m)
        (bc (C := D.C m) (D.N m) (toLoc k S S') z) = z := fun m z => by
      induction z with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        rw [bc_tmul, LinearMap.rTensor_tmul]
        congr 1
        change r (algebraMap S S' a) = a
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hr, smul_eq_mul, mul_one]
    have hrs : ∀ (m : ℕ) (a : S ⊗[k] D.C m) (z : S' ⊗[k] D.N m), rk.rTensor (D.N m)
        (bcRing (D.C m) (toLoc k S S') a • z) = a • rk.rTensor (D.N m) z := fun m a z => by
      induction a with
      | add a b ha hb => simp only [map_add, add_smul, ha, hb]
      | tmul a c =>
        induction z with
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]
        | tmul b z =>
          rw [bcRing_tmul, tsmul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, tsmul_tmul]
          congr 1
          change r (algebraMap S S' a * b) = a * r b
          rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    have hsl : ∀ q ∈ s, ∃ q' ∈ stageRing (k := k) P (D.R n),
        bcRing (D.C n) (toLoc k S S') q' = q := fun q hq => by
      have h1 := hs (Finset.mem_coe.mpr hq)
      have h2 : stageRing (k := k) (P.map (algebraMap S S')) (D.R n) =
          (stageRing (k := k) P (D.R n)).map (bcRing (D.C n) (toLoc k S S')) :=
        (map_stageRing (toLoc k S S') P (D.R n)).symm
      rw [h2] at h1
      exact h1
    choose! g hg hg' using hsl
    refine ⟨rk.rTensor (D.N n) ∘ y, ⟨s.image g, t.image (rk.rTensor (D.N n)), ?_, fun i => ?_⟩,
      funext fun i => ?_⟩
    · intro q hq
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      exact hg q' hq'
    · let Z : AddSubgroup (S' ⊗[k] D.N n) := (Submodule.span (Subring.closure
        ((s.image g : Finset _) : Set (S ⊗[k] D.C n)))
          ((t.image (rk.rTensor (D.N n)) : Finset _) : Set (S ⊗[k] D.N n))).toAddSubgroup.comap
            (rk.rTensor (D.N n)).toAddMonoidHom
      refine mem_of_span_closure (G := (s : Set (S' ⊗[k] D.C n))) Z ?_ ?_ (hy i)
      · intro q hq z hz
        change rk.rTensor (D.N n) (q • z) ∈ Submodule.span _ _
        rw [← hg' q (Finset.mem_coe.mp hq), hrs]
        exact Submodule.smul_mem _ (⟨g q, Subring.subset_closure (by
          simpa using ⟨q, Finset.mem_coe.mp hq, rfl⟩)⟩ : Subring.closure
            ((s.image g : Finset _) : Set (S ⊗[k] D.C n))) hz
      · intro z hz
        exact Submodule.subset_span (by simpa using ⟨z, Finset.mem_coe.mp hz, rfl⟩)
    · have e := congrArg (rk.rTensor (D.N (n + 1))) (congrFun ey i)
      rw [Function.comp_apply, Function.comp_apply, hrd, hrb] at e
      exact e

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily

end

@[expose] public section

/-! ## Valuative pairs

Let `(S, P)` be a valuative pair. Then `S` is local and `P` is the preimage of a valuation ring `V`
of the residue field. Let `S` be root closed. Then `V` is root closed. Let `S` also be an algebra
over `k`. If an étale `k`-algebra has a ring map over `k` to the residue field that carries a set
`R` into `V`, then it has a map of `k`-algebras to `S` that carries `R` into `P`; the map that the
proof builds lifts the given one to the residue field. -/

open scoped TensorProduct
open IsLocalRing

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily.IsValPair

universe u

variable {S : Type u} [CommRing S] {P : Subring S}

/- The ring of a valuative pair is local. -/
theorem isLocalRing (h : IsValPair P) : IsLocalRing S := by
  have := h.nontrivial
  refine .of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases h.mem_or a with ha | ⟨u, -, hu⟩
  · rcases h.mem_or (1 - a) with hb | ⟨u, -, hu⟩
    · rcases h.local_or a ha (1 - a) hb (by ring) with ⟨u, -, hu⟩ | ⟨u, -, hu⟩
      · exact Or.inl (IsUnit.of_mul_eq_one _ hu)
      · exact Or.inr (IsUnit.of_mul_eq_one _ hu)
    · exact Or.inr (IsUnit.of_mul_eq_one _ hu)
  · exact Or.inl (IsUnit.of_mul_eq_one _ hu)

variable [IsLocalRing S]

/- The valuation ring of the residue field. -/
def V (h : IsValPair P) : ValuationSubring (ResidueField S) where
  __ := P.map (residue S)
  mem_or_inv_mem' := by
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    rcases h.mem_or a with ha | ⟨u, hu, e⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · refine Or.inr ⟨u, hu, ?_⟩
      have e' : residue S a * residue S u = 1 := by rw [← map_mul, e, map_one]
      exact eq_inv_of_mul_eq_one_right e'

private theorem mem_of_residue_mem (h : IsValPair P) {a : S} (ha : residue S a ∈ h.V) : a ∈ P := by
  obtain ⟨b, hb, e⟩ := ha
  have hm : a - b ∈ P := by
    rcases h.mem_or (a - b) with h1 | ⟨u, -, hu⟩
    · exact h1
    · exfalso
      have h2 : residue S (a - b) = 0 := by rw [map_sub, e, sub_self]
      have h3 : residue S (a - b) * residue S u = 1 := by rw [← map_mul, hu, map_one]
      rw [h2, zero_mul] at h3
      exact zero_ne_one h3
  simpa using add_mem hm hb

/- `P` maps onto the valuation ring. -/
private def toV (h : IsValPair P) : P →+* h.V where
  toFun p := ⟨residue S p, p, p.2, rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private theorem toV_surjective (h : IsValPair P) : Function.Surjective h.toV := by
  rintro ⟨_, p, hp, rfl⟩
  exact ⟨⟨p, hp⟩, rfl⟩

omit [IsLocalRing S] in
/- If `(S, P)` is a valuative pair, the elements of `S` that are integral over `P` lie in `P`. -/
private theorem mem_of_isIntegral (h : IsValPair P) {a : S} (ha : IsIntegral P a) : a ∈ P := by
  rcases h.mem_or a with h1 | ⟨u, hu, e⟩
  · exact h1
  obtain ⟨p, hp, h0⟩ := ha
  -- multiply the equation by a power of `u = a⁻¹`
  have key : ∀ n (q : Polynomial P), q.natDegree ≤ n →
      u ^ n * q.eval₂ (algebraMap P S) a ∈ P := by
    intro n q hq
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine sum_mem fun i hi => ?_
    have hi' : i ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq
    have : u ^ n * (algebraMap P S (q.coeff i) * a ^ i) = u ^ (n - i) * (q.coeff i : S) := by
      have e1 : u ^ n = u ^ (n - i) * u ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
      have e2 : u ^ i * a ^ i = 1 := by rw [← mul_pow, mul_comm, e, one_pow]
      calc u ^ n * (algebraMap P S (q.coeff i) * a ^ i)
          = u ^ (n - i) * (algebraMap P S (q.coeff i)) * (u ^ i * a ^ i) := by rw [e1]; ring
        _ = _ := by rw [e2, mul_one]; rfl
    rw [this]
    exact mul_mem (pow_mem hu _) (q.coeff i).2
  rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
  · rw [hp.natDegree_eq_zero.mp hd, Polynomial.eval₂_one] at h0
    have := h.nontrivial
    exact absurd h0 one_ne_zero
  -- the leading term
  let q := p.eraseLead
  have hq : p.eval₂ (algebraMap P S) a = q.eval₂ (algebraMap P S) a + a ^ p.natDegree := by
    conv_lhs => rw [← p.eraseLead_add_C_mul_X_pow, hp.leadingCoeff]
    simp [q]
  have hqd : q.natDegree ≤ p.natDegree - 1 := Polynomial.eraseLead_natDegree_le p
  have h1 := key (p.natDegree - 1) q hqd
  have h2 : a = -(u ^ (p.natDegree - 1) * q.eval₂ (algebraMap P S) a) := by
    have h3 : q.eval₂ (algebraMap P S) a = -a ^ p.natDegree := by
      rw [hq] at h0; exact eq_neg_of_add_eq_zero_left h0
    have h4 : u ^ (p.natDegree - 1) * a ^ p.natDegree = a := by
      calc u ^ (p.natDegree - 1) * a ^ p.natDegree
          = (a * u) ^ (p.natDegree - 1) * a := by
            conv_lhs => rw [show p.natDegree = (p.natDegree - 1) + 1 by omega, pow_succ]
            simp only [Nat.add_sub_cancel]
            ring
        _ = a := by rw [e, one_pow, one_mul]
    rw [h3, mul_neg, neg_neg, h4]
  rw [h2]
  exact neg_mem h1

/- The valuation ring of a root closed valuative pair is root closed. -/
theorem rootClosed_V (h : IsValPair P) (hS : RootClosed S) : RootClosed h.V := by
  have hP : RootClosed P := fun p hp h0 => by
    have := h.nontrivial
    obtain ⟨a, ha⟩ := hS (p.map P.subtype) (hp.map _) (by rw [hp.natDegree_map]; exact h0)
    have ha' : a ∈ P := h.mem_of_isIntegral ⟨p, hp, by rw [← Polynomial.eval_map]; exact ha⟩
    refine ⟨⟨a, ha'⟩, Subtype.ext ?_⟩
    have e := Polynomial.eval_map_apply (f := P.subtype) (p := p) (⟨a, ha'⟩ : P)
    exact e.symm.trans ha
  exact hP.of_surjective h.toV h.toV_surjective

/- **Points of étale algebras.** Let `(S, P)` be a valuative pair, where `S` is a root closed
`k`-algebra, and let `T` be an étale algebra over `k`. If a ring map over `k` from `T` to the
residue field of `S` carries a set `R` into the valuation ring of the pair, then there is a map of
`k`-algebras from `T` to `S` that carries `R` into `P`. The map that the proof builds lifts the
given one: followed by the map to the residue field, it is the given map. The statement does not
record this. -/
theorem exists_algHom {k : Type u} [CommRing k] [Algebra k S] (h : IsValPair P) (hS : RootClosed S)
    {T : Type u} [CommRing T] [Algebra k T] [Algebra.Etale k T] (R : Set T)
    (φ : T →+* ResidueField S) (hφ : ∀ c, φ (algebraMap k T c) = residue S (algebraMap k S c))
    (hR : ∀ r ∈ R, φ r ∈ h.V) : ∃ y : T →ₐ[k] S, ∀ r ∈ R, y r ∈ P := by
  let φk : T →ₐ[k] ResidueField S := { φ with commutes' := hφ }
  let Φ : S ⊗[k] T →ₐ[S] ResidueField S :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) φk fun _ _ => Commute.all _ _
  obtain ⟨s, hs⟩ := hS.exists_section Φ
  refine ⟨(s.restrictScalars k).comp Algebra.TensorProduct.includeRight, fun r hr =>
    h.mem_of_residue_mem ?_⟩
  have e : residue S (s (1 ⊗ₜ[k] r)) = φ r := by
    rw [hs, Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  change residue S (s (1 ⊗ₜ[k] r)) ∈ h.V
  rw [e]
  exact hR r hr

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily.IsValPair

end

@[expose] public section

/-! ## The Amitsur complex

For a `k`-algebra `T` and a `k`-module `M`, the Amitsur complex has the terms `T ⊗ ⋯ ⊗ T ⊗ M`. Here
the tensor powers of `T` are functorial for the maps of finite sets. The complex is isomorphic to
the one with iterated tensor products in `ExtendedAmitsur`. Hence it is exact if `T` is faithfully
flat over `k`. -/

open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily

universe u

section Powers

variable (k : Type u) [CommRing k] (T : Type u) [CommRing T] [Algebra k T]

/- The `n`-fold tensor power. -/
abbrev Pw (n : ℕ) : Type u := ⨂[k] _ : Fin n, T

variable {k T} {E : Type*} [CommRing E] [Algebra k E]

/- The algebra map out of a tensor power with given coordinates. -/
noncomputable def coords {n : ℕ} (f : Fin n → T →ₐ[k] E) : Pw k T n →ₐ[k] E :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k (Fin n) E).compLinearMap fun i => (f i).toLinearMap)
    (by simp) (by intro x y; simp [Finset.prod_mul_distrib])

/- The algebra map out of a tensor power on a factor. -/
theorem coords_single {n : ℕ} (f : Fin n → T →ₐ[k] E) (i : Fin n) (t : T) :
    coords f (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => T) i t) = f i t := by
  classical
  change PiTensorProduct.lift _ (PiTensorProduct.tprod k
    (Pi.mulSingle (M := fun _ : Fin n => T) i t)) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.mulSingle_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/- Algebra maps out of a tensor power are determined by their coordinates. -/
theorem coords_ext {n : ℕ} {f g : Pw k T n →ₐ[k] E}
    (h : ∀ i t, f (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => T) i t) =
      g (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => T) i t)) : f = g :=
  PiTensorProduct.algHom_ext fun i => AlgHom.ext fun t => h i t

/- The coordinate maps. -/
noncomputable abbrev sg (n : ℕ) (i : Fin n) : T →ₐ[k] Pw k T n :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => T) i

/- The map of tensor powers induced by a map of indices. -/
noncomputable def pull {n m : ℕ} (φ : Fin n → Fin m) : Pw k T n →ₐ[k] Pw k T m :=
  coords fun i => sg m (φ i)

/- The maps of tensor powers on a factor. -/
theorem pull_sg {n m : ℕ} (φ : Fin n → Fin m) (i : Fin n) (t : T) :
    pull (k := k) φ (sg n i t) = sg m (φ i) t := coords_single _ i t

/- The differential of the Amitsur complex. -/
noncomputable def am (n : ℕ) : Pw k T n →ₗ[k] Pw k T (n + 1) :=
  ∑ i : Fin (n + 1), (-1 : k) ^ (i : ℕ) • (pull (k := k) (T := T) i.succAbove).toLinearMap

end Powers

section Data

variable (k : Type u) [CommRing k] (T : Type u) [CommRing T] [Algebra k T] (M : Type u)
  [AddCommGroup M] [Module k M]

/- The differential of the Amitsur complex with coefficients in `M`, as a signed sum. -/
theorem rTensor_am (n : ℕ) : (am (k := k) (T := T) n).rTensor M = ∑ i : Fin (n + 1),
    (-1 : k) ^ (i : ℕ) • (pull (k := k) (T := T) i.succAbove).toLinearMap.rTensor M := by
  change LinearMap.rTensorHom M (am n) = _
  rw [am, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

end Data

section Exact

open WantedExt.AlgebraicGeometry.ExtendedAmitsur

variable (k : Type u) [CommRing k] (T : Type u) [CommRing T] [Algebra k T]

/- The map that splits off the first factor of a tensor power. -/
private noncomputable def splitHom (n : ℕ) : Pw k T (n + 1) →ₐ[k] T ⊗[k] Pw k T n :=
  coords (Fin.cons Algebra.TensorProduct.includeLeft fun i =>
    (Algebra.TensorProduct.includeRight : Pw k T n →ₐ[k] T ⊗[k] Pw k T n).comp (sg n i))

private theorem splitHom_zero (n : ℕ) (t : T) : splitHom k T n (sg (n + 1) 0 t) = t ⊗ₜ 1 := by
  rw [splitHom, coords_single]; rfl

private theorem splitHom_succ (n : ℕ) (i : Fin n) (t : T) :
    splitHom k T n (sg (n + 1) i.succ t) = 1 ⊗ₜ sg n i t := by
  rw [splitHom, coords_single]; rfl

/- A tensor power is the tensor product of its first factor and the others. -/
private noncomputable def splitFirst (n : ℕ) : Pw k T (n + 1) ≃ₐ[k] T ⊗[k] Pw k T n :=
  AlgEquiv.ofAlgHom (splitHom k T n)
    (Algebra.TensorProduct.productMap (sg (n + 1) 0) (pull Fin.succ))
    (Algebra.TensorProduct.ext (AlgHom.ext fun t => by
      change splitHom k T n (Algebra.TensorProduct.productMap _ _ (t ⊗ₜ[k] 1)) = t ⊗ₜ[k] 1
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, splitHom_zero])
      (coords_ext fun i t => by
        change splitHom k T n (Algebra.TensorProduct.productMap _ _ (1 ⊗ₜ[k] sg n i t)) = 1 ⊗ₜ[k] _
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, pull_sg,
          splitHom_succ]))
    (coords_ext fun i t => by
      change Algebra.TensorProduct.productMap _ _ (splitHom k T n (sg (n + 1) i t)) = sg (n + 1) i t
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [splitHom_zero, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
      · rw [splitHom_succ, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, pull_sg])

private theorem splitFirst_pull_zero (n : ℕ) (x : Pw k T n) :
    splitFirst k T n (pull (0 : Fin (n + 1)).succAbove x) = 1 ⊗ₜ x := by
  have h : (splitFirst k T n).toAlgHom.comp (pull (0 : Fin (n + 1)).succAbove) =
      Algebra.TensorProduct.includeRight := coords_ext fun i t => by
    change splitHom k T n (pull _ (sg n i t)) = _
    rw [pull_sg, Fin.succAbove_zero, splitHom_succ]; rfl
  exact DFunLike.congr_fun h x

private theorem splitFirst_pull_succ (n : ℕ) (i : Fin (n + 1)) (x : Pw k T (n + 1)) :
    splitFirst k T (n + 1) (pull i.succ.succAbove x) =
      (pull (k := k) (T := T) i.succAbove).toLinearMap.lTensor T (splitFirst k T n x) := by
  have h : (splitFirst k T (n + 1)).toAlgHom.comp (pull i.succ.succAbove) =
      (Algebra.TensorProduct.map (AlgHom.id k T) (pull i.succAbove)).comp
        (splitFirst k T n).toAlgHom := coords_ext fun j t => by
    change splitHom k T (n + 1) (pull _ (sg (n + 1) j t)) =
      Algebra.TensorProduct.map _ _ (splitHom k T n (sg (n + 1) j t))
    rw [pull_sg]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.succ_succAbove_zero, splitHom_zero, splitHom_zero, Algebra.TensorProduct.map_tmul,
        map_one, AlgHom.id_apply]
    · rw [Fin.succ_succAbove_succ, splitHom_succ, splitHom_succ, Algebra.TensorProduct.map_tmul,
        map_one, pull_sg]
  exact DFunLike.congr_fun h x

private theorem splitFirst_am (n : ℕ) (x : Pw k T (n + 1)) : splitFirst k T (n + 1) (am (n + 1) x) =
    1 ⊗ₜ x - (am n).lTensor T (splitFirst k T n x) := by
  have h : (am (k := k) (T := T) n).lTensor T = ∑ i : Fin (n + 1), (-1 : k) ^ (i : ℕ) •
      (pull (k := k) (T := T) i.succAbove).toLinearMap.lTensor T := by
    change LinearMap.lTensorHom T (am n) = _
    rw [am, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [am, Fin.sum_univ_succ, h]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_neg,
    map_sum, map_smul, AlgHom.toLinearMap_apply, splitFirst_pull_zero, splitFirst_pull_succ,
    Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

variable (M : Type u) [AddCommGroup M] [Module k M]

/- The terms of the complex as iterated tensor products. -/
private noncomputable def toTerm : ∀ n, Pw k T n ⊗[k] M ≃ₗ[k] term k T M n
  | 0 => ((PiTensorProduct.isEmptyEquiv (Fin 0)).rTensor M).trans (TensorProduct.lid k M)
  | n + 1 => (((splitFirst k T n).toLinearEquiv.rTensor M).trans
      (TensorProduct.assoc k T (Pw k T n) M)).trans ((toTerm n).lTensor T)

private theorem toTerm_am (n : ℕ) (x : Pw k T n ⊗[k] M) :
    toTerm k T M (n + 1) ((am n).rTensor M x) = differential k T M n (toTerm k T M n x) := by
  have h1 : ∀ (n : ℕ) (a : Pw k T n) (m : M), (toTerm k T M n).lTensor T
      (TensorProduct.assoc k T (Pw k T n) M ((1 ⊗ₜ a) ⊗ₜ m)) =
        (1 : T) ⊗ₜ toTerm k T M n (a ⊗ₜ m) := fun n a m => rfl
  induction n with
  | zero =>
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m =>
      change (toTerm k T M 0).lTensor T (TensorProduct.assoc k T (Pw k T 0) M
        (splitFirst k T 0 (am 0 a) ⊗ₜ m)) = _
      rw [am, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, AlgHom.toLinearMap_apply,
        splitFirst_pull_zero, h1]
      rfl
  | succ n ih =>
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m =>
      change (toTerm k T M (n + 1)).lTensor T (TensorProduct.assoc k T (Pw k T (n + 1)) M
        (splitFirst k T (n + 1) (am (n + 1) a) ⊗ₜ m)) = _
      rw [splitFirst_am, TensorProduct.sub_tmul, map_sub, map_sub, h1]
      change _ = (1 : T) ⊗ₜ toTerm k T M (n + 1) (a ⊗ₜ m) -
        (differential k T M n).lTensor T (toTerm k T M (n + 1) (a ⊗ₜ m))
      congr 1
      change _ = (differential k T M n).lTensor T ((toTerm k T M n).lTensor T
        (TensorProduct.assoc k T (Pw k T n) M (splitFirst k T n a ⊗ₜ m)))
      induction splitFirst k T n a with
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
      | tmul t c => exact congrArg (t ⊗ₜ[k] ·) (ih (c ⊗ₜ m))

/- **The Amitsur complex** of a faithfully flat algebra, tensored with any module, is exact at every
term after the first. -/
theorem am_rTensor_exact [Module.FaithfullyFlat k T] (n : ℕ) :
    Function.Exact ((am (k := k) (T := T) n).rTensor M)
      ((am (k := k) (T := T) (n + 1)).rTensor M) :=
  (Function.Exact.iff_of_ladder_linearEquiv (e₁ := toTerm k T M n) (e₂ := toTerm k T M (n + 1))
    (e₃ := toTerm k T M (n + 2)) (LinearMap.ext fun x => (toTerm_am k T M n x).symm)
    (LinearMap.ext fun x => (toTerm_am k T M (n + 1) x).symm)).mp
      ((extendedAmitsur_exact k T M).2 n)

/- The first map of the Amitsur complex of a faithfully flat algebra is injective. -/
theorem am_rTensor_injective [Module.FaithfullyFlat k T] :
    Function.Injective ((am (k := k) (T := T) 0).rTensor M) := by
  have h : (toTerm k T M 1) ∘ (am 0).rTensor M = differential k T M 0 ∘ toTerm k T M 0 :=
    funext fun x => toTerm_am k T M 0 x
  exact .of_comp (h ▸ (extendedAmitsur_exact k T M).1.comp (toTerm k T M 0).injective)

end Exact

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily

end
