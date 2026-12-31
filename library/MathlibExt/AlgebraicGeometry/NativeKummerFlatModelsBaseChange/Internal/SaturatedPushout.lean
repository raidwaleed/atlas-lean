/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LogStructures
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.ChartMaps
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.MonoidLocalization.Finite

/-!
# The saturated pushout of a Kummer homomorphism

Let `a : P →* Q` be a Kummer homomorphism of cancellative commutative monoids and `b : P →* R` a
homomorphism to a cancellative monoid. The elements of the pushout of the groupifications of `Q`
and `R` with a positive power in the image of `Q` and `R` form the pushout of `Q` and `R` in the
category of saturated monoids. The homomorphism from `R` to this monoid is again Kummer. If `Q` and
`R` are finitely generated and `R` is saturated, then this monoid is finitely generated.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Algebra MathlibExt.AlgebraicGeometry.LogStructures

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

universe w

section Groupification

variable {M G : Type*} [CommMonoid M] [CommGroup G]

private theorem exists_eq_div (x : GrothendieckGroup M) :
    ∃ m n : M, x = GrothendieckGroup.of m / GrothendieckGroup.of n := by
  obtain ⟨m, n, h⟩ := (Localization.monoidOf (⊤ : Submonoid M)).mk'_surjective x
  exact ⟨m, n, (div_eq_iff_eq_mul.mpr (Submonoid.LocalizationMap.mk'_eq_iff_eq_mul _ |>.mp h)).symm⟩

theorem lift_of (f : M →* G) (m : M) : GrothendieckGroup.lift f (GrothendieckGroup.of m) = f m :=
  DFunLike.congr_fun (GrothendieckGroup.lift.symm_apply_apply f) m

end Groupification

/- In a finitely generated abelian group, only finitely many elements have their `n`-th power in a
given finite set, for `n` positive. -/
private theorem finite_setOf_pow_mem {G : Type*} [CommGroup G] [Group.FG G] {n : ℕ} (hn : 0 < n)
    {F : Set G} (hF : F.Finite) : {g : G | g ^ n ∈ F}.Finite := by
  have h₁ : Finite (powMonoidHom n : G →* G).ker := by
    let l : Additive G →ₗ[ℤ] Additive G := LinearMap.lsmul ℤ (Additive G) n
    have : Module.Finite ℤ (Additive G) := Module.Finite.iff_addGroup_fg.mpr inferInstance
    have ht : Module.IsTorsion ℤ (LinearMap.ker l) := by
      intro x
      refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
      exact Subtype.ext x.2
    have := Module.finite_of_fg_torsion (LinearMap.ker l) ht
    refine Finite.of_injective (β := LinearMap.ker l)
      (fun x ↦ ⟨Additive.ofMul x.1, ?_⟩) (fun x y h ↦ ?_)
    · have hx : x.1 ^ n = 1 := x.2
      change (n : ℤ) • Additive.ofMul x.1 = 0
      rw [natCast_zsmul, ← ofMul_pow, hx, ofMul_one]
    · exact Subtype.ext (congrArg (fun z : LinearMap.ker l ↦ (z : Additive G).toMul) h)
  refine hF.preimage' fun g _ ↦ ?_
  by_cases h : ∃ g₀ : G, g₀ ^ n = g
  · obtain ⟨g₀, rfl⟩ := h
    refine ((Set.toFinite ((powMonoidHom n : G →* G).ker : Set G)).image (g₀ * ·)).subset ?_
    intro t ht
    refine ⟨g₀⁻¹ * t, ?_, by simp⟩
    have ht' : t ^ n = g₀ ^ n := ht
    change (g₀⁻¹ * t) ^ n = 1
    rw [mul_pow, ht', inv_pow, inv_mul_cancel]
  · refine Set.finite_empty.subset fun t ht ↦ h ⟨t, ht⟩

section Pushout

variable {P Q R : Type w} [CommMonoid P] [CommMonoid Q] [CommMonoid R] (a : P →* Q) (b : P →* R)

/- The relations of the pushout of the groupifications. -/
def pushoutRelations : Subgroup (GrothendieckGroup Q × GrothendieckGroup R) :=
  (GrothendieckGroup.lift ((GrothendieckGroup.of.comp a).prod
    ((invMonoidHom : GrothendieckGroup R →* GrothendieckGroup R).comp
      (GrothendieckGroup.of.comp b)))).range

private theorem mem_pushoutRelations_iff (x : GrothendieckGroup Q × GrothendieckGroup R) :
    x ∈ pushoutRelations a b ↔ ∃ p p' : P,
      x.1 = GrothendieckGroup.of (a p) / GrothendieckGroup.of (a p') ∧
        x.2 = GrothendieckGroup.of (b p') / GrothendieckGroup.of (b p) := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨p, p', rfl⟩ := exists_eq_div z
    refine ⟨p, p', ?_, ?_⟩
    · rw [map_div, lift_of, lift_of]
      rfl
    · rw [map_div, lift_of, lift_of]
      change (GrothendieckGroup.of (b p))⁻¹ / (GrothendieckGroup.of (b p'))⁻¹ = _
      rw [div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  · rintro ⟨p, p', h₁, h₂⟩
    refine ⟨GrothendieckGroup.of p / GrothendieckGroup.of p', ?_⟩
    rw [map_div, lift_of, lift_of]
    refine Prod.ext h₁.symm ?_
    change (GrothendieckGroup.of (b p))⁻¹ / (GrothendieckGroup.of (b p'))⁻¹ = _
    rw [h₂, div_inv_eq_mul, mul_comm, div_eq_mul_inv]

/- The pushout of the groupifications. -/
abbrev GroupPushout : Type _ :=
  (GrothendieckGroup Q × GrothendieckGroup R) ⧸ pushoutRelations a b

/- The homomorphism from `Q` to the pushout of the groupifications. -/
def groupPushoutInl : Q →* GroupPushout a b :=
  ((QuotientGroup.mk' _).comp (MonoidHom.inl _ _)).comp GrothendieckGroup.of

/- The homomorphism from `R` to the pushout of the groupifications. -/
def groupPushoutInr : R →* GroupPushout a b :=
  ((QuotientGroup.mk' _).comp (MonoidHom.inr _ _)).comp GrothendieckGroup.of

private theorem groupPushout_condition (p : P) :
    groupPushoutInl a b (a p) = groupPushoutInr a b (b p) := by
  change QuotientGroup.mk' (pushoutRelations a b) _ = QuotientGroup.mk' (pushoutRelations a b) _
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    mem_pushoutRelations_iff]
  refine ⟨1, p, ?_, ?_⟩
  · simp
  · simp

/- Every element of the pushout of the groupifications is a quotient of products of elements of
`Q` and `R`. -/
private theorem groupPushout_exists_eq (g : GroupPushout a b) : ∃ (q q' : Q) (r r' : R),
    g = groupPushoutInl a b q * groupPushoutInr a b r /
      (groupPushoutInl a b q' * groupPushoutInr a b r') := by
  obtain ⟨⟨x, y⟩, rfl⟩ := QuotientGroup.mk'_surjective _ g
  obtain ⟨q, q', rfl⟩ := exists_eq_div x
  obtain ⟨r, r', rfl⟩ := exists_eq_div y
  refine ⟨q, q', r, r', ?_⟩
  change _ = QuotientGroup.mk' _ _ * QuotientGroup.mk' _ _ /
    (QuotientGroup.mk' _ _ * QuotientGroup.mk' _ _)
  rw [← map_mul, ← map_mul]
  refine Eq.trans ?_ (map_div (QuotientGroup.mk' _) _ _)
  refine congrArg (QuotientGroup.mk' _) (Prod.ext ?_ ?_)
  · change _ = _ * 1 / (_ * 1)
    rw [mul_one, mul_one]
    rfl
  · change _ = 1 * _ / (1 * _)
    rw [one_mul, one_mul]
    rfl

private theorem groupPushoutInr_injective [IsCancelMul Q] [IsCancelMul R]
    (ha : Function.Injective a) : Function.Injective (groupPushoutInr a b) := by
  intro r r' h
  change QuotientGroup.mk' (pushoutRelations a b) _ =
    QuotientGroup.mk' (pushoutRelations a b) _ at h
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    mem_pushoutRelations_iff] at h
  obtain ⟨p, p', h₁, h₂⟩ := h
  have h₁' : (1 : GrothendieckGroup Q) =
      GrothendieckGroup.of (a p) / GrothendieckGroup.of (a p') := by simpa using h₁
  have h₃ : p = p' := ha (GrothendieckGroup.of_injective (div_eq_one.mp h₁'.symm))
  subst h₃
  have h₂' : (GrothendieckGroup.of r)⁻¹ * GrothendieckGroup.of r' = 1 := by simpa using h₂
  exact GrothendieckGroup.of_injective (inv_mul_eq_one.mp h₂')

/- The elements of the pushout of the groupifications with a positive power in the image of `Q`
and `R`. -/
def saturatedPushout : Submonoid (GroupPushout a b) where
  carrier := {g | ∃ n : ℕ, 0 < n ∧ ∃ (q : Q) (r : R),
    groupPushoutInl a b q * groupPushoutInr a b r = g ^ n}
  one_mem' := ⟨1, one_pos, 1, 1, by simp⟩
  mul_mem' := by
    rintro g h ⟨n, hn, q, r, e⟩ ⟨m, hm, q', r', e'⟩
    refine ⟨n * m, Nat.mul_pos hn hm, q ^ m * q' ^ n, r ^ m * r' ^ n, ?_⟩
    rw [mul_pow, pow_mul, ← e, mul_comm n m, pow_mul, ← e', map_mul, map_mul, map_pow, map_pow,
      map_pow, map_pow, mul_pow, mul_pow]
    exact mul_mul_mul_comm _ _ _ _

/- The homomorphism from `Q` to the saturated pushout. -/
def saturatedPushoutInl : Q →* saturatedPushout a b :=
  (groupPushoutInl a b).codRestrict _ fun q ↦ ⟨1, one_pos, q, 1, by simp⟩

/- The homomorphism from `R` to the saturated pushout. -/
def saturatedPushoutInr : R →* saturatedPushout a b :=
  (groupPushoutInr a b).codRestrict _ fun r ↦ ⟨1, one_pos, 1, r, by simp⟩

theorem saturatedPushout_condition (p : P) :
    saturatedPushoutInl a b (a p) = saturatedPushoutInr a b (b p) :=
  Subtype.ext (groupPushout_condition a b p)

instance : IsCancelMul (saturatedPushout a b) := inferInstance

theorem hasRoots_saturatedPushout : HasRoots (saturatedPushout a b) := by
  intro x y z n hn h
  obtain ⟨m, hm, q, r, e⟩ := z.2
  have h' : (x : GroupPushout a b) ^ n = y ^ n * z := congrArg Subtype.val h
  refine ⟨⟨(y : GroupPushout a b)⁻¹ * x, n * m, Nat.mul_pos hn hm, q, r, ?_⟩,
    Subtype.ext (by simp)⟩
  rw [e, pow_mul, mul_pow, h', inv_pow, inv_mul_cancel_left]

/- The homomorphism from `R` to the saturated pushout is Kummer. -/
theorem isKummerMonoidMap_saturatedPushoutInr [IsCancelMul Q] [IsCancelMul R]
    (ha : IsKummerMonoidMap (CommMonCat.ofHom a)) :
    IsKummerMonoidMap (CommMonCat.ofHom (saturatedPushoutInr a b)) := by
  refine ⟨fun r r' h ↦ groupPushoutInr_injective a b ha.1 (congrArg Subtype.val h), fun s ↦ ?_⟩
  obtain ⟨n, hn, q, r, e⟩ := s.2
  obtain ⟨m, hm, p, hp⟩ := ha.2 q
  have hp' : a p = q ^ m := hp
  refine ⟨n * m, Nat.mul_pos hn hm, b p * r ^ m, Subtype.ext ?_⟩
  change groupPushoutInr a b (b p * r ^ m) = (s : GroupPushout a b) ^ (n * m)
  rw [pow_mul, ← e, mul_pow, ← map_pow, ← hp', groupPushout_condition, map_mul, map_pow]

/- If `Q` is finitely generated then a common power of all its elements lies in the image of
`P`. -/
private theorem exists_common_pow [IsMulFG Q] (ha : IsKummerMonoidMap (CommMonCat.ofHom a)) :
    ∃ n : ℕ, 0 < n ∧ ∀ q : Q, ∃ p : P, a p = q ^ n := by
  classical
  obtain ⟨F, hF⟩ := Monoid.exists_of_isMulFG Q
  choose m hm p hp using show ∀ q : Q, ∃ n : ℕ, 0 < n ∧ ∃ p : P, a p = q ^ n from ha.2
  refine ⟨∏ q ∈ F, m q, Finset.prod_pos fun q _ ↦ hm q, fun q ↦ ?_⟩
  have hq : q ∈ Submonoid.closure (F : Set Q) := hF ▸ Submonoid.mem_top q
  induction hq using Submonoid.closure_induction with
  | mem q hq =>
    refine ⟨p q ^ ∏ x ∈ F.erase q, m x, ?_⟩
    rw [map_pow, hp, ← pow_mul, Finset.mul_prod_erase F m hq]
  | one => exact ⟨1, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p₁, h₁⟩ := hx
    obtain ⟨p₂, h₂⟩ := hy
    exact ⟨p₁ * p₂, by rw [map_mul, h₁, h₂, mul_pow]⟩

/- If `R` is saturated then a common power of all elements of the saturated pushout lies in the
image of `R`. -/
private theorem exists_common_pow_saturatedPushout [IsCancelMul Q] [IsCancelMul R] [IsMulFG Q]
    (ha : IsKummerMonoidMap (CommMonCat.ofHom a)) (hR : HasRoots R) :
    ∃ n : ℕ, 0 < n ∧ ∀ s : saturatedPushout a b, ∃ r : R, groupPushoutInr a b r =
      (s : GroupPushout a b) ^ n := by
  obtain ⟨n, hn, h⟩ := exists_common_pow a ha
  refine ⟨n, hn, fun s ↦ ?_⟩
  obtain ⟨q, q', r, r', hs⟩ := groupPushout_exists_eq a b s
  obtain ⟨p, hp⟩ := h q
  obtain ⟨p', hp'⟩ := h q'
  have hs' : (s : GroupPushout a b) ^ n =
      groupPushoutInr a b (b p * r ^ n) / groupPushoutInr a b (b p' * r' ^ n) := by
    rw [hs, div_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow, ← hp, ← hp',
      groupPushout_condition, groupPushout_condition, ← map_mul, ← map_mul]
  obtain ⟨m, hm, t, ht⟩ := (isKummerMonoidMap_saturatedPushoutInr a b ha).2 s
  have ht' : groupPushoutInr a b t = (s : GroupPushout a b) ^ m := congrArg Subtype.val ht
  obtain ⟨w, hw⟩ := hR (b p * r ^ n) (b p' * r' ^ n) (t ^ n) m hm (by
    apply groupPushoutInr_injective a b ha.1
    rw [map_mul, map_pow, map_pow, map_pow, ht', pow_right_comm, hs', div_pow,
      mul_div_cancel])
  exact ⟨w, by rw [hs', hw, map_mul, mul_div_cancel_left]⟩

/- The saturated pushout is finitely generated. -/
theorem isMulFG_saturatedPushout [IsCancelMul Q] [IsCancelMul R] [IsMulFG Q] [IsMulFG R]
    (ha : IsKummerMonoidMap (CommMonCat.ofHom a)) (hR : HasRoots R) :
    IsMulFG (saturatedPushout a b) := by
  classical
  obtain ⟨n, hn, h⟩ := exists_common_pow_saturatedPushout a b ha hR
  obtain ⟨F, hF⟩ := Monoid.exists_of_isMulFG R
  let ρ (f : R → ℕ) : R := ∏ x ∈ F, x ^ f x
  have hρ (r : R) : ∃ f, ρ f = r := by
    obtain ⟨f, -, hf⟩ := Submonoid.mem_closure_finset.mp (hF ▸ Submonoid.mem_top r)
    exact ⟨f, hf⟩
  -- The finitely many products of powers with small exponents.
  let E : Set (GroupPushout a b) :=
    Set.range fun f : F → Fin n ↦ groupPushoutInr a b (∏ x : F, (x : R) ^ (f x : ℕ))
  have hT : {g : GroupPushout a b | g ^ n ∈ E}.Finite :=
    finite_setOf_pow_mem hn (Set.finite_range _)
  have hT' : {s : saturatedPushout a b | (s : GroupPushout a b) ^ n ∈ E}.Finite :=
    Set.Finite.preimage (f := ((↑) : saturatedPushout a b → GroupPushout a b))
      Subtype.val_injective.injOn hT
  refine Monoid.isMulFG_iff_finite.mpr ⟨saturatedPushoutInr a b '' F ∪
    {s | (s : GroupPushout a b) ^ n ∈ E}, (F.finite_toSet.image _).union hT', ?_⟩
  rw [_root_.eq_top_iff]
  intro s _
  obtain ⟨r, hr⟩ := h s
  obtain ⟨c, rfl⟩ := hρ r
  let d : R := ρ fun x ↦ c x / n
  have hd : ρ c = d ^ n * ρ (fun x ↦ c x % n) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  have ht : ((groupPushoutInr a b d)⁻¹ * s) ^ n = groupPushoutInr a b (ρ fun x ↦ c x % n) := by
    rw [mul_pow, ← hr, hd, map_mul, map_pow, inv_pow, inv_mul_cancel_left]
  let t : saturatedPushout a b := ⟨(groupPushoutInr a b d)⁻¹ * s, n, hn, 1, _, by
    rw [map_one, one_mul, ht]⟩
  have hs : s = saturatedPushoutInr a b d * t := Subtype.ext (mul_inv_cancel_left _ _).symm
  rw [hs]
  refine mul_mem ?_ (Submonoid.subset_closure (Or.inr ?_))
  · have : saturatedPushoutInr a b d = ∏ x ∈ F, saturatedPushoutInr a b x ^ (c x / n) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun x _ ↦ map_pow _ _ _
    rw [this]
    exact prod_mem fun x hx ↦ pow_mem (Submonoid.subset_closure (Or.inl ⟨x, hx, rfl⟩)) _
  · refine ⟨fun x ↦ ⟨c x % n, Nat.mod_lt _ hn⟩, ?_⟩
    change groupPushoutInr a b (∏ x : F, (x : R) ^ (c x % n)) = _ ^ n
    rw [Finset.prod_coe_sort F fun x ↦ x ^ (c x % n)]
    exact ht.symm

section Desc

variable {M : Type*} [CommMonoid M] {α : Q →* M} {β : R →* M}

private theorem pushoutRelations_le_ker (h : ∀ p, α (a p) = β (b p)) : pushoutRelations a b ≤
    ((GrothendieckGroup.lift (GrothendieckGroup.of.comp α)).coprod
      (GrothendieckGroup.lift (GrothendieckGroup.of.comp β))).ker := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨p, p', h₁, h₂⟩ := (mem_pushoutRelations_iff a b _).mp hxy
  obtain rfl : x = _ := h₁
  obtain rfl : y = _ := h₂
  rw [MonoidHom.mem_ker, MonoidHom.coprod_apply, map_div, map_div, lift_of, lift_of, lift_of,
    lift_of]
  change GrothendieckGroup.of (α (a p)) / GrothendieckGroup.of (α (a p')) *
    (GrothendieckGroup.of (β (b p')) / GrothendieckGroup.of (β (b p))) = 1
  rw [h, h, div_mul_div_comm, mul_comm, div_self']

/- Homomorphisms from `Q` and `R` to a saturated monoid that agree on `P` factor through the
saturated pushout. -/
theorem exists_saturatedPushout_desc [IsCancelMul M] (hM : HasRoots M)
    (h : ∀ p, α (a p) = β (b p)) :
    ∃ σ : saturatedPushout a b →* M, σ.comp (saturatedPushoutInl a b) = α ∧
      σ.comp (saturatedPushoutInr a b) = β := by
  let τ : GroupPushout a b →* GrothendieckGroup M :=
    QuotientGroup.lift _ _ (pushoutRelations_le_ker a b h)
  have hα (q : Q) : τ (groupPushoutInl a b q) = GrothendieckGroup.of (α q) := by
    change GrothendieckGroup.lift (GrothendieckGroup.of.comp α) (GrothendieckGroup.of q) *
      GrothendieckGroup.lift (GrothendieckGroup.of.comp β) 1 = _
    rw [lift_of, map_one, mul_one]
    rfl
  have hβ (r : R) : τ (groupPushoutInr a b r) = GrothendieckGroup.of (β r) := by
    change GrothendieckGroup.lift (GrothendieckGroup.of.comp α) 1 *
      GrothendieckGroup.lift (GrothendieckGroup.of.comp β) (GrothendieckGroup.of r) = _
    rw [lift_of, map_one, one_mul]
    rfl
  have hτ (s : saturatedPushout a b) : ∃ m : M, GrothendieckGroup.of m = τ s := by
    obtain ⟨n, hn, q, r, e⟩ := s.2
    obtain ⟨x, y, hxy⟩ := exists_eq_div (τ s)
    have e' : (GrothendieckGroup.of x / GrothendieckGroup.of y) ^ n =
        GrothendieckGroup.of (α q * β r) := by
      rw [← hxy, ← map_pow, ← e, map_mul, hα, hβ, map_mul]
    obtain ⟨w, hw⟩ := hM x y (α q * β r) n hn (by
      apply GrothendieckGroup.of_injective
      rw [map_pow, map_mul, map_pow, ← e', div_pow, mul_div_cancel])
    exact ⟨w, by rw [hxy, hw, map_mul, mul_div_cancel_left]⟩
  choose σ hσ using hτ
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := fun s t ↦ ?_ }, ?_, ?_⟩
  · apply GrothendieckGroup.of_injective
    rw [hσ, map_one]
    exact map_one τ
  · apply GrothendieckGroup.of_injective
    rw [map_mul, hσ, hσ, hσ]
    exact map_mul τ _ _
  · ext q
    exact GrothendieckGroup.of_injective ((hσ _).trans (hα q))
  · ext r
    exact GrothendieckGroup.of_injective ((hσ _).trans (hβ r))

/- Homomorphisms from the saturated pushout to a cancellative monoid are determined by their
restrictions to `Q` and `R`. -/
theorem saturatedPushout_hom_ext [IsCancelMul M] {σ τ : saturatedPushout a b →* M}
    (h₁ : ∀ q, σ (saturatedPushoutInl a b q) = τ (saturatedPushoutInl a b q))
    (h₂ : ∀ r, σ (saturatedPushoutInr a b r) = τ (saturatedPushoutInr a b r)) : σ = τ := by
  ext s
  obtain ⟨q, q', r, r', hs⟩ := groupPushout_exists_eq a b s
  have hs' : s * (saturatedPushoutInl a b q' * saturatedPushoutInr a b r') =
      saturatedPushoutInl a b q * saturatedPushoutInr a b r := by
    apply Subtype.ext
    exact eq_div_iff_mul_eq'.mp hs
  have e₁ := congrArg σ hs'
  have e₂ := congrArg τ hs'
  rw [map_mul, map_mul, map_mul, h₁, h₁, h₂, h₂] at e₁
  rw [map_mul, map_mul, map_mul] at e₂
  exact mul_right_cancel (e₁.trans e₂.symm)

end Desc

end Pushout

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
