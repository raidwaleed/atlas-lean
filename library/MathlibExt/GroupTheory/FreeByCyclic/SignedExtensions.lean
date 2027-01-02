/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.ResiduallyFinite
public import MathlibExt.GroupTheory.FreeByCyclic.BoundarySeparation
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import MathlibExt.GroupTheory.FreeGroup.ConjugacyClassOrbit
import MathlibExt.GroupTheory.FreeGroup.CyclicEnds
import MathlibExt.GroupTheory.FreeGroup.FreeByFinite
import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite

/-!
# Normal forms for signed extensions

We model the free product of a group `A` and a free group on `I` by a semidirect product.
A signed extension of an automorphism of `A` multiplies each new generator on both sides by
elements of `A`. In a reduced word we count only the new letters; this length satisfies the
four-point inequality of a tree.
A twisted class of positive minimal length can be studied using prefixes and affine orbits
in `A`. When `A` is free of finite rank, adjoining a marker reduces affine orbits to orbits
of conjugacy classes. These facts are used in the separation of twisted classes with a
prescribed residue.
-/

namespace MathlibExt.GroupTheory.FreeByCyclic.Internal

open Multiplicative SemidirectProduct
open MathlibExt.GroupTheory.FreeByFinite.Internal

-- A map equivariant for two permutations is equivariant for their integral powers.
public theorem transport_iter {X Y : Type}
    (u : Equiv.Perm X) (v : Equiv.Perm Y)
    (p : X → Y) (hp : ∀ w, p (u w) = v (p w)) (j : ℤ) (w : X) :
    p ((u ^ j) w) = (v ^ j) (p w) := by
  have hi : ∀ w, p (u⁻¹ w) = v⁻¹ (p w) := by
    intro x
    apply v.injective
    rw [← hp]
    simp
  induction j using Int.induction_on generalizing w with
  | zero => simp
  | succ i ih => rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hp]
  | pred i ih => rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hi]

-- An equivariant homomorphism is equivariant for all integral powers.
public theorem power_equivariant {F D : Type} [Group F] [Group D] {α : MulAut F} {β : MulAut D}
    (p : F →* D) (h : ∀ u, p (α u) = β (p u)) (i : ℤ) (u : F) :
    p ((α ^ i) u) = (β ^ i) (p u) := by
  have he := transport_iter (MulAction.toPermHom (MulAut F) F α)
    (MulAction.toPermHom (MulAut D) D β) p h i u
  rw [← map_zpow, ← map_zpow] at he
  exact he

section

variable {A I : Type} [Group A]

/- The action of an element of `A` on the free group with basis `A × I`. -/
private def shift (I : Type) (a : A) : MulAut (FreeGroup (A × I)) :=
  FreeGroup.freeGroupCongr ((Equiv.mulLeft a).prodCongr (Equiv.refl _))

/- The action of an element of `A` on a generator. -/
private theorem shift_gen (a b : A) (i : I) :
    shift I a (FreeGroup.of (b, i)) = FreeGroup.of (a * b, i) := FreeGroup.map.of

-- The action of `A` on the free group with basis `A × I`.
@[nolint docBlame]
public def shifts (A I : Type) [Group A] : A →* MulAut (FreeGroup (A × I)) :=
  MonoidHom.mk' (shift I) fun a b => by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    rintro ⟨c, i⟩
    simp [shift_gen, mul_assoc]

-- The free product `A * F(I)`, as a semidirect product.
@[nolint docBlame]
public abbrev Extension (A I : Type) [Group A] := FreeGroup (A × I) ⋊[shifts A I] A

end

namespace Extension

section

variable {A B I G : Type} [Group A] [Group B] [Group G]

-- The inclusion of the factor `A`.
@[expose, nolint docBlame] public def base (I : Type) : A →* Extension A I := inr

-- The letter with a given index and sign.
@[expose, nolint docBlame] public def letter (A : Type) [Group A] (s : I × Bool) : Extension A I :=
  inl (FreeGroup.mk [((1, s.1), s.2)])

private theorem move_letter (a : A) (s : I × Bool) :
    base I a * letter A s = inl (FreeGroup.mk [((a, s.1), s.2)]) * base I a := by
  have ha : (shifts A I) a (FreeGroup.of (1, s.1)) = FreeGroup.of (a, s.1) := by
    change shift I a _ = _
    rw [shift_gen, mul_one]
  refine SemidirectProduct.ext ?_ (by simp [letter, base])
  simp only [base, letter, mul_left, left_inr, left_inl, right_inl, right_inr, one_mul,
    map_one, mul_one]
  cases s with
  | mk i sign =>
    cases sign with
    | false => rw [FreeGroup.mk_eq_inv_of, FreeGroup.mk_eq_inv_of, map_inv, ha]
    | true => exact ha

-- The homomorphism with given values on the factor and on the letters.
@[expose, nolint docBlame] public def lift (j : A →* G) (t : I → G) : Extension A I →* G :=
  SemidirectProduct.lift (FreeGroup.lift (fun z : A × I => j z.1 * t z.2 * (j z.1)⁻¹)) j
    fun a => by
      apply FreeGroup.ext_hom
      rintro ⟨b, i⟩
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [show (shifts A I) a (FreeGroup.of (b, i)) = FreeGroup.of (a * b, i) from shift_gen a b i]
      simp [MulAut.conj_apply, mul_assoc]

-- The values of the lift on the factor.
public theorem lift_base (j : A →* G) (t : I → G) (a : A) :
    lift j t (base I a) = j a := by simp [lift, base]

-- The values of the lift on the letters.
public theorem lift_letter (j : A →* G) (t : I → G) (i : I) :
    lift j t (letter A (i, true)) = t i := by
  change lift j t (inl (FreeGroup.of (1, i))) = _
  simp [lift]

private theorem letter_inv (i : I) : letter A (i, false) = (letter A (i, true))⁻¹ := by
  simp only [letter, FreeGroup.mk_eq_inv_of, FreeGroup.mk_eq_of, map_inv]

-- Two homomorphisms that agree on the factor and on the letters are equal.
public theorem hom_ext {f g : Extension A I →* G}
    (hj : ∀ a, f (base I a) = g (base I a))
    (ht : ∀ i, f (letter A (i, true)) = g (letter A (i, true))) : f = g := by
  apply SemidirectProduct.hom_ext
  · apply FreeGroup.ext_hom
    rintro ⟨a, i⟩
    have h : (inl (FreeGroup.of (a, i)) : Extension A I) =
        base I a * letter A (i, true) * (base I a)⁻¹ := by
      rw [move_letter, mul_inv_cancel_right]
      rfl
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h]
    simp only [map_mul, map_inv, hj, ht]
  · exact MonoidHom.ext hj

-- The automorphism `α` extends `ψ` and sends each letter `s` to `L s * s * (L s̄)⁻¹`.
@[expose, nolint docBlame]
public def Signed (ψ : MulAut A) (L : I × Bool → A) (α : MulAut (Extension A I)) : Prop :=
  (∀ a, α (base I a) = base I (ψ a)) ∧ ∀ s, α (letter A s) =
    base I (L s) * letter A s * (base I (L (s.1, !s.2)))⁻¹

/- The homomorphism that extends `p` and sends each letter `s` to `L s * s * (L s̄)⁻¹`. -/

private def substitution (p : A →* B) (L : I × Bool → B) : Extension A I →* Extension B I :=
  lift ((base I).comp p) (fun i => base I (L (i, true)) * letter B (i, true) *
    (base I (L (i, false)))⁻¹)

private theorem subst_base (p : A →* B) (L : I × Bool → B) (a : A) :
    substitution p L (base I a) = base I (p a) := by rw [substitution, lift_base]; rfl

private theorem subst_letter (p : A →* B) (L : I × Bool → B) (s : I × Bool) :
    substitution p L (letter A s) =
    base I (L s) * letter B s * (base I (L (s.1, !s.2)))⁻¹ := by
  rcases s with ⟨i, _ | _⟩
  · rw [letter_inv, map_inv, letter_inv, substitution, lift_letter]
    simp [mul_assoc]
  · exact lift_letter _ _ _

/- The substitution with inverse labels is inverse to the given one. -/
private theorem subst_inverse (ψ : MulAut A) (L : I × Bool → A) (p : A →* A)
    (hp : ∀ a, ψ (p a) = a) (R : I × Bool → A) (hr : ∀ s, ψ (R s) = (L s)⁻¹) :
    (substitution ψ.toMonoidHom L).comp (substitution p R) = MonoidHom.id _ := by
  apply hom_ext
  · intro a; simp [subst_base, hp]
  · intro i
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, subst_letter, map_mul, map_inv,
      subst_base, MulEquiv.coe_toMonoidHom, hr]
    simp
    group

-- The automorphism that extends `ψ` and sends each letter `s` to `L s * s * (L s̄)⁻¹`.
@[nolint docBlame]
public def signedAut (ψ : MulAut A) (L : I × Bool → A) : MulAut (Extension A I) :=
  let R := fun s => ψ.symm (L s)⁻¹
  { toFun := substitution ψ.toMonoidHom L
    invFun := substitution ψ.symm.toMonoidHom R
    left_inv := by exact DFunLike.congr_fun (subst_inverse ψ.symm R ψ.toMonoidHom
      (fun _ => ψ.symm_apply_apply _) L (by simp [R]))
    right_inv := by exact DFunLike.congr_fun (subst_inverse ψ L ψ.symm.toMonoidHom
      (fun _ => ψ.apply_symm_apply _) R (by simp [R]))
    map_mul' := map_mul _ }

-- The defining property of `signedAut`.
public theorem signedAut_spec (ψ : MulAut A) (L : I × Bool → A) :
    Signed ψ L (signedAut ψ L) :=
  ⟨subst_base _ _, subst_letter _ _⟩

-- The homomorphism that is `p` on the factor and the identity on the letters.
@[expose, nolint docBlame]
public def project (I : Type) (p : A →* B) : Extension A I →* Extension B I :=
  lift ((base I).comp p) (fun i => letter B (i, true))

-- The values of the projection on the factor.
public theorem project_base (p : A →* B) (a : A) :
    project I p (base I a) = base I (p a) := by rw [project, lift_base]; rfl

-- The values of the projection on the letters.
public theorem project_letter (p : A →* B) (s : I × Bool) :
    project I p (letter A s) = letter B s := by
  rcases s with ⟨i, _ | _⟩
  · rw [letter_inv, map_inv, letter_inv, project, lift_letter]
  · exact lift_letter _ _ _

-- The projection intertwines the signed automorphisms when `p` intertwines the factors.
public theorem project_equivariant {ψ : MulAut A} {φ : MulAut B} {L : I × Bool → A}
    {α : MulAut (Extension A I)} (hs : Signed ψ L α)
    (p : A →* B) (hp : ∀ a, p (ψ a) = φ (p a)) (x : Extension A I) :
    project I p (α x) = signedAut φ (p ∘ L) (project I p x) := by
  have h := signedAut_spec φ (p ∘ L)
  have he : (project I p).comp α.toMonoidHom =
      (signedAut φ (p ∘ L)).toMonoidHom.comp (project I p) := by
    apply hom_ext
    · intro a; simp [project_base, hs.1, h.1, hp]
    · intro i
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hs.2, map_mul, map_inv,
        project_base, project_letter, h.2, Function.comp_apply]
  exact DFunLike.congr_fun he x

end

section

variable {Q I : Type} [Group Q]

/- The powers of a signed automorphism are signed. -/
private theorem signed_power (ψ : MulAut Q) (L : I × Bool → Q) (n : ℕ) :
    ∃ D : I × Bool → Q, Signed (ψ ^ n) D ((signedAut ψ L) ^ n) := by
  have hs := signedAut_spec ψ L
  induction n with
  | zero =>
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro a; simp
    · intro i; simp
  | succ n ih =>
    obtain ⟨D, hD, hD'⟩ := ih
    refine ⟨fun i => ψ (D i) * L i, ?_, ?_⟩
    · intro a; rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hD, hs.1]
    · intro s
      rw [pow_succ', MulAut.mul_apply, hD']
      simp only [map_mul, map_inv, hs.1, hs.2]
      group

variable [Finite Q] [Finite I]

-- Over a finite factor with finitely many new letters a signed automorphism has finite order.
public theorem signed_periodic (ψ : MulAut Q) (L : I × Bool → Q) :
    ∃ m : ℕ, 0 < m ∧ signedAut ψ L ^ m = 1 := by
  classical
  choose D hD using signed_power ψ L
  let f := fun i : ℕ => (ψ ^ i, D i)
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hd : D a = D b := congrArg Prod.snd he
  have hp : ψ ^ a = ψ ^ b := congrArg Prod.fst he
  have heq : signedAut ψ L ^ a = signedAut ψ L ^ b := by
    apply MulEquiv.toMonoidHom_injective
    apply hom_ext
    · intro q; simp only [MulEquiv.coe_toMonoidHom, (hD a).1, (hD b).1, hp]
    · intro i; simp only [MulEquiv.coe_toMonoidHom, (hD a).2, (hD b).2, hd]
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨b - a, by omega, by rw [pow_sub _ h.le, heq, mul_inv_cancel]⟩
  · exact ⟨a - b, by omega, by rw [pow_sub _ h.le, heq, mul_inv_cancel]⟩

-- The extension of a finite group by finitely many letters is finitely generated.
public theorem finite_extension_fg : Group.FG (Extension Q I) := by
  let A := (inl : FreeGroup (Q × I) →* Extension Q I)
  let B := (base I : Q →* Extension Q I)
  have ht : (A.range ⊔ B.range) = ⊤ := by
    apply top_unique
    intro x _
    rw [← inl_left_mul_inr_right x]
    exact Subgroup.mul_mem_sup ⟨x.left, rfl⟩ ⟨x.right, rfl⟩
  rw [Group.fg_def, ← ht]
  have ha : Group.FG A.range := Group.fg_of_surjective A.rangeRestrict_surjective
  have hb : Group.FG B.range := Group.fg_of_surjective B.rangeRestrict_surjective
  exact Subgroup.FG.sup ha hb

omit [Finite I] in
-- Over a finite factor there is a free subgroup of finite index, namely the kernel of the
-- projection onto the factor.
public theorem finite_extension_free : ∃ H : Subgroup (Extension Q I),
    H.FiniteIndex ∧ IsFreeGroup H := by
  let H := (rightHom : Extension Q I →* Q).ker
  refine ⟨H, inferInstance, ?_⟩
  have he : ∀ x : H, x.val.right = 1 := fun x => x.property
  let j : H →* FreeGroup (Q × I) := MonoidHom.mk' (fun x => x.val.left) (by
    intro x y
    change (x.val * y.val).left = _
    rw [mul_left, he, map_one, MulAut.one_apply])
  have hj : Function.Injective j := fun x y h =>
    Subtype.ext (SemidirectProduct.ext h ((he x).trans (he y).symm))
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hj).symm

end

section

variable {A I : Type} [Group A] [DecidableEq A] [DecidableEq I]

-- The number of letters in the normal form.
@[expose, nolint docBlame] public def distBase (x : Extension A I) := FreeGroup.norm x.left

private theorem base_zero (a : A) : distBase (base I a) = 0 := by simp [distBase, base]

-- An element without letters lies in the factor.
public theorem zero_base {x : Extension A I} (h : distBase x = 0) : x = base I x.right := by
  exact SemidirectProduct.ext (FreeGroup.norm_eq_zero.mp h) rfl

private theorem letter_one (s : I × Bool) : distBase (letter A s) = 1 := by
  rcases s with ⟨i, _ | _⟩
  · simp [distBase, letter, FreeGroup.mk_eq_inv_of]
  · simp [distBase, letter, FreeGroup.mk_eq_of]

private theorem norm_permute {J : Type} [DecidableEq J] (e : Equiv.Perm J) (w : FreeGroup J) :
    FreeGroup.norm (FreeGroup.freeGroupCongr e w) = FreeGroup.norm w := by
  have h : ∀ (σ : Equiv.Perm J) (g : FreeGroup J),
      FreeGroup.norm (FreeGroup.freeGroupCongr σ g) ≤ FreeGroup.norm g := by
    intro σ g
    change FreeGroup.norm (FreeGroup.map σ g) ≤ _
    conv_lhs => rw [← FreeGroup.mk_toWord (x := g), FreeGroup.map.mk]
    exact FreeGroup.norm_mk_le.trans (by rw [List.length_map]; exact le_rfl)
  refine (h _ _).antisymm ?_
  simpa only [← FreeGroup.freeGroupCongr_symm, MulEquiv.symm_apply_apply] using
    h e.symm (FreeGroup.freeGroupCongr e w)

private theorem shift_length (a : A) (w : FreeGroup (A × I)) :
    FreeGroup.norm (shifts A I a w) = FreeGroup.norm w := norm_permute _ w

private theorem distance_formula (x y : Extension A I) :
    distBase (x⁻¹ * y) = FreeGroup.norm (x.left⁻¹ * y.left) := by
  rw [distBase, mul_left, inv_left, inv_right, ← map_mul, shift_length]

/- An element and its inverse have the same number of letters. -/
private theorem distance_inv (x : Extension A I) : distBase x⁻¹ = distBase x := by
  rw [distBase, inv_left, shift_length, FreeGroup.norm_inv_eq]; rfl

/- The number of letters is subadditive. -/
private theorem distance_mul (x y : Extension A I) :
    distBase (x * y) ≤ distBase x + distBase y := by
  rw [distBase, mul_left]
  exact (FreeGroup.norm_mul_le ..).trans_eq (by rw [shift_length]; rfl)

-- A right factor from `A` does not change the number of letters.
public theorem distance_base_right (x : Extension A I) (a : A) :
    distBase (x * base I a) = distBase x := by simp [distBase, base]

-- A left factor from `A` does not change the number of letters.
public theorem distance_base_left (x : Extension A I) (a : A) :
    distBase (base I a * x) = distBase x := by simp [distBase, base, shift_length]

private theorem distance_four (x y z : Extension A I) :
    distBase (x⁻¹ * z) + distBase y ≤ max (distBase (x⁻¹ * y) + distBase z)
      (distBase (y⁻¹ * z) + distBase x) := by
  rw [distance_formula, distance_formula, distance_formula]
  have h := FreeGroup.doubledGromov_ultra x.left y.left z.left
  unfold FreeGroup.doubledGromov at h
  unfold distBase
  omega

-- An element of the factor followed by one letter.
@[expose, nolint docBlame] public def step (a : A) (s : I × Bool) := base I a * letter A s

-- A step has one letter.
public theorem step_one (a : A) (s : I × Bool) : distBase (step a s) = 1 := by
  rw [step, distance_base_left, letter_one]

private theorem step_word (a : A) (s : I × Bool) :
    (step a s).left.toWord = [((a, s.1), s.2)] := by
  rw [step, move_letter]
  simp only [base, mul_left, left_inl, left_inr, map_one, mul_one, FreeGroup.toWord_mk]
  rfl

private theorem step_of_one (x : Extension A I) (hx : distBase x = 1) :
    ∃ (a : A) (s : I × Bool) (b : A), x = step a s * base I b := by
  obtain ⟨⟨⟨a, i⟩, e⟩, h⟩ := List.length_eq_one_iff.mp hx
  refine ⟨a, (i, e), a⁻¹ * x.right, SemidirectProduct.ext ?_ ?_⟩
  · apply FreeGroup.toWord_injective
    rw [h, mul_left, base, left_inr, map_one, mul_one, step_word]
  · simp [step, base, letter]

private theorem along_exists (x : Extension A I) (k : ℕ) (hk : k ≤ distBase x) :
    ∃ p : Extension A I, distBase p = k ∧ distBase (p⁻¹ * x) = distBase x - k := by
  obtain ⟨a, ha, he⟩ := FreeGroup.exists_prefix x.left (t := k) (by omega) (by exact_mod_cast hk)
  unfold FreeGroup.doubledGromov at he
  refine ⟨inl a, ?_, ?_⟩
  · change FreeGroup.norm a = k
    exact_mod_cast ha
  · rw [distance_formula, left_inl, distBase]
    omega

-- Two prefixes with the same number of letters differ by an element of the factor.
public theorem along_unique (x p q : Extension A I)
    (hp : distBase p + distBase (p⁻¹ * x) = distBase x)
    (hq : distBase q + distBase (q⁻¹ * x) = distBase x)
    (he : distBase p = distBase q) : ∃ b : A, q = p * base I b := by
  have h := distance_four p x q
  rw [← distance_inv (x⁻¹ * q), mul_inv_rev, inv_inv] at h
  have hz : distBase (p⁻¹ * q) = 0 := by omega
  exact ⟨_, inv_mul_eq_iff_eq_mul.mp (zero_base hz)⟩

end

section

variable {A B I : Type} [Group A] [Group B] [DecidableEq A] [DecidableEq B] [DecidableEq I]

private theorem substitution_nonexpansive (p : A →* B) (L : I × Bool → B) (x : Extension A I) :
    distBase (substitution p L x) ≤ distBase x := by
  let f := substitution p L
  change distBase (f x) ≤ _
  generalize hN : distBase x = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    subst n
    by_cases hx : distBase x = 0
    · rw [hx, zero_base hx]
      exact le_of_eq (by rw [show f = substitution p L from rfl, subst_base, base_zero])
    obtain ⟨q, hq, h⟩ := along_exists x 1 (by omega)
    have hq' : distBase (f q) = 1 := by
      obtain ⟨a, s, b, rfl⟩ := step_of_one q hq
      simp only [f, step, map_mul, subst_base, subst_letter, distance_base_right,
        distance_base_left, ← map_inv, letter_one]
    have hi := ih _ (show distBase (q⁻¹ * x) < distBase x by omega) _ rfl
    have he := distance_mul (f q) (f (q⁻¹ * x))
    rw [← map_mul, mul_inv_cancel_left] at he
    omega

-- A signed automorphism preserves the number of letters.
public theorem signed_isometry {ψ : MulAut A} {L : I × Bool → A} {α : MulAut (Extension A I)}
    (hs : Signed ψ L α) : ∀ x, distBase (α x) = distBase x := by
  have he : α.toMonoidHom = (signedAut ψ L).toMonoidHom := by
    have h := signedAut_spec ψ L
    exact hom_ext (fun a => (hs.1 a).trans (h.1 a).symm)
      (fun i => (hs.2 _).trans (h.2 _).symm)
  have he' := MulEquiv.toMonoidHom_injective he
  subst α
  intro x
  refine (substitution_nonexpansive ψ.toMonoidHom L x).antisymm ?_
  have hi : distBase ((signedAut ψ L).symm (signedAut ψ L x)) ≤ distBase (signedAut ψ L x) :=
    substitution_nonexpansive ψ.symm.toMonoidHom (fun s => ψ.symm (L s)⁻¹) _
  rw [MulEquiv.symm_apply_apply] at hi
  exact hi

private theorem length_parity (x y : Extension A I) :
    ∃ k : ℕ, distBase x + distBase y = distBase (x * y) + 2 * k := by
  rw [distBase, distBase, distBase, mul_left, ← shift_length x.right y.left]
  simpa only [FreeGroup.norm, FreeGroup.toWord_mul, List.length_append] using
    (FreeGroup.reduce.red («L» := x.left.toWord ++ (shifts A I x.right y.left).toWord)).length

omit [DecidableEq A] [DecidableEq I] in
private theorem step_unique {a b : A} {s t : I × Bool} (c : A)
    (h : step a s = step b t * base I c) : a = b ∧ s = t := by
  classical
  have he := congrArg (fun w : Extension A I => w.left.toWord) h
  change (step a s).left.toWord = (step b t * base I c).left.toWord at he
  rw [mul_left, show (base I c).left = 1 from rfl, map_one, mul_one, step_word, step_word] at he
  simpa [Prod.ext_iff, and_assoc] using he

omit [DecidableEq A] [DecidableEq I] in
private theorem flip_letter (s : I × Bool) : (letter A s)⁻¹ = letter A (s.1, !s.2) := by
  rcases s with ⟨i, _ | _⟩ <;> simp [letter_inv]

private theorem no_inversion {ψ : MulAut A} {L : I × Bool → A} {α : MulAut (Extension A I)}
    (hs : Signed ψ L α) {x : Extension A I} (hx : distBase x = 1) :
    distBase (x * α x) ≠ 0 := by
  intro he
  obtain ⟨a, s, b, h⟩ := step_of_one x hx
  let q := (x * α x).right
  have he' : α x = x⁻¹ * base I q := by rw [show base I q = x * α x from (zero_base he).symm,
    inv_mul_cancel_left]
  have ht : step (ψ a * L s) s = step b⁻¹ (s.1, !s.2) *
      base I (a⁻¹ * q * ((L (s.1, !s.2))⁻¹ * ψ b)⁻¹) := by
    rw [h, step, map_mul, map_mul, hs.1, hs.1, hs.2, mul_inv_rev, mul_inv_rev, flip_letter] at he'
    simp only [step, map_inv, map_mul]
    rw [mul_inv_rev, inv_inv]
    apply mul_right_cancel (b := (base I (L (s.1, !s.2)))⁻¹ * base I (ψ b))
    convert he' using 1 <;> group
  have heq := (step_unique _ ht).2
  have := congrArg Prod.snd heq
  simp at this

-- If `x` has the fewest letters in its twisted class, no letters cancel in `x * α x`.
public theorem cyclic_minimal {ψ : MulAut A} {L : I × Bool → A} {α : MulAut (Extension A I)}
    (hs : Signed ψ L α) {x : Extension A I} (hmin : ∀ w, distBase x ≤ distBase (twist α w x)) :
    distBase (x * α x) = 2 * distBase x := by
  have hd := signed_isometry hs
  obtain ⟨k, hk⟩ := length_parity x (α x)
  rw [hd] at hk
  by_contra hn
  have ht : distBase x ≠ 1 := fun h => no_inversion hs h (by omega)
  obtain ⟨p, hp, hp'⟩ := along_exists x 1 (by omega)
  have h1 := distance_four (x⁻¹) (α x) (α p)
  rw [inv_inv, ← map_inv, ← map_mul, hd, hd, hd, distance_inv x,
    ← distance_inv (x⁻¹ * p), mul_inv_rev, inv_inv] at h1
  have h2 := distance_four p x (x * α p)
  rw [inv_mul_cancel_left, hd, ← mul_assoc, ← twist_apply] at h2
  have := hmin p
  omega

end

section Marker

variable {A I : Type} [Group A]

-- The extension of a free group of finite rank by finitely many letters is free of finite rank.
public theorem extension_free [IsFreeGroup A] [Group.FG A] [Finite I] :
    IsFreeGroup (Extension A I) ∧ Group.FG (Extension A I) := by
  obtain ⟨n, ⟨f⟩⟩ := exists_basis A
  let e := f.symm
  let b : FreeGroupBasis (Fin n) A := FreeGroupBasis.ofRepr e
  let r : Fin n ⊕ I → Extension A I := Sum.elim (fun i => base I (b i))
    (fun i => letter A (i, true))
  have hr : ∀ {G : Type} [Group G] (f : Fin n ⊕ I → G),
      ∃! F : Extension A I →* G, ∀ a, F (r a) = f a := by
    intro G _ f
    let j := b.lift (fun i => f (.inl i))
    let t := fun i : I => f (.inr i)
    refine ⟨lift j t, ?_, ?_⟩
    · rintro (i | i)
      · change lift j t (base I (b i)) = _
        simp [lift_base, j]
      · exact lift_letter j t i
    · intro F hF
      apply hom_ext
      · have he : F.comp (base I) = j := by
          apply b.ext_hom
          intro i
          simpa [j, r] using hF (.inl i)
        intro a
        rw [lift_base]
        exact DFunLike.congr_fun he a
      · intro i
        rw [lift_letter]
        exact hF (.inr i)
  let B := FreeGroupBasis.ofUniqueLift _ r hr
  exact ⟨B.isFreeGroup, Group.fg_of_surjective (f := B.repr.symm.toMonoidHom)
    B.repr.symm.surjective⟩

variable {F : Type} [Group F]

/- In every finite quotient of `F`, some `(φ ^ j) u` becomes conjugate to `v`. -/
private def CloseOrbit (φ : MulAut F) (u v : F) : Prop :=
  ∀ N : Subgroup F, ∀ [N.Normal] [N.FiniteIndex], ∃ j : ℤ,
    IsConj (QuotientGroup.mk' N ((φ ^ j) u)) (QuotientGroup.mk' N v)

/- Conjugacy in a quotient, written in the group. -/
private theorem conj_lift_quot {N : Subgroup F} [N.Normal] {x y : F}
    (h : IsConj (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) :
    ∃ a, a * x * a⁻¹ * y⁻¹ ∈ N := by
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N a
  refine ⟨b, ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
  simpa using ha

private theorem closeOrbit_transfer [IsFreeGroup A] [Group.FG A] (ψ : MulAut A)
    {u v : A} (h : CloseOrbit ψ u v) : ∃ j : ℤ, IsConj ((ψ ^ j) u) v := by
  obtain ⟨n, ⟨f⟩⟩ := exists_basis A
  let e := f.symm
  let φ := MulAut.congr e ψ
  have he : ∀ i : ℤ, (φ ^ i) (e u) = e ((ψ ^ i) u) := fun i => by
    dsimp only [φ]
    rw [← map_zpow, MulAut.congr_apply]
    simp
  obtain ⟨j, hj⟩ := FreeGroup.exists_isConj_zpow_apply φ (u := e u) (v := e v) (by
    intro N hn hf
    obtain ⟨i, hi⟩ := h (N.comap e.toMonoidHom)
    obtain ⟨g, hg⟩ := conj_lift_quot hi
    refine ⟨i, e g, ?_⟩
    rw [he]
    simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_mul, map_inv] using hg)
  rw [he] at hj
  exact ⟨j, by simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    e.symm.toMonoidHom.map_isConj hj⟩

private def mark (a : A) : Extension A Unit := letter A ((), true) * base Unit a

/- Count letters indexed by the orbit of `1` under the shift by `v`. The count is invariant
under that shift and forces the conjugator's projection to lie in the cyclic subgroup of `v`. -/
private theorem eq_of_isConj_mark (u v : A) (h : IsConj (mark u) (mark v)) : u = v := by
  classical
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have e := mul_inv_eq_iff_eq_mul.mp hg
  have hr : g.right * u = v * g.right := by simpa [mark, letter, base] using congrArg right e
  let H := Subgroup.zpowers v
  let p : FreeGroup (A × Unit) →* Multiplicative ℤ :=
    FreeGroup.lift fun a => if a.1 ∈ H then ofAdd 1 else 1
  have hp : p.comp (shifts A Unit v).toMonoidHom = p := by
    apply FreeGroup.ext_hom
    rintro ⟨a, i⟩
    change p (shift Unit v (FreeGroup.of (a, i))) = _
    rw [shift_gen]
    simp [p, H.mul_mem_cancel_left (show v ∈ H from Subgroup.mem_zpowers v)]
  have hl := congrArg left e
  simp only [mark, letter, base, mul_left, mul_right, left_inl, left_inr, right_inl,
    right_inr, map_one, mul_one, one_mul] at hl
  change g.left * shift Unit g.right (FreeGroup.of (1, ())) =
    FreeGroup.of (1, ()) * shifts A Unit v g.left at hl
  rw [shift_gen, mul_one] at hl
  have he := congrArg p hl
  rw [map_mul, map_mul, show p (shifts A Unit v g.left) = p g.left from
    DFunLike.congr_fun hp g.left, mul_comm (p g.left), mul_left_inj] at he
  have hm : g.right ∈ H := by
    by_contra hn
    simp [p, hn, H.one_mem] at he
    simpa using congrArg toAdd he
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hm
  rw [← hj, (Commute.self_zpow v j).eq] at hr
  exact mul_left_cancel hr

-- The permutation `x ↦ a * ψ x * b`.
@[expose, nolint docBlame] public def affine (ψ : MulAut A) (a b : A) : Equiv.Perm A :=
  ψ.toEquiv.trans ((Equiv.mulLeft a).trans (Equiv.mulRight b))

-- The affine permutation in coordinates.
public theorem affine_apply (ψ : MulAut A) (a b x : A) : affine ψ a b x = a * ψ x * b := rfl

-- Integral affine orbits in a free group of finite rank are closed in the profinite topology.
public theorem affine_closed [IsFreeGroup A] [Group.FG A] (ψ : MulAut A) (a b u v : A)
    (h : ∀ N : Subgroup A, ∀ [N.Normal] [N.FiniteIndex], ∃ j : ℤ,
      QuotientGroup.mk' N ((affine ψ a b ^ j) u) = QuotientGroup.mk' N v) :
    ∃ j : ℤ, (affine ψ a b ^ j) u = v := by
  let L : Unit × Bool → A := fun s => if s.2 then b else a⁻¹
  let α := signedAut ψ L
  let σ := affine ψ a b
  have hs := signedAut_spec ψ L
  have hr : ∀ x : A, α (mark x) = base Unit b * mark (σ x) * (base Unit b)⁻¹ := by
    intro x
    simp [α, σ, mark, hs.1, hs.2, L, affine_apply, mul_assoc]
  have hi : ∀ j : ℤ, IsConj ((α ^ j) (mark u)) (mark ((σ ^ j) u)) := by
    intro j
    induction j using Int.induction_on with
    | zero => rw [zpow_zero, zpow_zero]; exact IsConj.refl _
    | succ i ih =>
      rw [zpow_add, zpow_add, zpow_one, zpow_one, (Commute.self_zpow α _).symm.eq,
        (Commute.self_zpow σ _).symm.eq, MulAut.mul_apply, Equiv.Perm.mul_apply]
      exact (α.toMonoidHom.map_isConj ih).trans (isConj_iff.mpr ⟨_, hr _ |>.symm⟩).symm
    | pred i ih =>
      have he : IsConj (α ((α ^ (-(i : ℤ) - 1)) (mark u)))
          (α (mark ((σ ^ (-(i : ℤ) - 1)) u))) := by
        rw [← MulAut.mul_apply, (Commute.self_zpow α _).eq, ← zpow_add_one,
          sub_add_cancel, hr, ← Equiv.Perm.mul_apply, (Commute.self_zpow σ _).eq,
          ← zpow_add_one, sub_add_cancel]
        exact ih.trans (isConj_iff.mpr ⟨_, rfl⟩)
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
        α.symm.toMonoidHom.map_isConj he
  obtain ⟨_, _⟩ := extension_free (A := A) (I := Unit)
  have ho : CloseOrbit α (mark u) (mark v) := by
    intro N hn hf
    obtain ⟨j, hj⟩ := h (N.comap (base Unit))
    have he : QuotientGroup.mk' N (base Unit ((σ ^ j) u)) = QuotientGroup.mk' N (base Unit v) := by
      exact QuotientGroup.eq.mpr (by simpa [Subgroup.mem_comap, σ] using QuotientGroup.eq.mp hj)
    refine ⟨j, ((QuotientGroup.mk' N).map_isConj (hi j)).trans ?_⟩
    rw [mark, mark, map_mul, map_mul, he]
  obtain ⟨j, hj⟩ := closeOrbit_transfer _ ho
  exact ⟨j, eq_of_isConj_mark _ _ ((hi j).symm.trans hj)⟩

end Marker

section

variable {A B I : Type} [Group A] [Group B] [DecidableEq A] [DecidableEq I]
    {ψ : MulAut A} {α : MulAut (Extension A I)} {L : I × Bool → A}

-- The normal form of `x` starts with the step `a * s`.
@[expose, nolint docBlame] public def Heading (a : A) (s : I × Bool) (x : Extension A I) : Prop :=
  1 + distBase ((step a s)⁻¹ * x) = distBase x

-- The first step of a normal form is unique.
public theorem heading_unique {x : Extension A I} {a b : A} {s t : I × Bool}
    (hs : Heading a s x) (ht : Heading b t x) : a = b ∧ s = t := by
  obtain ⟨c, hc⟩ := along_unique x (step b t) (step a s) (by rw [step_one]; exact ht)
    (by rw [step_one]; exact hs) (by rw [step_one, step_one])
  exact step_unique c hc

-- An element that has letters has a first step.
public theorem exists_heading (x : Extension A I) (hx : 0 < distBase x) :
    ∃ a s, Heading a s x := by
  obtain ⟨p, hp, hp'⟩ := along_exists x 1 hx
  obtain ⟨a, s, b, rfl⟩ := step_of_one p hp
  rw [mul_inv_rev, mul_assoc, ← map_inv, distance_base_left] at hp'
  exact ⟨a, s, by unfold Heading; omega⟩

-- Twisting by an element of the factor does not change the number of letters.
public theorem base_twist_length (hs : Signed ψ L α) (a : A) (x : Extension A I) :
    distBase (twist α (base I a) x) = distBase x := by
  rw [twist_apply, hs.1, ← map_inv, distance_base_right, distance_base_left]

-- The first step after twisting by an element of the factor.
public theorem heading_twist (hs : Signed ψ L α) {a : A} {s : I × Bool} {x : Extension A I}
    (hx : Heading a s x) (b : A) : Heading (b⁻¹ * a) s (twist α (base I b) x) := by
  have he : step (b⁻¹ * a) s = (base I b)⁻¹ * step a s := by rw [step, step, map_mul, map_inv,
    mul_assoc]
  rw [Heading, base_twist_length hs, he, twist_apply, hs.1, ← mul_assoc, distance_base_right,
    mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  exact hx

-- The first step of the image under a signed automorphism.
public theorem heading_act (hs : Signed ψ L α) {a : A} {s : I × Bool} {x : Extension A I}
    (hx : Heading a s x) : Heading (ψ a * L s) s (α x) := by
  have he : α (step a s) = step (ψ a * L s) s * base I (L (s.1, !s.2))⁻¹ := by
    rw [step, map_mul, hs.1, hs.2, step, map_mul, map_inv]
    group
  have hd := signed_isometry hs
  unfold Heading at hx ⊢
  rw [← hd, ← hd x, map_mul, map_inv, he, mul_inv_rev, mul_assoc, ← map_inv,
    distance_base_left] at hx
  exact hx

-- Projecting the factor cannot increase the number of letters.
public theorem project_le [DecidableEq B] (p : A →* B) (x : Extension A I) :
    distBase (project I p x) ≤ distBase x := by
  have he : project I p = substitution p (fun _ => 1) := by
    apply hom_ext
    · intro a; rw [project_base, subst_base]
    · intro i; simp [project_letter, subst_letter]
  rw [he]
  exact substitution_nonexpansive _ _ _

-- The first step after a projection that keeps the number of letters.
public theorem heading_project [DecidableEq B] (p : A →* B) {a : A} {s : I × Bool}
    {x : Extension A I} (hx : Heading a s x) (hp : distBase (project I p x) = distBase x) :
    Heading (p a) s (project I p x) := by
  have h1 := project_le p ((step a s)⁻¹ * x)
  rw [map_mul, map_inv, step, map_mul, project_base, project_letter, ← step, ← step] at h1
  have h2 := distance_mul (step (p a) s) ((step (p a) s)⁻¹ * project I p x)
  rw [mul_inv_cancel_left, step_one] at h2
  unfold Heading at hx ⊢
  omega

-- Some twist by an element of the factor starts with a letter if `x` has positive length.
public theorem normalize_heading (hs : Signed ψ L α) (x : Extension A I) (hx : 0 < distBase x) :
    ∃ (a : A) (s : I × Bool), Heading 1 s (twist α (base I a) x) := by
  obtain ⟨a, s, h⟩ := exists_heading x hx
  exact ⟨a, s, by simpa using heading_twist hs h a⟩

-- The permutation that applies `α` and then twists by `c`.
@[expose, nolint docBlame]
public def turnStep (ψ : MulAut A) (α : MulAut (Extension A I)) (c : A) :=
  affine α (base I c)⁻¹ (base I (ψ c))

omit [DecidableEq A] [DecidableEq I] in
-- The permutation `turnStep` in terms of `twist`.
public theorem turnStep_apply (hs : Signed ψ L α) (c : A) (x : Extension A I) :
    turnStep ψ α c x = twist α (base I c) (α x) := by rw [turnStep, affine_apply, twist_apply, hs.1]

end

section

variable {A B I : Type} [Group A] [Group B]

private theorem project_left (p : A →* B) (x : Extension A I) :
    (project I p x).left = FreeGroup.map (fun z : A × I => (p z.1, z.2)) x.left := by
  have he : (project I p).comp inl = (inl : FreeGroup (B × I) →* Extension B I).comp
      (FreeGroup.map (fun z : A × I => (p z.1, z.2))) := by
    apply FreeGroup.ext_hom
    rintro ⟨a, i⟩
    have hs (a : A) : (inl (FreeGroup.of (a, i)) : Extension A I) =
        base I a * letter A (i, true) * (base I a)⁻¹ := by
      rw [move_letter, mul_inv_cancel_right]; rfl
    rw [MonoidHom.comp_apply, hs, map_mul, map_mul, map_inv, project_base,
      project_letter, MonoidHom.comp_apply, FreeGroup.map.of, move_letter, mul_inv_cancel_right]
    rfl
  have hh := DFunLike.congr_fun he x.left
  change project I p (inl x.left) = inl _ at hh
  have h : x = inl x.left * base I x.right := (inl_left_mul_inr_right x).symm
  conv_lhs =>
    rw [h, map_mul, hh, project_base, mul_left, left_inl, base, left_inr, map_one, mul_one]

private theorem projected_reduced (p : A →* B) (l : List ((A × I) × Bool))
    (hl : FreeGroup.IsReduced l) (h : Set.InjOn p {a | ∃ i b, ((a, i), b) ∈ l}) :
    FreeGroup.IsReduced (l.map (fun z => ((p z.1.1, z.1.2), z.2))) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hi := ih (List.IsChain.tail hl) (h.mono (by
      rintro a ⟨i, b, hb⟩
      exact ⟨i, b, List.mem_cons_of_mem _ hb⟩))
    cases l with
    | nil => simp
    | cons y l =>
      rw [List.map_cons, List.map_cons, FreeGroup.isReduced_cons_cons]
      refine ⟨fun he => (FreeGroup.isReduced_cons_cons.mp hl).1 ?_, hi⟩
      exact Prod.ext (h ⟨x.1.2, x.2, by simp⟩ ⟨y.1.2, y.2, by simp⟩ (congrArg Prod.fst he))
        (congrArg (@Prod.snd B I) he)

-- Some finite quotient of the factor and every refinement preserve the length of `x`.
public theorem detect_length [Group.ResiduallyFinite A] [DecidableEq A] [DecidableEq I]
    (x : Extension A I) : ∃ N : Subgroup A, N.Normal ∧ N.FiniteIndex ∧
      ∀ K : Subgroup A, ∀ [K.Normal] [DecidableEq (A ⧸ K)], K ≤ N →
        distBase (project I (QuotientGroup.mk' K) x) = distBase x := by
  classical
  let S := x.left.toWord.toFinset.image (fun z => z.1.1)
  let T := {p : S × S // p.1.val ≠ p.2.val}
  have h : ∀ t : T, ∃ H : FiniteIndexNormalSubgroup A,
      (t.1.1.val : A ⧸ H.toSubgroup) ≠ t.1.2.val :=
    fun t => Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite _ _ t.2
  choose H hH using h
  let N := ⨅ t : T, (H t).toSubgroup
  refine ⟨N, Subgroup.normal_iInf_normal fun _ => inferInstance,
    Subgroup.finiteIndex_iInf fun _ => inferInstance, fun K hn hde hKN => ?_⟩
  let p := QuotientGroup.mk' K
  have hi : Set.InjOn p {a | ∃ i b, ((a, i), b) ∈ x.left.toWord} := by
    rintro a ⟨i, c, ha⟩ b ⟨j, e, hb⟩ he
    by_contra hne
    have ha' : a ∈ S := Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr ha, rfl⟩
    have hb' : b ∈ S := Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr hb, rfl⟩
    let t : T := ⟨(⟨a, ha'⟩, ⟨b, hb'⟩), hne⟩
    exact hH t (QuotientGroup.eq.mpr (Subgroup.mem_iInf.mp (hKN (QuotientGroup.eq.mp he)) t))
  have hr := projected_reduced p _ FreeGroup.isReduced_toWord hi
  rw [distBase, project_left]
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x.left), FreeGroup.map.mk, FreeGroup.norm,
    FreeGroup.toWord_mk, hr.reduce_eq, List.length_map]
  rfl

-- Equal projections imply equality modulo `N` if the quotient on the factor is fine enough.
public theorem project_finer {N : Subgroup (Extension A I)} [N.Normal]
    (K : Subgroup A) [K.Normal] (hle : K ≤ N.comap (base I)) {x y : Extension A I}
    (he : project I (QuotientGroup.mk' K) x = project I (QuotientGroup.mk' K) y) :
    QuotientGroup.mk' N x = QuotientGroup.mk' N y := by
  let π := QuotientGroup.mk' N
  let p := QuotientGroup.mk' K
  let q := QuotientGroup.lift K (π.comp (base I)) (by
    intro a ha
    exact (QuotientGroup.eq_one_iff _).mpr (hle ha))
  let f := lift q (fun i => π (letter A (i, true)))
  have hh : f.comp (project I p) = π := by
    apply hom_ext
    · intro a
      rw [MonoidHom.comp_apply, project_base, show f = lift _ _ from rfl, lift_base]
      rfl
    · intro i
      rw [MonoidHom.comp_apply, project_letter]
      exact lift_letter _ _ _
  exact (DFunLike.congr_fun hh x).symm.trans ((congrArg f he).trans (DFunLike.congr_fun hh y))

end

section Axis

variable {A I : Type} [Group A] {α : MulAut (Extension A I)}
    {ψ : MulAut A} {L : I × Bool → A}

-- Twisting `x` along an affine orbit gives an orbit of `turnStep`.
public theorem twist_affine_iter (hs : Signed ψ L α) (x w : Extension A I) (c : A) (j : ℤ) :
    twist α ((affine α x (base I c) ^ j) w) x =
      (turnStep ψ α c ^ j) (twist α w x) := by
  refine transport_iter _ _ (fun w => twist α w x) ?_ j w
  intro u
  simp only [affine_apply, twist_mul, turnStep_apply hs]
  simp [twist_apply, mul_assoc]

variable [DecidableEq A] [DecidableEq I]

/- Length estimates along the axis of an element `x` with `distBase (x * α x) = 2 * distBase x`. -/
private theorem axis_bounds (hs : Signed ψ L α) {x : Extension A I}
    (hx : distBase (x * α x) = 2 * distBase x) (v : Extension A I) :
    distBase x + distBase v ≤ max (distBase (x * α v)) (distBase (x⁻¹ * v)) ∧
      distBase (x * α v) + distBase (x⁻¹ * v) ≤
        max (distBase (twist α v x) + distBase x) (2 * distBase v) := by
  have hd := signed_isometry hs
  have hinv : ∀ a, distBase (α⁻¹ a) = distBase a := fun a => by
    rw [← hd (α⁻¹ a), MulAut.apply_inv_self]
  have h1 := distance_four (α⁻¹ x⁻¹) v x
  have e1 : distBase ((α⁻¹ x⁻¹)⁻¹ * x) = 2 * distBase x := by
    rw [← hd, map_mul, map_inv, MulAut.apply_inv_self, inv_inv, hx]
  have e2 : distBase ((α⁻¹ x⁻¹)⁻¹ * v) = distBase (x * α v) := by
    rw [← hd, map_mul, map_inv, MulAut.apply_inv_self, inv_inv]
  have e3 : distBase (v⁻¹ * x) = distBase (x⁻¹ * v) := by
    rw [← distance_inv (v⁻¹ * x), mul_inv_rev, inv_inv]
  rw [e1, e2, e3, hinv, distance_inv] at h1
  have h2 := distance_four x (x * α v) v
  rw [inv_mul_cancel_left, hd, ← distance_inv ((x * α v)⁻¹ * v), mul_inv_rev, inv_inv,
    ← mul_assoc] at h2
  rw [twist_apply]
  constructor <;> omega

-- For a signed `α`, suppose `x` has positive length and `x * α x` has twice that length.
-- Then `x` has minimal twisted length. A conjugator attaining this minimum is a prefix of `x`
-- up to an affine iterate.
public theorem axis_min_label (hs : Signed ψ L α) (x w : Extension A I) (c : A)
    (hx : distBase (x * α x) = 2 * distBase x) (hx0 : 0 < distBase x) :
    distBase x ≤ distBase (twist α w x) ∧
      (distBase (twist α w x) ≤ distBase x → ∃ j : ℤ,
        let v := (affine α x (base I c) ^ j) w
        distBase v + distBase (v⁻¹ * x) = distBase x) := by
  classical
  let T := affine α x (base I c)
  have he : ∃ n, ∃ i : ℤ, distBase ((T ^ i) w) = n := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec he
  let v := (T ^ i) w
  have hlow : ∀ j : ℤ, distBase v ≤ distBase ((T ^ j) v) := by
    intro j
    change distBase v ≤ distBase ((T ^ j) ((T ^ i) w))
    rw [← Equiv.Perm.mul_apply, ← zpow_add]
    exact hi.trans_le (Nat.find_min' he ⟨_, rfl⟩)
  have h1 : distBase v ≤ distBase (x * α v) := by
    have := hlow 1
    rw [zpow_one, show T = affine α x (base I c) from rfl, affine_apply,
      distance_base_right] at this
    exact this
  have h2 : distBase v ≤ distBase (x⁻¹ * v) := by
    have := hlow (-1)
    rw [zpow_neg_one] at this
    have he' : T⁻¹ v = α⁻¹ (x⁻¹ * v * (base I c)⁻¹) := by
      apply T.injective
      simp [T, affine_apply, mul_assoc]
    rw [he', ← signed_isometry hs (α⁻¹ _), MulAut.apply_inv_self, ← map_inv,
      distance_base_right] at this
    exact this
  have hl : distBase (twist α v x) = distBase (twist α w x) := by
    have hu : ∀ y, distBase (turnStep ψ α c y) = distBase y := fun y => by
      rw [turnStep_apply hs, base_twist_length hs, signed_isometry hs]
    have hv : distBase ((turnStep ψ α c ^ i) (twist α w x)) = distBase (twist α w x) := by
      simpa using transport_iter (turnStep ψ α c) (1 : Equiv.Perm ℕ) distBase hu i (twist α w x)
    dsimp only [v, T]
    rw [twist_affine_iter hs, hv]
  obtain ⟨h3, h4⟩ := axis_bounds hs hx v
  have h5 : distBase x ≤ distBase v + distBase (x⁻¹ * v) := by
    simpa [distance_inv, add_comm] using distance_mul (x⁻¹ * v) v⁻¹
  have h6 : distBase x ≤ distBase v + distBase (x * α v) := by
    simpa [distance_inv, signed_isometry hs, add_comm] using distance_mul (x * α v) (α v)⁻¹
  refine ⟨by omega, fun h => ?_⟩
  by_cases hle : distBase (x * α v) ≤ distBase (x⁻¹ * v)
  · refine ⟨i + 1, ?_⟩
    change distBase ((T ^ (i + 1)) w) + distBase (((T ^ (i + 1)) w)⁻¹ * x) = _
    have ht : (T ^ (i + 1)) w = x * α v * base I c := by
      rw [zpow_add, zpow_one, (Commute.self_zpow _ _).symm.eq, Equiv.Perm.mul_apply]; rfl
    rw [ht, distance_base_right, mul_inv_rev, mul_assoc, ← map_inv, distance_base_left,
      mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, distance_inv, signed_isometry hs]
    omega
  · refine ⟨i, ?_⟩
    change distBase v + distBase (v⁻¹ * x) = _
    rw [← distance_inv (v⁻¹ * x), mul_inv_rev, inv_inv]
    omega

end Axis

section

variable {A B I : Type} [Group A] [Group B] [DecidableEq A] [DecidableEq I]
    {ψ : MulAut A} {α : MulAut (Extension A I)} {L : I × Bool → A}

-- For a signed `α`, suppose `x` has positive length and `x * α x` has twice that length.
-- At each length from zero to the length of `x`, some prefix twists `x` to a word starting
-- with a letter.
public theorem choose_prefix (hs : Signed ψ L α) (x : Extension A I)
    (hx : distBase (x * α x) = 2 * distBase x) (hx0 : 0 < distBase x)
    (k : Fin (distBase x + 1)) :
    ∃ p, distBase p = k.val ∧ distBase p + distBase (p⁻¹ * x) = distBase x ∧
      ∃ s, Heading 1 s (twist α p x) := by
  obtain ⟨v, hv, h⟩ := along_exists x k.val (by omega)
  have ht : 0 < distBase (twist α v x) :=
    hx0.trans_le (axis_min_label hs x v 1 hx hx0).1
  obtain ⟨a, s, he⟩ := normalize_heading hs _ ht
  refine ⟨v * base I a, by rw [distance_base_right, hv], ?_, s, by rwa [twist_mul]⟩
  rw [distance_base_right, mul_inv_rev, mul_assoc, ← map_inv, distance_base_left]
  omega

-- A projection that keeps the number of letters of `x` keeps that of its prefixes.
public theorem segment_project [DecidableEq B] (p : A →* B) {x v : Extension A I}
    (hx : distBase (project I p x) = distBase x)
    (hv : distBase v + distBase (v⁻¹ * x) = distBase x) :
    distBase (project I p v) = distBase v ∧ distBase (project I p v) +
      distBase ((project I p v)⁻¹ * project I p x) = distBase (project I p x) := by
  have h1 := project_le p v
  have h2 := project_le p (v⁻¹ * x)
  rw [map_mul, map_inv] at h2
  have h3 := distance_mul (project I p v) ((project I p v)⁻¹ * project I p x)
  rw [mul_inv_cancel_left] at h3
  omega

-- For a signed `α`, if `x` has positive length and `x * α x` has twice that length, twisting
-- `x` by any of its prefixes preserves its length.
public theorem segment_value (hs : Signed ψ L α) {x v : Extension A I}
    (hx : distBase (x * α x) = 2 * distBase x) (hx0 : 0 < distBase x)
    (hv : distBase v + distBase (v⁻¹ * x) = distBase x) :
    distBase (twist α v x) = distBase x := by
  have hd := signed_isometry hs
  have h1 := (axis_min_label hs x v 1 hx hx0).1
  have h2 := distance_mul (v⁻¹ * x) (α v)
  rw [hd, ← twist_apply] at h2
  omega

end

end Extension

section Refinement

variable {A : Type} [Group A]

-- In a finitely generated group every finite-index subgroup contains a normal subgroup of
-- finite index on whose quotient `ψ` induces an automorphism.
public theorem refine_quotient [Group.FG A] (ψ : MulAut A) (M : Subgroup A)
    [M.FiniteIndex] :
    ∃ K : Subgroup A, ∃ (_ : K.Normal) (_ : K.FiniteIndex), K ≤ M ∧
    ∃ φ : MulAut (A ⧸ K), ∀ a, QuotientGroup.mk' K (ψ a) = φ (QuotientGroup.mk' K a) := by
  obtain ⟨K, hn, hi, hle, h⟩ := stable_refinement M
  have hK : K.Characteristic := Subgroup.characteristic_iff_le_comap.mpr
    (fun α w hw => (h α w).mp hw)
  exact ⟨K, hn, hi, hle, QuotientGroup.congr K K ψ
    (Subgroup.characteristic_iff_map_eq.mp hK ψ), fun _ => rfl⟩

-- Free groups are residually finite.
public theorem free_residual (A : Type) [Group A] [IsFreeGroup A] : Group.ResiduallyFinite A := by
  let e := IsFreeGroup.toFreeGroup A
  apply Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mpr
  intro g hg
  obtain ⟨N, hn⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (e g) (by simpa using hg)
  exact ⟨N.comap e.toMonoidHom, hn⟩

end Refinement

namespace Extension

section

variable {A I : Type} [Group A] {ψ : MulAut A} {α : MulAut (Extension A I)}
    {L : I × Bool → A}

-- Twisting within the factor agrees with twisting in the whole extension.
public theorem lower_twist (hs : Signed ψ L α) (x a : A) :
    twist α (base I a) (base I x) = base I (twist ψ a x) := by
  simp only [twist_apply, hs.1, map_mul, map_inv]

-- Twisting by a letter exchanges the inverses of its two labels.
public theorem bridge (hs : Signed ψ L α) (s : I × Bool) :
    twist α (letter A s) (base I (L s)⁻¹) = base I (L (s.1, !s.2))⁻¹ := by
  rw [twist_apply, hs.2, map_inv, map_inv]
  group

-- A step joining two factor elements in a twisted class pairs the two inverse labels.
public theorem lower_step (hs : Signed ψ L α) (a x : A) (s : I × Bool)
    (b : A) (he : base I x * α (step a s) = step a s * base I b) :
    twist ψ a x = (L s)⁻¹ ∧ twist α (step a s) (base I x) = base I (L (s.1, !s.2))⁻¹ := by
  classical
  have he' : step (x * ψ a * L s) s = step a s * base I (b * L (s.1, !s.2)) := by
    rw [step, map_mul, hs.1, hs.2] at he
    simp only [step, map_mul]
    rw [← mul_assoc (base I a * _), ← he]
    group
  have h1 := (step_unique _ he').1
  have h2 : twist ψ a x = (L s)⁻¹ := by
    rw [twist_apply, eq_inv_iff_mul_eq_one, mul_assoc, mul_assoc, ← mul_assoc x,
      h1, inv_mul_cancel]
  exact ⟨h2, by rw [step, twist_mul, lower_twist hs, h2, bridge hs]⟩

end

section Powers

variable {G I : Type} [Group G]

-- The integral powers of a signed automorphism are signed.
public theorem signed_zpow (ψ : MulAut G) (L : I × Bool → G) (j : ℤ) :
    ∃ D : I × Bool → G, Signed (ψ ^ j) D ((signedAut ψ L) ^ j) := by
  cases j with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    exact signed_power ψ L n
  | negSucc n =>
    let R := fun s => ψ.symm (L s)⁻¹
    have he : (signedAut ψ L)⁻¹ = signedAut ψ⁻¹ R := by
      apply MulEquiv.ext
      intro x
      rfl
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, he]
    exact signed_power ψ⁻¹ R _

end Powers

end Extension

end MathlibExt.GroupTheory.FreeByCyclic.Internal
