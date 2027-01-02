/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.Automorphism.PolynomialDifferences
public import MathlibExt.GroupTheory.FreeGroup.Automorphism.RadialBasis
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination

/-!
# Orbits of affine permutations of the plane modulo integers

Let `τ` be an affine permutation of `ℤ²` whose linear part has determinant one and no nonzero
periodic vectors; in the application `τ` is the square of an affine permutation. For a prime `ℓ`
and finitely many points, a suitable modulus `m` separates the forward orbits of the points: orbits
that meet modulo `m` meet (`separated_cut`). The remainders modulo `m * ℓ ^ n`, for
all `n`, label the points of these orbits in a way that forms a grid (`Dynamics.Cut.grid`).
-/

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures

open Multiplicative

section Reduction

variable {m : ℕ}

-- The plane `(ℤ / n)²`, finite for `n ≠ 0`.
@[nolint docBlame]
public abbrev Cells (n : ℕ) := Multiplicative (ZMod n) × Multiplicative (ZMod n)

-- The reduction of `ℤ²` modulo `n`.
@[expose, nolint docBlame] public def reduceDeck (n : ℕ) : Deck →* Cells n :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).prodMap
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n)))

-- Two points are congruent modulo `n` exactly when they differ by a multiple of `n`.
public theorem reduce_eq (n : ℕ) (z w : Deck) :
    reduceDeck n z = reduceDeck n w ↔ ∃ r : Deck, z = w * r ^ n := by
  have cast (u v : ℤ) : (u : ZMod n) = (v : ZMod n) ↔ ∃ t : ℤ, u = v + n * t := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨-t, by linear_combination -ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨-t, by linear_combination -ht⟩
  rw [Prod.ext_iff, ← toAdd.injective.eq_iff, ← toAdd.injective.eq_iff]
  change ((z.1.toAdd : ZMod n) = w.1.toAdd ∧ (z.2.toAdd : ZMod n) = w.2.toAdd) ↔ _
  rw [cast, cast]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    refine ⟨point i j, ?_⟩
    rw [point_pow]
    exact Prod.ext (toAdd.injective hi) (toAdd.injective hj)
  · rintro ⟨r, rfl⟩
    exact ⟨⟨r.1.toAdd, by rw [Prod.fst_mul, toAdd_mul, Prod.pow_fst, toAdd_pow, nsmul_eq_mul]⟩,
      ⟨r.2.toAdd, by rw [Prod.snd_mul, toAdd_mul, Prod.pow_snd, toAdd_pow, nsmul_eq_mul]⟩⟩

-- A point is trivial modulo `n` exactly when it is a multiple of `n`.
public theorem reduce_one (n : ℕ) (z : Deck) :
    reduceDeck n z = 1 ↔ ∃ r : Deck, z = r ^ n := by
  simpa only [map_one, one_mul] using reduce_eq n z 1

-- The endomorphisms of `ℤ²` respect congruences.
public theorem reduce_natural {n : ℕ} (A : Deck →* Deck) (z w : Deck)
    (he : reduceDeck n z = reduceDeck n w) : reduceDeck n (A z) = reduceDeck n (A w) := by
  obtain ⟨r, rfl⟩ := (reduce_eq _ _ _).mp he
  exact (reduce_eq _ _ _).mpr ⟨A r, by rw [map_mul, map_pow]⟩

-- A congruence modulo a multiple of `n` implies the congruence modulo `n`.
public theorem reduce_refine {m n : ℕ} (hm : n ∣ m) {z w : Deck}
    (h : reduceDeck m z = reduceDeck m w) : reduceDeck n z = reduceDeck n w := by
  obtain ⟨r, rfl⟩ := (reduce_eq _ _ _).mp h
  obtain ⟨a, rfl⟩ := hm
  exact (reduce_eq _ _ _).mpr ⟨r ^ a, by rw [mul_comm n, pow_mul]⟩

-- Two points have the same remainders exactly when they are congruent.
public theorem corner_eq (hm : 0 < m) {i j : Deck} :
    corner m i = corner m j ↔ reduceDeck m i = reduceDeck m j := by
  constructor
  · intro h
    have e (x : Deck) : reduceDeck m x = reduceDeck m (corner m x) := by
      exact (reduce_eq _ _ _).mpr ⟨_, coord_split hm x⟩
    rw [e i, e j, h]
  · intro h
    obtain ⟨r, rfl⟩ := (reduce_eq _ _ _).mp h
    exact corner_mul ..

-- The remainders modulo `m * ℓ ^ n`.
@[expose, nolint docBlame]
public def primaryCell (ℓ m : ℕ) (U : Set Deck) (n : ℕ) (i : U) := corner (m * ℓ^n) i.val

-- The set `U` is a union of classes modulo `m`.
@[expose, nolint docBlame] public def Saturated (U : Set Deck) (m : ℕ) :=
  ∀ i j, reduceDeck m i = reduceDeck m j → (i ∈ U ↔ j ∈ U)

end Reduction

-- An affine permutation of `ℤ²` whose linear part has no nonzero periodic vectors.
@[nolint docBlame]
public structure Dynamics where
  /-- The affine permutation. -/
  τ : Equiv.Perm Deck
  /-- Its linear part. -/
  A : MulAut Deck
  linear : ∀ i j, τ i / τ j = A (i / j)
  free : ∀ k : ℕ, 0 < k → ∀ z, (A ^ k) z = z → z = 1

namespace Dynamics

variable (M : Dynamics)

/- The linear part of a power of the permutation is the power of its linear part. -/
private theorem lin (n : ℕ) (i j : Deck) :
    (M.τ ^ n) i / (M.τ ^ n) j = (M.A ^ n) (i / j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' M.A, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      M.linear, ih, MulAut.mul_apply]

private theorem translate (k : ℕ) (x y : Deck) :
    (M.τ ^ k) (x * y) = (M.τ ^ k) x * (M.A ^ k) y := by
  have h := M.lin k (x * y) x
  rwa [mul_div_cancel_left, div_eq_iff_eq_mul, mul_comm ((M.A ^ k) y)] at h

-- The displacement of a point.
@[nolint docBlame]
public def jump (M : Dynamics) (x : Deck) := M.τ x / x

/- A point has trivial displacement exactly when it is fixed. -/
private theorem jump_eq (x : Deck) : M.jump x = 1 ↔ M.τ x = x := div_eq_one

/- Different points have different displacements. -/
private theorem jump_inj : Function.Injective M.jump := by
  intro x y h
  have he : M.A (x / y) = x / y := by
    rw [← M.linear]
    exact (div_eq_div_iff_mul_eq_mul.mpr (by
      have h' := div_eq_div_iff_mul_eq_mul.mp h
      simpa [mul_comm] using h'))
  exact div_eq_one.mp (M.free 1 Nat.one_pos _ (by rwa [pow_one]))

/- The linear part moves the displacements along an orbit. -/
private theorem jump_pow (n : ℕ) (x : Deck) : M.jump ((M.τ ^ n) x) = (M.A ^ n) (M.jump x) := by
  rw [jump, jump, ← M.lin, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]

/- The powers of the permutation respect congruences. -/
private theorem stable {i j : Deck} {m : ℕ} (h : reduceDeck m i = reduceDeck m j) (n : ℕ) :
    reduceDeck m ((M.τ ^ n) i) = reduceDeck m ((M.τ ^ n) j) := by
  obtain ⟨r, rfl⟩ := (reduce_eq _ _ _).mp h
  exact (reduce_eq _ _ _).mpr ⟨(M.A ^ n) r, by rw [M.translate, map_pow]⟩

/- The displacement respects congruences. -/
private theorem jump_stable {i j : Deck} {m : ℕ} (h : reduceDeck m i = reduceDeck m j) :
    reduceDeck m (M.jump i) = reduceDeck m (M.jump j) := by
  have he := M.stable h 1
  rw [pow_one] at he
  rw [jump, jump, map_div, map_div, he, h]

/- Some positive power of the permutation is trivial modulo `m`. -/
private theorem period (m : ℕ) (hm : 0 < m) :
    ∃ P : ℕ, 0 < P ∧ ∀ x, reduceDeck m ((M.τ ^ P) x) = reduceDeck m x := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  choose f hf using fun n => descend_test (reduceDeck m)
    (fun z => reduceDeck m ((M.τ ^ n) z)) (fun _ _ he => M.stable he n)
  obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨i,j,hlt,h⟩ : ∃ i j : ℕ, j < i ∧ f i = f j := by
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact ⟨j,i,hlt,h.symm⟩
    · exact ⟨i,j,hlt,h⟩
  refine ⟨i - j, by omega, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (M.τ ^ j).surjective x
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le, ← hf, h, hf]

/- If a power of the permutation is trivial modulo `m`, so is this power of the linear part. -/
private theorem monodromy_period {P m : ℕ}
    (h : ∀ x, reduceDeck m ((M.τ ^ P) x) = reduceDeck m x) (x : Deck) :
    reduceDeck m ((M.A ^ P) x) = reduceDeck m x := by
  have e := M.lin P x 1
  rw [div_one] at e
  rw [← e, map_div, h, h, map_one, div_one]

/- The orbit of `x` returns to the class of `x` modulo `m` after `n` steps. -/
private def Return (M : Dynamics) (m : ℕ) (x : Deck) (n : ℕ) :=
  reduceDeck m ((M.τ ^ n) x) = reduceDeck m x

variable {M : Dynamics} {m : ℕ} {x : Deck} {a b : ℕ}

private theorem Return.add (ha : M.Return m x a) (hb : M.Return m x b) : M.Return m x (a + b) := by
  rw [Return, pow_add, Equiv.Perm.mul_apply, M.stable hb, ha]

private theorem Return.mul (ha : M.Return m x a) (c : ℕ) : M.Return m x (a * c) := by
  induction c with
  | zero => simp [Return]
  | succ c ih => rw [Nat.mul_succ]; exact ih.add ha

private theorem Return.dvd (ha : M.Return m x a) (h : a ∣ b) : M.Return m x b := by
  obtain ⟨c,rfl⟩ := h; exact ha.mul c

/- A return modulo `m` is a return modulo each divisor of `m`. -/
private theorem Return.finer (ha : M.Return m x a) {l : ℕ} (hl : l ∣ m) : M.Return l x a :=
  reduce_refine hl ha

private theorem Return.gcd (ha : M.Return m x a) (hb : M.Return m x b) :
    M.Return m x (a.gcd b) := by
  induction a, b using Nat.gcd.induction with
  | H0 => simpa using hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have h := ha.mul (b / a)
    have e : reduceDeck m ((M.τ ^ (b % a)) ((M.τ ^ (a * (b / a))) x)) = reduceDeck m x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.mod_add_div]; exact hb
    rwa [M.stable h] at e

private theorem split_period {ℓ : ℕ} [Fact ℓ.Prime] (k P : ℕ) (hp : 0 < P) :
    (∃ r : ℕ, ¬ ℓ ∣ r ∧ k ∣ P * r) ∨
    (ℓ ∣ k ∧ ∃ r : ℕ, ¬ ℓ ∣ r ∧ P ∣ k / ℓ * r) := by
  let g := k.gcd P
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hp
  let p := k / g
  let q := P / g
  have h : p.Coprime q := Nat.coprime_div_gcd_div_gcd hg
  have hk : k = g * p := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hP : P = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  by_cases hdiv : ℓ ∣ p
  · have hq : ¬ ℓ ∣ q := fun hd => by
      have e := Nat.dvd_gcd hdiv hd
      rw [h, Nat.dvd_one] at e
      exact (Fact.out : Nat.Prime ℓ).ne_one e
    obtain ⟨z, hz⟩ := hdiv
    have he : k = g * z * ℓ := by rw [hk, hz]; ring
    exact Or.inr ⟨by rw [he]; exact dvd_mul_left _ _, q, hq, z, by
      rw [he, Nat.mul_div_cancel _ (Fact.out : Nat.Prime ℓ).pos, hP]; ring⟩
  · exact Or.inl ⟨p, hdiv, q, by rw [hk, hP]; ring⟩

end Dynamics

namespace Dynamics

private theorem kill_coprime {G : Type} [Group G] {g : G} {a b : ℕ}
    (h : a.Coprime b) (ha : g ^ a = 1) (hb : g ^ b = 1) : g = 1 := by
  have e := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  rw [h, Nat.dvd_one] at e
  simpa [e] using pow_orderOf_eq_one g

private theorem kill_prime_power {ℓ : ℕ} [Fact ℓ.Prime] {z : Deck} {r : ℕ} (h : ¬ℓ ∣ r) (n : ℕ)
    (hz : reduceDeck (ℓ ^ n) (z ^ r) = 1) : reduceDeck (ℓ ^ n) z = 1 := by
  have hdiv := (Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime ℓ)).mpr h
  apply kill_coprime (hdiv.pow_left n) _ (by rwa [map_pow] at hz)
  rw [← map_pow]
  exact (reduce_one _ _).mpr ⟨_, rfl⟩

/- Division by a positive integer `r` loses at most `r` powers of the prime `ℓ`. -/
private theorem scale_cancel {ℓ : ℕ} [Fact ℓ.Prime] {z : Deck} {r : ℕ} (n : ℕ) (hr : 0 < r)
    (hz : reduceDeck (ℓ ^ (n + r)) (z ^ r) = 1) : reduceDeck (ℓ ^ n) z = 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : ℓ ∣ r
    · obtain ⟨k, rfl⟩ := h
      obtain ⟨a, ha⟩ := (reduce_one _ _).mp hz
      have hs : n + ℓ * k = (n + ℓ * k - 1) + 1 := by omega
      rw [hs, pow_succ ℓ (n + ℓ * k - 1), pow_mul a] at ha
      rw [show z ^ (ℓ * k) = (z ^ k) ^ ℓ by rw [← pow_mul, mul_comm]] at ha
      have ha' := pow_left_injective (Fact.out : Nat.Prime ℓ).ne_zero ha
      have hk : 0 < k := Nat.pos_of_mul_pos_left hr
      have hk' : k < ℓ * k := by nlinarith [(Fact.out : Nat.Prime ℓ).two_le]
      apply ih k hk' hk
      rw [← map_one (reduceDeck _)]
      apply reduce_refine (pow_dvd_pow ℓ (show n + k ≤ n + ℓ * k - 1 by omega))
      rw [map_one]
      exact (reduce_one _ _).mpr ⟨a, ha'⟩
    · apply kill_prime_power h n
      rw [← map_one (reduceDeck _)]
      apply reduce_refine (pow_dvd_pow ℓ (Nat.le_add_right n r))
      rwa [map_one]

private theorem shift_cancel {m : ℕ} (hm : 0 < m) {z : Deck} {n : ℕ}
    (h : reduceDeck (m * n) (z ^ m) = 1) : reduceDeck n z = 1 := by
  obtain ⟨w, hw⟩ := (reduce_one _ _).mp h
  rw [mul_comm m, pow_mul] at hw
  exact (reduce_one _ _).mpr ⟨w, pow_left_injective hm.ne' hw⟩

variable {M : Dynamics} {P m k q : ℕ} {x : Deck}

private theorem coprime_step {ℓ : ℕ} [Fact ℓ.Prime]
    (ha : ∀ y, reduceDeck ℓ ((M.A ^ P) y) = reduceDeck ℓ y)
    (hm : 0 < m) (h : M.Return m x P) (hq : ¬ ℓ ∣ q) (he : M.Return (m * ℓ) x (P * q)) :
    M.Return (m * ℓ) x P := by
  obtain ⟨r, hr⟩ := (reduce_eq _ _ _).mp h
  have hr' (l : ℕ) : reduceDeck (m * ℓ) ((M.τ ^ (P * l)) x) =
      reduceDeck (m * ℓ) (x * (r ^ l) ^ m) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ P l, add_comm (P * l), pow_add M.τ, Equiv.Perm.mul_apply, M.stable ih P,
        M.translate, hr, map_pow (M.A ^ P), map_pow (M.A ^ P)]
      have e : reduceDeck (m * ℓ) (((M.A ^ P) r ^ l) ^ m) = reduceDeck (m * ℓ) ((r ^ l) ^ m) := by
        obtain ⟨s, hs⟩ := (reduce_eq _ _ _).mp (ha r)
        apply (reduce_eq _ _ _).mpr
        refine ⟨s ^ l, ?_⟩
        rw [hs, mul_pow, mul_pow, mul_comm m ℓ, pow_mul, ← pow_mul s ℓ l, mul_comm ℓ l, pow_mul]
      rw [map_mul, e, pow_succ' r, mul_pow, ← map_mul, mul_assoc]
  have hh : reduceDeck (m * ℓ) ((r ^ q) ^ m) = 1 := by
    have e := (hr' q).symm.trans he
    rwa [map_mul, mul_eq_left] at e
  have e : reduceDeck (ℓ ^ 1) r = 1 := kill_prime_power hq 1 (by
    rw [pow_one]; exact shift_cancel hm hh)
  rw [pow_one] at e
  obtain ⟨s, hs⟩ := (reduce_one _ _).mp e
  exact (reduce_eq _ _ _).mpr ⟨s, by rw [hr, hs, mul_comm m ℓ, pow_mul]⟩

private theorem coprime_lift {ℓ : ℕ} [Fact ℓ.Prime]
    (ha : ∀ y, reduceDeck ℓ ((M.A ^ P) y) = reduceDeck ℓ y)
    (hm : 0 < m) (h : M.Return m x P) (hq : ¬ ℓ ∣ q) (n : ℕ)
    (he : M.Return (m * ℓ ^ n) x (P * q)) : M.Return (m * ℓ ^ n) x P := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, ← mul_assoc] at he ⊢
    exact coprime_step ha (Nat.mul_pos hm (Nat.pos_of_ne_zero (NeZero.ne _)))
      (ih (he.finer (dvd_mul_right _ _))) hq he

/- Let `m` be positive and divisible by `ℓ`, and let `P` be a positive common period of all points
modulo `m`. If a point returns modulo `m * ℓ ^ n` after `k` steps, then it returns modulo
`m * ℓ ^ n` after `P` steps, or `ℓ` divides `k` and it returns modulo `m` after `k / ℓ` steps. -/
private theorem return_alternative {ℓ : ℕ} [Fact ℓ.Prime] (hm : 0 < m) (hdiv : ℓ ∣ m)
    (hp : ∀ y, reduceDeck m ((M.τ ^ P) y) = reduceDeck m y) (hP : 0 < P) (n : ℕ)
    (he : M.Return (m * ℓ ^ n) x k) :
    M.Return (m * ℓ ^ n) x P ∨ (ℓ ∣ k ∧ M.Return m x (k / ℓ)) := by
  rcases split_period (ℓ := ℓ) k P hP with ⟨q, hq, h⟩ | ⟨hd, q, hq, h⟩
  · have ha (y) := reduce_refine hdiv (M.monodromy_period hp y)
    exact Or.inl (coprime_lift ha hm (hp x) hq n (he.dvd h))
  · have a : M.Return m x (k / ℓ * ℓ) := by
      rw [Nat.div_mul_cancel hd]; exact he.finer (dvd_mul_right _ _)
    have b : M.Return m x (k / ℓ * q) := Return.dvd (hp x) h
    have e := a.gcd b
    rw [Nat.gcd_mul_left, (Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime ℓ)).mpr hq,
      mul_one] at e
    exact Or.inr ⟨hd, e⟩

end Dynamics

namespace Dynamics

-- The forward orbits of `x` and `y` meet.
@[nolint docBlame]
public def Reach (M : Dynamics) (x y : Deck) := ∃ i j : ℕ, (M.τ ^ i) x = (M.τ ^ j) y

-- The forward orbits of `x` and `y` meet modulo `m`.
@[nolint docBlame]
public def ReachMod (M : Dynamics) (m : ℕ) (x y : Deck) :=
  ∃ i j : ℕ, reduceDeck m ((M.τ ^ i) x) = reduceDeck m ((M.τ ^ j) y)

-- A modulus that separates the orbits of finitely many points and detects which of these points are
-- fixed.
@[nolint docBlame]
public structure Cut (M : Dynamics) (S : Finset Deck) (ℓ : ℕ) where
  /-- The modulus. -/
  m : ℕ
  /-- The exponent of `ℓ` that detects which points of `S` are fixed. -/
  r : ℕ
  pos : 0 < m
  base : ℓ ∣ m
  level : ℓ ^ r ∣ m
  detect : ∀ z ∈ S, reduceDeck (ℓ ^ r) (M.jump z) = 1 → M.τ z = z
  separate : ∀ i ∈ S, ∀ j ∈ S, M.ReachMod m i j → M.Reach i j

/- A fixed point is fixed by all powers of the permutation. -/
private theorem fixed_iter {M : Dynamics} {i : Deck} (h : M.τ i = i) (n : ℕ) :
    (M.τ ^ n) i = i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]

namespace Cut

variable {M : Dynamics} {S : Finset Deck} {ℓ : ℕ} (C : Cut M S ℓ)

-- The points whose class meets the forward orbit of a point of `S`.
@[expose, nolint docBlame] public def zone (C : Cut M S ℓ) : Set Deck :=
  {z | ∃ i ∈ S, ∃ n : ℕ, reduceDeck C.m ((M.τ ^ n) i) = reduceDeck C.m z}

-- The zone is a union of classes.
public theorem sat : Saturated C.zone C.m := by
  intro i j he
  simp only [zone, Set.mem_ofPred_eq, he]

-- The zone contains `S`.
public theorem contains (z : Deck) (hz : z ∈ S) : z ∈ C.zone := ⟨z,hz,0,rfl⟩

private theorem zone_forward {i : Deck} (hi : i ∈ C.zone) (k : ℕ) : (M.τ ^ k) i ∈ C.zone := by
  obtain ⟨j, hj, n, hn⟩ := hi
  exact ⟨j,hj,k + n,by rw [pow_add, Equiv.Perm.mul_apply, M.stable hn]⟩

-- The permutation preserves the zone.
private theorem zone_iff (i : Deck) : M.τ i ∈ C.zone ↔ i ∈ C.zone := by
  constructor
  · intro hi
    obtain ⟨n, hn, he⟩ := M.period _ C.pos
    apply (C.sat _ _ (he i)).mp
    have h := C.zone_forward hi (n - 1)
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hn] at h
    exact h
  · intro hi
    simpa using C.zone_forward hi 1

-- The permutation of the zone.
@[expose, nolint docBlame] public def perm (C : Cut M S ℓ) : Equiv.Perm C.zone :=
  M.τ.subtypePerm (by exact C.zone_iff)

/- The iterates of the permutation of the zone. -/
private theorem perm_iter (n : ℕ) (i : C.zone) : (C.perm^[n] i).val = (M.τ ^ n) i.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl

-- The forward orbits of the points of `S`.
@[expose, nolint docBlame] public def live (C : Cut M S ℓ) : Set C.zone :=
  {z | ∃ i ∈ S, ∃ n : ℕ, (M.τ ^ n) i = z.val}

-- The permutation maps the forward orbits to themselves.
public theorem live_stable : Set.MapsTo C.perm C.live C.live := by
  rintro z ⟨i,hi,n,hn⟩
  exact ⟨i,hi,n + 1,by rw [pow_succ', Equiv.Perm.mul_apply, hn]; rfl⟩

private theorem orbit_match {x y : C.zone} (hx : x ∈ C.live) (hy : y ∈ C.live)
    (k : ℕ) (he : reduceDeck C.m ((M.τ ^ k) x.val) = reduceDeck C.m y.val) : M.Reach x y := by
  obtain ⟨i,hi,n,hn⟩ := hx
  obtain ⟨j,hj,l,hl⟩ := hy
  have hr : M.ReachMod C.m i j := ⟨k + n,l,by rw [pow_add, Equiv.Perm.mul_apply, hn, hl, he]⟩
  obtain ⟨a,b,h⟩ := C.separate i hi j hj hr
  refine ⟨l + a,n + b,?_⟩
  rw [← hn, ← hl, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
    ← pow_add, ← pow_add, show l + a + n = n + l + a by omega, show n + b + l = n + l + b by omega,
    pow_add, pow_add M.τ (n + l) b, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h]

private theorem near (x : C.zone) (h : reduceDeck (ℓ ^ C.r) (M.jump x) = 1) :
    ∃ i ∈ S, M.τ i = i ∧ reduceDeck C.m x.val = reduceDeck C.m i := by
  obtain ⟨i,hi,n,he⟩ := x.property
  have hj := M.jump_stable (reduce_refine C.level he)
  rw [h, M.jump_pow] at hj
  have hi' : reduceDeck (ℓ ^ C.r) (M.jump i) = 1 := by
    rw [← map_one (reduceDeck (ℓ ^ C.r))] at hj
    have e := reduce_natural (M.A ^ n : MulAut Deck).symm.toMonoidHom _ _ hj
    simpa using e
  have hf := C.detect i hi hi'
  exact ⟨_,hi,hf,by rw [fixed_iter hf] at he; exact he.symm⟩

/- For labels of a high enough level, a point whose label returns after `k` steps has at the given
level the label of a fixed point of `S`, or `ℓ` divides `k` and its label at that level returns
after `k / ℓ` steps. -/
private theorem grow [Fact ℓ.Prime] (n : ℕ) : ∃ l, n ≤ l ∧ ∀ (x : C.zone) (k : ℕ),
    M.Return (C.m * ℓ ^ l) x k → (∃ i ∈ S, M.τ i = i ∧
      reduceDeck (C.m * ℓ ^ n) x.val = reduceDeck (C.m * ℓ ^ n) i) ∨
      (ℓ ∣ k ∧ M.Return (C.m * ℓ ^ n) x (k / ℓ)) := by
  have hm := C.pos
  let m := C.m * ℓ ^ n
  have hpos : 0 < m := Nat.mul_pos hm (Nat.pos_of_ne_zero (NeZero.ne _))
  obtain ⟨P,hP,hp⟩ := M.period _ hpos
  let L := displacement (M.A ^ P)
  obtain ⟨d,hd,B,_,hB⟩ := dilate L (displacement_inj (M.free P hP))
  have cancel (z : Deck) (a : ℕ) (h : reduceDeck (ℓ ^ (a + d)) ((M.A ^ P) z) =
      reduceDeck (ℓ ^ (a + d)) z) : reduceDeck (ℓ ^ a) z = 1 := by
    apply scale_cancel _ hd
    rw [← hB]
    have he : reduceDeck (ℓ ^ (a + d)) (L z) = reduceDeck (ℓ ^ (a + d)) 1 := by
      rw [show L z = _ from displacement_apply _ _, map_div, h, div_self', map_one]
    simpa using reduce_natural B _ _ he
  let l := n + (C.r + d)
  refine ⟨l, by dsimp [l]; omega, fun x k he => ?_⟩
  have he' : M.Return (m * ℓ ^ (C.r + d)) x k := by
    dsimp only [m]; rw [mul_assoc, ← pow_add]; exact he
  rcases return_alternative hpos (C.base.trans (dvd_mul_right _ _)) hp hP _ he' with h | h
  · left
    have ht : M.Return (C.m * ℓ ^ l) x P := by
      dsimp only [m] at h; rw [mul_assoc, ← pow_add] at h; exact h
    have hh : M.Return (ℓ ^ (C.r + d)) x P := h.finer (dvd_mul_left _ _)
    have hj := M.jump_stable hh
    rw [M.jump_pow] at hj
    obtain ⟨i,hi,hf,hx⟩ := C.near x (cancel _ _ hj)
    obtain ⟨z,hz⟩ := (reduce_eq _ _ _).mp hx
    have hfix : (M.τ ^ P) i = i := fixed_iter hf P
    have hdiff : reduceDeck (ℓ ^ l) ((M.A ^ P) z / z) = 1 := by
      apply shift_cancel hm
      rw [div_pow, ← map_pow (M.A ^ P : MulAut Deck), map_div, div_eq_one]
      rw [Return, hz, M.translate, hfix, map_mul, map_mul, mul_right_inj] at ht
      exact ht
    have hc := reduce_refine (pow_dvd_pow ℓ (show n + d ≤ l by dsimp [l]; omega))
      (show reduceDeck (ℓ ^ l) ((M.A ^ P) z / z) = reduceDeck (ℓ ^ l) 1 by simpa using hdiff)
    rw [map_div, map_one, div_eq_one] at hc
    obtain ⟨b,hb⟩ := (reduce_one _ _).mp (cancel z n hc)
    exact ⟨i,hi,hf,(reduce_eq _ _ _).mpr ⟨b, by rw [hz, hb, mul_comm C.m, pow_mul]⟩⟩
  · exact .inr h

end Cut
end Dynamics

private theorem separate_power {ℓ : ℕ} [Fact ℓ.Prime] {x y : Deck}
    (h : ∀ n : ℕ, reduceDeck (ℓ ^ n) x = reduceDeck (ℓ ^ n) y) :
    x = y := by
  have e (u v : ℤ) (hh : ∀ n : ℕ, (u : ZMod (ℓ ^ n)) = v) : u = v := by
    by_contra hn
    have hv := sub_ne_zero.mpr (Ne.symm hn)
    let n := (v - u).natAbs
    have hh' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hh n)
    have hl := Int.natAbs_le_of_dvd_ne_zero hh' hv
    rw [Int.natAbs_natCast] at hl
    exact (Nat.lt_pow_self (Fact.out : Nat.Prime ℓ).one_lt (n := n)).not_ge hl
  exact Prod.ext (toAdd.injective (e x.1.toAdd y.1.toAdd (fun n =>
    congrArg (fun z : Cells (ℓ ^ n) => z.1.toAdd) (h n))))
    (toAdd.injective (e x.2.toAdd y.2.toAdd (fun n =>
      congrArg (fun z : Cells (ℓ ^ n) => z.2.toAdd) (h n))))

namespace Dynamics

private theorem stable_iff (M : Dynamics) {x y : Deck} {m : ℕ} (hm : 0 < m) (j : ℕ) :
    reduceDeck m ((M.τ ^ j) x) = reduceDeck m ((M.τ ^ j) y) ↔ reduceDeck m x = reduceDeck m y := by
  refine ⟨fun h => ?_, fun h => M.stable h j⟩
  obtain ⟨P,hP,hp⟩ := M.period _ hm
  have e := M.stable h (P * j - j)
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add,
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hP)] at e
  have hx : M.Return m x (P * j) := Return.mul (hp x) _
  have hy : M.Return m y (P * j) := Return.mul (hp y) _
  exact hx.symm.trans (e.trans hy)

namespace Cut
variable {M : Dynamics} {S : Finset Deck} {ℓ : ℕ} (C : Cut M S ℓ)

variable [Fact ℓ.Prime]

private theorem divisibility (x : C.zone) (hx : M.τ x ≠ x) (s : ℕ) :
    ∃ n, ∀ k, M.Return (C.m * ℓ ^ n) x k → ℓ ^ s ∣ k := by
  have hd : ∃ d, reduceDeck (ℓ ^ d) (M.τ x) ≠ reduceDeck (ℓ ^ d) x := by
    by_contra! h
    exact hx (separate_power h)
  obtain ⟨d, hd⟩ := hd
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨l, _, hl⟩ := C.grow (max d n)
    refine ⟨l, fun k hk => ?_⟩
    rcases hl x k hk with ⟨i, _, hi, e⟩ | ⟨hdiv,h⟩
    · have h' := reduce_refine ((pow_dvd_pow ℓ (le_max_left d n)).trans (dvd_mul_left _ _)) e
      have eq := M.stable h' 1
      rw [pow_one, hi, ← h'] at eq
      exact (hd eq).elim
    · have h' := hn (k / ℓ) (h.finer (mul_dvd_mul_left _ (pow_dvd_pow ℓ (le_max_right d n))))
      rw [pow_succ]
      have hc : ℓ ^ s * ℓ ∣ k / ℓ * ℓ := mul_dvd_mul h' (dvd_refl _)
      rwa [Nat.div_mul_cancel hdiv] at hc

/- For each power of `ℓ`, the number `k n + b` agrees with `a` modulo that power for all
sufficiently large `n`. -/
private def Align (ℓ : ℕ) (k : ℕ → ℕ) (a b : ℕ) :=
  ∀ s : ℕ, ∃ N, ∀ n ≥ N, (k n + b) % ℓ ^ s = a % ℓ ^ s

private theorem align_eq {k : ℕ → ℕ} {a b c d : ℕ} (h : Align ℓ k a b) (g : Align ℓ k c d) :
    a + d = c + b := by
  let s := a + d + c + b
  obtain ⟨i, hi⟩ := h s
  obtain ⟨j, hj⟩ := g s
  specialize hi (max i j) (le_max_left _ _)
  specialize hj (max i j) (le_max_right _ _)
  have h₁ : (a + d) % ℓ ^ s = (c + b) % ℓ ^ s := by
    rw [Nat.add_mod a, Nat.add_mod c, ← hi, ← hj, ← Nat.add_mod, ← Nat.add_mod,
      Nat.add_right_comm (k _)]
  have hl : s < ℓ ^ s := Nat.lt_pow_self (Fact.out : Nat.Prime ℓ).one_lt
  have hₐ : a + d ≤ s := by dsimp [s]; omega
  have hₑ : c + b ≤ s := by dsimp [s]; omega
  rwa [Nat.mod_eq_of_lt (hₐ.trans_lt hl), Nat.mod_eq_of_lt (hₑ.trans_lt hl)] at h₁

private theorem align_pair {x y : C.zone} (hx : x ∈ C.live) (hy : y ∈ C.live)
    (k : ℕ → ℕ) (h : ∀ n, reduceDeck (C.m * ℓ ^ n) ((M.τ ^ k n) x) =
      reduceDeck (C.m * ℓ ^ n) y) :
    (x = y ∧ M.τ x = x) ∨ ∃ a b : ℕ, (M.τ ^ a) x = (M.τ ^ b) y ∧ Align ℓ k a b := by
  by_cases he : M.τ x = x
  · refine .inl ⟨Subtype.ext (separate_power (ℓ := ℓ) (fun n => ?_)), he⟩
    have hh := reduce_refine (dvd_mul_left _ _) (h n)
    rwa [fixed_iter he] at hh
  obtain ⟨a,b,hab⟩ := C.orbit_match hx hy (k 0) (reduce_refine (dvd_mul_right _ _) (h 0))
  refine .inr ⟨a,b,hab,?_⟩
  intro s
  obtain ⟨i, hi⟩ := C.divisibility x he s
  refine ⟨i, fun n hn => ?_⟩
  let m := C.m * ℓ ^ i
  have hm : 0 < m := Nat.mul_pos C.pos (Nat.pos_of_ne_zero (NeZero.ne _))
  have eq : reduceDeck m ((M.τ ^ (k n + b)) x) = reduceDeck m ((M.τ ^ a) x) := by
    have h₀ := reduce_refine (mul_dvd_mul_left C.m (pow_dvd_pow ℓ hn)) (h n)
    rw [add_comm, pow_add, Equiv.Perm.mul_apply, hab]; exact M.stable h₀ _
  have aux {r t : ℕ} (h : t ≤ r)
      (e : reduceDeck m ((M.τ ^ r) x) = reduceDeck m ((M.τ ^ t) x)) : r % ℓ ^ s = t % ℓ ^ s := by
    have hu : M.Return m x (r - t) := by
      apply (M.stable_iff hm t).mp
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le h, e]
    have hd := hi _ hu
    have hh := Nat.mod_eq_zero_of_dvd hd
    have e' := Nat.add_mod (r - t) t (ℓ ^ s)
    rw [hh, zero_add, Nat.mod_mod, Nat.sub_add_cancel h] at e'; exact e'
  rcases le_total a (k n + b) with hl | hl
  · exact aux hl eq
  · exact (aux hl eq.symm).symm

end Cut
end Dynamics

namespace Dynamics.Cut

variable {M : Dynamics} {S : Finset Deck} {ℓ : ℕ} (C : Cut M S ℓ)

variable [Fact ℓ.Prime]

/- If iterates of a list of points on the forward orbits have the labels of a second such list for
every level of the labels, then some iterates of the two lists are equal. -/
private theorem hit (l r : List C.zone) (hl : ∀ i ∈ l, i ∈ C.live)
    (hr : ∀ i ∈ r, i ∈ C.live)
    (h : ∀ n, ∃ t : ℕ, ((List.map C.perm)^[t] l).map (primaryCell ℓ C.m C.zone n) =
      r.map (primaryCell ℓ C.m C.zone n)) :
    ∃ a b : ℕ, (List.map C.perm)^[a] l = (List.map C.perm)^[b] r := by
  choose k hk using h
  have eq : l.length = r.length := by simpa [map_iterate] using congrArg List.length (hk 0)
  have select : ∃ a b : ℕ, ∀ c d, Align ℓ k c d → a + d = c + b := by
    by_cases h : ∃ a b, Align ℓ k a b
    · obtain ⟨a,b,h⟩ := h
      exact ⟨a,b,fun _ _ h' => align_eq h h'⟩
    · exact ⟨0,0,fun c d h' => (h ⟨c,d,h'⟩).elim⟩
  obtain ⟨a,b,hsel⟩ := select
  refine ⟨a,b,?_⟩
  rw [map_iterate, map_iterate]
  apply List.ext_getElem (by simp [eq])
  intro i hi hj
  rw [List.getElem_map, List.getElem_map]
  have h₁ : i < l.length := by simpa using hi
  have h₂ : i < r.length := by simpa using hj
  have pair (n : ℕ) : reduceDeck (C.m * ℓ ^ n) ((M.τ ^ k n) l[i].val) =
      reduceDeck (C.m * ℓ ^ n) r[i].val := by
    have e := hk n
    rw [map_iterate, List.map_map] at e
    have h := congrArg (fun a => a[i]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
      Option.map_some, Option.some.injEq, Function.comp_apply] at h
    unfold primaryCell at h
    rw [C.perm_iter] at h
    exact (corner_eq (Nat.mul_pos C.pos (Nat.pos_of_ne_zero (NeZero.ne _)))).mp h
  apply Subtype.ext
  rw [C.perm_iter, C.perm_iter]
  rcases C.align_pair (hl _ (List.getElem_mem h₁)) (hr _ (List.getElem_mem h₂)) k pair with
    ⟨he,hf⟩ | ⟨c,d,he,hc⟩
  · rw [← he, fixed_iter hf, fixed_iter hf]
  · apply (M.τ ^ d).injective
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add,
      add_comm d a, hsel c d hc, add_comm c b, add_comm d b,
      pow_add, pow_add M.τ b d, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he]

/- The labels of some level separate finitely many points. -/
private theorem distinct (T : Finset C.zone) :
    ∃ n, Set.InjOn (primaryCell ℓ C.m C.zone n) ↑T := by
  classical
  have hi (p : T × T) : ∃ n : ℕ,
      reduceDeck (ℓ ^ n) p.1.val.val = reduceDeck (ℓ ^ n) p.2.val.val → p.1.val = p.2.val := by
    by_cases h : p.1.val = p.2.val
    · exact ⟨0,fun _ => h⟩
    by_contra! he
    exact h (Subtype.ext (separate_power (ℓ := ℓ) (fun n => (he n).1)))
  choose n hn using hi
  let k := Finset.univ.sup n
  refine ⟨k, ?_⟩
  intro i hi j hj he
  let p : T × T := (⟨i,hi⟩,⟨j,hj⟩)
  have hle : n p ≤ k := Finset.le_sup (f := n) (Finset.mem_univ p)
  exact hn p (reduce_refine ((pow_dvd_pow ℓ hle).trans (dvd_mul_left _ _))
    ((corner_eq (Nat.mul_pos C.pos (Nat.pos_of_ne_zero (NeZero.ne _)))).mp he))

-- The labels form a grid.
@[nolint docBlame]
public noncomputable def grid : Grid (primaryCell ℓ C.m C.zone) C.perm ℓ C.live := by
  classical
  let j : S → C.zone := fun i => ⟨i, C.contains _ i.property⟩
  let A := Finset.univ.filter fun i : S => M.τ i = i.val
  have e (n : ℕ) (i k : C.zone) :
      primaryCell ℓ C.m C.zone n i = primaryCell ℓ C.m C.zone n k ↔
        reduceDeck (C.m * ℓ ^ n) i.val = reduceDeck (C.m * ℓ ^ n) k.val :=
    corner_eq (Nat.mul_pos C.pos (Nat.pos_of_ne_zero (NeZero.ne _)))
  refine ⟨?_,?_,?_,by exact C.distinct,A.image j,?_,?_,?_,by exact C.hit⟩
  · intro n m h i k he
    exact (e _ _ _).mpr (reduce_refine (mul_dvd_mul_left C.m (pow_dvd_pow ℓ h))
      ((e _ _ _).mp he))
  · intro n i k he
    exact (e _ _ _).mpr (M.stable ((e _ _ _).mp he) 1)
  · intro n
    obtain ⟨P,hP,hp⟩ := M.period _ (Nat.mul_pos C.pos (Nat.pos_of_ne_zero (NeZero.ne (ℓ ^ n))))
    exact ⟨P,hP,fun i => (e _ _ _).mpr (by rw [C.perm_iter]; exact hp _)⟩
  · intro i hi
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨z,z.property,0,rfl⟩
  · intro i hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    exact Subtype.ext (Finset.mem_filter.mp hz).2
  · intro n
    obtain ⟨m,hn,hm⟩ := C.grow n
    refine ⟨m,hn,fun i k h => ?_⟩
    have h' := (e _ _ _).mp h
    rw [C.perm_iter] at h'
    rcases hm i k h' with ⟨z, hz, hf, he⟩ | ⟨hd,he⟩
    · let a : S := ⟨z,hz⟩
      exact .inl ⟨j a, Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,
        rfl⟩, (e _ _ _).mpr he⟩
    · exact .inr ⟨hd,(e _ _ _).mpr (by rw [C.perm_iter]; exact he)⟩

end Dynamics.Cut

section PlaneOrbit

/- The determinant of two vectors of `ℤ²`. -/
private def wedge (x y : Deck) : ℤ :=
  x.1.toAdd * y.2.toAdd - x.2.toAdd * y.1.toAdd

-- The determinant of an automorphism of `ℤ²`.
@[nolint docBlame]
public def det2 (A : MulAut Deck) := wedge (A (point 1 0)) (A (point 0 1))
/- The trace of an automorphism of `ℤ²`. -/
private def tr2 (A : MulAut Deck) := (A (point 1 0)).1.toAdd + (A (point 0 1)).2.toAdd

/- An automorphism of `ℤ²` in coordinates. -/
private theorem deck_coordinates (A : MulAut Deck) (z : Deck) :
    A z = point ((A (point 1 0)).1.toAdd * z.1.toAdd + (A (point 0 1)).1.toAdd * z.2.toAdd)
      ((A (point 1 0)).2.toAdd * z.1.toAdd + (A (point 0 1)).2.toAdd * z.2.toAdd) :=
  deck_formula A.toMonoidHom z.1.toAdd z.2.toAdd

/- An automorphism multiplies determinants of vectors by its determinant. -/
private theorem wedge_natural (A : MulAut Deck) (x y : Deck) :
    wedge (A x) (A y) = det2 A * wedge x y := by
  rw [deck_coordinates A x, deck_coordinates A y]
  simp only [det2, wedge, point, toAdd_ofAdd]
  ring

-- The square of an automorphism of `ℤ²` has determinant one.
public theorem det_square (A : MulAut Deck) : det2 (A ^ 2) = 1 := by
  have h := wedge_natural A (A⁻¹ (point 1 0)) (A⁻¹ (point 0 1))
  rw [MulAut.apply_inv_self, MulAut.apply_inv_self, show wedge (point 1 0) (point 0 1) = 1 by
    simp [wedge]] at h
  have hd : det2 A ∣ 1 := ⟨_,h⟩
  have ha := Int.natAbs_le_of_dvd_ne_zero hd one_ne_zero
  rw [det2, pow_two, MulAut.mul_apply, MulAut.mul_apply, wedge_natural]
  change det2 A * det2 A = 1
  have h0 : det2 A ≠ 0 := by intro e; simp [e] at hd
  rcases (show det2 A = 1 ∨ det2 A = -1 by omega) with e|e <;> rw [e] <;> norm_num

private theorem wedge_pow (x y : Deck) (n : ℕ) :
    wedge (x ^ n) (y ^ n) = (n : ℤ) ^ 2 * wedge x y := by
  simp only [wedge, Prod.pow_fst, Prod.pow_snd, toAdd_pow, nsmul_eq_mul]; ring

/- The greatest common divisor of the coordinates of a vector. -/
private def content (x : Deck) := x.1.toAdd.natAbs.gcd x.2.toAdd.natAbs

private theorem content_dvd (x : Deck) (n : ℕ) :
    n ∣ content x ↔ reduceDeck n x = 1 := by
  rw [content, Nat.dvd_gcd_iff, reduce_one]
  simp only [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨point a b, by rw [point_pow]; exact Prod.ext (toAdd.injective ha) (toAdd.injective hb)⟩
  · rintro ⟨z,rfl⟩
    simp only [Prod.pow_fst, Prod.pow_snd, toAdd_pow, nsmul_eq_mul, dvd_mul_right, and_self]

private theorem content_auto (A : MulAut Deck) (x : Deck) : content (A x) = content x := by
  have he (f : MulAut Deck) (z : Deck) : content z ∣ content (f z) := by
    rw [content_dvd, reduce_one]
    obtain ⟨w,hw⟩ := (reduce_one _ _).mp ((content_dvd z _).mp (dvd_refl _))
    exact ⟨f w, (congrArg f hw).trans (map_pow ..)⟩
  exact Nat.dvd_antisymm (by simpa using he A.symm (A x)) (he A x)

private theorem content_zpow (x : Deck) (n : ℤ) : content (x ^ n) = n.natAbs * content x := by
  have fst : (x ^ n).1 = x.1 ^ n := rfl
  have snd : (x ^ n).2 = x.2 ^ n := rfl
  rw [content, fst, snd, toAdd_zpow, toAdd_zpow, zsmul_eq_mul, zsmul_eq_mul,
    Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_left]
  rfl

/- If the linear part has no nonzero periodic vectors, only the trivial vector is proportional to
its image. -/
private theorem wedge_independent (M : Dynamics) {x : Deck} (hx : wedge x (M.A x) = 0) : x = 1 := by
  by_contra hn
  have hc : 0 < content x := by
    by_contra! he
    have e := (content_dvd x 0).mp (by rw [Nat.eq_zero_of_le_zero he])
    obtain ⟨y, hy⟩ := (reduce_one _ _).mp e
    exact hn (by simpa using hy)
  have hxy : ∃ i j : ℤ, i ≠ 0 ∧ (M.A x) ^ i = x ^ j := by
    have hz (z : Deck) (i : ℤ) : z ^ i = point (i * z.1.toAdd) (i * z.2.toAdd) := by
      apply Prod.ext <;> apply toAdd.injective <;> simp
    unfold wedge at hx
    by_cases h : x.1.toAdd = 0
    · have he : x.2.toAdd ≠ 0 := by
        intro he; exact hn (Prod.ext (toAdd.injective h) (toAdd.injective he))
      exact ⟨_,(M.A x).2.toAdd,he,by rw [hz,hz]; congr 1 <;> nlinarith⟩
    · exact ⟨_,(M.A x).1.toAdd,h,by rw [hz,hz]; congr 1 <;> nlinarith⟩
  obtain ⟨i,j,hi,h⟩ := hxy
  have he := congrArg content h
  rw [content_zpow, content_zpow, content_auto] at he
  have heq := mul_right_cancel₀ hc.ne' he
  have hj : j = i ∨ j = -i := by omega
  apply hn
  apply M.free 2 (by decide)
  rw [pow_two, MulAut.mul_apply]
  rcases hj with rfl|rfl
  · have hh := (zpow_left_inj hi).mp h
    rw [hh,hh]
  · rw [zpow_neg, ← inv_zpow] at h
    have hh := (zpow_left_inj hi).mp h
    rw [hh,map_inv,hh,inv_inv]

end PlaneOrbit

section TraceRecurrence

/- The characteristic equation of an automorphism of determinant one. -/
private theorem cayley (A : MulAut Deck) (ha : det2 A = 1) (z : Deck) :
    A (A z) = A z ^ tr2 A * z⁻¹ := by
  have he : A (A z) = A z ^ tr2 A * z ^ (-det2 A) := by
    rw [deck_coordinates A (A z), deck_coordinates A z]
    apply Prod.ext <;> apply toAdd.injective <;>
      simp [tr2, det2, wedge, point] <;> ring
  simpa [ha] using he

/- The coefficients of the powers of an automorphism of determinant one, as a recurrence in its
trace. -/
private def pairStep (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => (a * (pairStep a n).1 + (pairStep a n).2, -(pairStep a n).1)

/- The coefficient of the automorphism in its `n`-th power, when its determinant is one
(`recurrence`). -/
private def first (A : MulAut Deck) (n : ℕ) := (pairStep (tr2 A) n).1
/- The coefficient of the identity in the `n`-th power of an automorphism of determinant one
(`recurrence`). -/
private def second (A : MulAut Deck) (n : ℕ) := (pairStep (tr2 A) n).2

private theorem first_succ (A : MulAut Deck) (n : ℕ) :
    first A (n + 1) = tr2 A * first A n + second A n := rfl

private theorem second_succ (A : MulAut Deck) (n : ℕ) : second A (n + 1) = -first A n := rfl

private theorem unimodular (A : MulAut Deck) (n : ℕ) :
    first A n * (tr2 A * second A n + first A n) + (second A n) ^ 2 = 1 := by
  induction n with
  | zero => simp [first, second, pairStep]
  | succ n ih => rw [first_succ, second_succ]; linear_combination ih

/- The powers of an automorphism of determinant one as combinations of the automorphism and the
identity. -/
private theorem recurrence (A : MulAut Deck) (ha : det2 A = 1) (n : ℕ) (z : Deck) :
    (A ^ n) z = (A z) ^ (first A n) * z ^ (second A n) := by
  induction n with
  | zero => simp [first,second,pairStep]
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_zpow, map_zpow,
      cayley A ha, mul_zpow, ← zpow_mul, inv_zpow, ← zpow_neg, first_succ, second_succ,
      zpow_add, mul_right_comm]

private theorem recurrence_period (A : MulAut Deck) (ha : det2 A = 1) (n : ℕ) (z : Deck) :
    reduceDeck (first A n).natAbs ((A ^ (n + n)) z) = reduceDeck (first A n).natAbs z := by
  let π := reduceDeck (first A n).natAbs
  have hk (w : Deck) : π (w ^ first A n) = 1 := by
    have hp : π (w ^ (first A n).natAbs) = 1 := (reduce_one _ _).mpr ⟨_,rfl⟩
    rw [← zpow_natCast, Int.natCast_natAbs] at hp
    rcases le_total 0 (first A n) with h|h
    · rwa [abs_of_nonneg h] at hp
    · rwa [abs_of_nonpos h, zpow_neg, map_inv, inv_eq_one] at hp
  have he (w : Deck) : π ((A ^ n) w) = π w ^ second A n := by
    rw [recurrence A ha, map_mul, hk, one_mul, map_zpow]
  have hu := unimodular A n
  let b := tr2 A * second A n + first A n
  have h₁ : second A n * second A n = 1 - first A n * b := by
    unfold b; rw [← pow_two]; linear_combination hu
  change π _ = π _
  rw [pow_add, MulAut.mul_apply, he, he, ← zpow_mul, h₁, zpow_sub, zpow_one, zpow_mul,
    ← map_zpow, hk, one_zpow, inv_one, mul_one]

private theorem record_high (M : Dynamics) (ha : det2 M.A = 1) (K : ℕ) :
    ∃ n : ℕ, 0 < n ∧ K < (first M.A n).natAbs ∧ ∀ j ≤ n,
      (first M.A j).natAbs ≤ (first M.A n).natAbs ∧
      (second M.A j).natAbs ≤ (first M.A n).natAbs := by
  classical
  have hu : ∃ n, K < (first M.A n).natAbs := by
    by_contra! h
    let I := Set.Icc (-(K : ℤ) - 1) ((K : ℤ) + 1)
    have h₁ (n : ℕ) : first M.A n ∈ I := Set.mem_Icc.mpr (by specialize h n; omega)
    have h₂ (n : ℕ) : second M.A n ∈ I := by
      apply Set.mem_Icc.mpr
      cases n with
      | zero => change _ ≤ (1 : ℤ) ∧ 1 ≤ _; omega
      | succ n => rw [second_succ]; specialize h n; omega
    let f (n : ℕ) : I × I := (⟨_, h₁ n⟩, ⟨_, h₂ n⟩)
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hfst : first M.A i = first M.A j := congrArg (fun z : I × I => z.1.val) he
    have hsnd : second M.A i = second M.A j := congrArg (fun z : I × I => z.2.val) he
    apply hij
    apply Nat.cast_injective (R := ℤ)
    apply no_period M.free (show point 1 0 ≠ 1 from fun e => one_ne_zero (point_inj
      (show point 1 0 = point 0 0 from e)).1)
    rw [zpow_natCast, zpow_natCast, recurrence _ ha, recurrence M.A ha j, hfst, hsnd]
  let n := Nat.find hu
  have hn : K < (first M.A n).natAbs := Nat.find_spec hu
  have hpos : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hn
    simp [first,pairStep] at hn
  have hbound (j : ℕ) (hj : j < n) : (first M.A j).natAbs ≤ (first M.A n).natAbs :=
    (not_lt.mp (Nat.find_min hu hj)).trans hn.le
  refine ⟨n,hpos,hn,fun j hj => ⟨?_,?_⟩⟩
  · rcases hj.eq_or_lt with rfl|h
    · exact le_rfl
    · exact hbound _ h
  · cases j with
    | zero => change 1 ≤ _; omega
    | succ j => rw [second_succ, Int.natAbs_neg]; exact hbound j hj

end TraceRecurrence

section WedgeBound

private theorem wedge_mix (x y z w : Deck) :
    wedge (x / y) (z / w) = wedge x z + wedge y w - wedge x w - wedge y z := by
  simp only [wedge, div_eq_mul_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
    toAdd_mul, toAdd_inv]; ring

/- The determinant is linear in the first vector. -/
private theorem wedge_left (x y z : Deck) (i j : ℤ) :
    wedge (x ^ i * y ^ j) z = i * wedge x z + j * wedge y z := by
  simp [wedge]; ring

/- The determinant is linear in the second vector. -/
private theorem wedge_right (x y z : Deck) (i j : ℤ) :
    wedge z (x ^ i * y ^ j) = i * wedge z x + j * wedge z y := by
  simp [wedge]; ring

/- The powers of an automorphism of determinant one preserve determinants. -/
private theorem wedge_orbit (A : MulAut Deck) (ha : det2 A = 1) (n : ℕ) (x y : Deck) :
    wedge ((A ^ n) x) ((A ^ n) y) = wedge x y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', MulAut.mul_apply, MulAut.mul_apply, wedge_natural, ha, one_mul, ih]

/- The determinant of a vector and its image. -/
private def motion (A : MulAut Deck) (x : Deck) := wedge x (A x)
/- The symmetric sum of the determinants of a vector and the image of another one. -/
private def overlap (A : MulAut Deck) (x y : Deck) := wedge x (A y) + wedge y (A x)

private theorem motion_eq (A : MulAut Deck) (ha : det2 A = 1) (j : ℕ) (x y : Deck) :
    motion A ((A ^ j) x / y) = motion A x + motion A y - first A j * overlap A (A x) y -
      second A j * overlap A x y := by
  rw [motion, map_div, wedge_mix]
  have e : A ((A ^ j) x) = (A ^ j) (A x) := by
    rw [← MulAut.mul_apply, ← pow_succ', pow_succ, MulAut.mul_apply]
  rw [e, wedge_orbit A ha, recurrence A ha j x, recurrence A ha j (A x), wedge_left, wedge_right]
  unfold motion overlap
  ring

/- A bound for the terms of `motion_eq` that do not depend on the power of `A`. -/
private def motion_bound (A : MulAut Deck) (x y : Deck) :=
  (motion A x + motion A y).natAbs + (overlap A (A x) y).natAbs + (overlap A x y).natAbs

private theorem motion_lt (A : MulAut Deck) (ha : det2 A = 1) (x y : Deck)
    {j m : ℕ} (hm : motion_bound A x y < m) (h₁ : (first A j).natAbs ≤ m)
    (h₂ : (second A j).natAbs ≤ m) : (motion A ((A ^ j) x / y)).natAbs < m ^ 2 := by
  have h : 0 < m := by omega
  rw [motion_eq A ha]
  refine lt_of_le_of_lt (Int.natAbs_sub_le ..) ?_
  refine lt_of_le_of_lt (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _) ?_
  rw [Int.natAbs_mul, Int.natAbs_mul]
  refine lt_of_le_of_lt (b := m * motion_bound A x y) ?_ ?_
  · rw [motion_bound, mul_add, mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ h) (Nat.mul_le_mul_right _ h₁))
      (Nat.mul_le_mul_right _ h₂)
  · rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hm h

private theorem short_match (M : Dynamics) (ha : det2 M.A = 1) (x y : Deck)
    {j m : ℕ} (hm : motion_bound M.A x y < m) (h₁ : (first M.A j).natAbs ≤ m)
    (h₂ : (second M.A j).natAbs ≤ m)
    (he : reduceDeck m ((M.A ^ j) x) = reduceDeck m y) : (M.A ^ j) x = y := by
  obtain ⟨z,hz⟩ := (reduce_eq _ _ _).mp he
  have hl := motion_lt _ ha x y hm h₁ h₂
  have e : (M.A ^ j) x / y = z ^ m := by rw [hz, mul_div_cancel_left]
  rw [e, motion, map_pow, wedge_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hl
  have hv : wedge z (M.A z) = 0 := by
    by_contra hn
    exact hl.not_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn))
  rw [hz, wedge_independent M hv, one_pow, mul_one]

end WedgeBound

section OrbitTest

private theorem remainder_orbit (A : MulAut Deck) (n m : ℕ)
    (h : ∀ z, reduceDeck m ((A ^ n) z) = reduceDeck m z) (k : ℕ) (x : Deck) :
    reduceDeck m ((A ^ k) x) = reduceDeck m ((A ^ (k % n)) x) := by
  have he (l : ℕ) (y : Deck) : reduceDeck m ((A ^ (n * l)) y) = reduceDeck m y := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ n l, add_comm (n * l), pow_add A, MulAut.mul_apply, h, ih]
  conv_lhs => rw [← Nat.mod_add_div k n, add_comm, pow_add, MulAut.mul_apply, he]

private theorem moving_match (M : Dynamics) (ha : det2 M.A = 1) (x y : Deck) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, reduceDeck m ((M.A ^ k) x) = reduceDeck m y →
      (∃ a : ℕ, (M.A ^ a) x = y) ∨ (∃ b : ℕ, (M.A ^ b) y = x) := by
  obtain ⟨n, hn, hm, hbound⟩ := record_high M ha
    (max (motion_bound M.A x y) (motion_bound M.A y x))
  let m := (first M.A n).natAbs
  refine ⟨m, by dsimp [m]; omega, fun k he => ?_⟩
  let j := k % (n + n)
  have hlim : j < n + n := Nat.mod_lt k (by omega)
  have hper : ∀ z, reduceDeck m ((M.A ^ (n + n)) z) = reduceDeck m z := recurrence_period M.A ha n
  have he' : reduceDeck m ((M.A ^ j) x) = reduceDeck m y :=
    (remainder_orbit M.A (n + n) m hper k x).symm.trans he
  rcases le_total j n with hj | hj
  · exact .inl ⟨j, short_match M ha _ _ ((le_max_left _ _).trans_lt hm)
      (hbound j hj).1 (hbound j hj).2 he'⟩
  · let b := n + n - j
    have hb : b ≤ n := by dsimp [b]; omega
    refine .inr ⟨b, short_match M ha _ _ ((le_max_right _ _).trans_lt hm)
      (hbound b hb).1 (hbound b hb).2 ?_⟩
    have h := reduce_natural (M.A ^ b : MulAut Deck).toMonoidHom _ _ he'.symm
    simp only [MulEquiv.coe_toMonoidHom, ← MulAut.mul_apply, ← pow_add,
      show b + j = n + n from Nat.sub_add_cancel hlim.le, hper] at h
    exact h

private theorem Dynamics.reach_mod_one (M : Dynamics) {m : ℕ} (hm : 0 < m) {x y : Deck}
    (h : M.ReachMod m x y) :
    ∃ k : ℕ, reduceDeck m ((M.τ ^ k) x) = reduceDeck m y := by
  obtain ⟨i,j,hij⟩ := h
  obtain ⟨P,hP,hp⟩ := M.period _ hm
  let r := P * j - j
  refine ⟨r + i, ?_⟩
  have hh : M.Return m y (P * j) := Dynamics.Return.mul (hp y) _
  rw [pow_add, Equiv.Perm.mul_apply, M.stable hij, ← Equiv.Perm.mul_apply, ← pow_add,
    show r + j = P * j from Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hP)]
  exact hh

/- If the linear part has determinant one, some modulus separates the forward orbits of two points:
orbits that meet modulo `m` meet. -/
private theorem Dynamics.separate (M : Dynamics) (ha : det2 M.A = 1) (x y : Deck) :
    ∃ m : ℕ, 0 < m ∧ (M.ReachMod m x y → M.Reach x y) := by
  obtain ⟨m,hm,h⟩ := moving_match M ha (M.jump x) (M.jump y)
  refine ⟨m,hm,fun he => ?_⟩
  obtain ⟨k,hk⟩ := M.reach_mod_one hm he
  have e := M.jump_stable hk
  rw [M.jump_pow] at e
  rcases h k e with ⟨i,hi⟩ | ⟨j,hj⟩
  · exact ⟨i,0,M.jump_inj ((M.jump_pow i x).trans hi)⟩
  · exact ⟨0,j,M.jump_inj ((M.jump_pow j y).trans hj).symm⟩

-- If the linear part has determinant one, every finite set of points has a cut, for each prime `ℓ`.
public theorem separated_cut (ℓ : ℕ) [Fact ℓ.Prime] (M : Dynamics) (S : Finset Deck)
    (ha : det2 M.A = 1) :
    Nonempty (Dynamics.Cut M S ℓ) := by
  classical
  choose m hm he using fun t : S × S => M.separate ha t.1 t.2
  have hf (i : S) : ∃ r : ℕ, reduceDeck (ℓ ^ r) (M.jump i) = 1 → M.τ i = i.val := by
    by_cases h : M.τ i = i.val
    · exact ⟨0, fun _ => h⟩
    by_contra! hn
    apply h
    apply (M.jump_eq _).mp
    exact separate_power (ℓ := ℓ) (fun n => by rw [map_one]; exact (hn n).1)
  choose f hh using hf
  let r := Finset.univ.sup f + 1
  let N := (ℓ : ℕ) ^ r * ∏ t, m t
  have hn : 0 < N :=
    Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _)) (Finset.prod_pos (fun i _ => hm i))
  have hd : ℓ ^ r ∣ N := dvd_mul_right _ _
  refine ⟨N,r,hn,(dvd_pow_self ℓ (show r ≠ 0 by dsimp [r]; omega)).trans hd,hd,?_,?_⟩
  · intro i hi ei
    let z : S := ⟨i,hi⟩
    apply hh z
    have hl : f z ≤ r := (Finset.le_sup (f := f) (Finset.mem_univ z)).trans (Nat.le_succ _)
    rw [← map_one (reduceDeck _)]
    exact reduce_refine (pow_dvd_pow ℓ hl) (by rw [map_one]; exact ei)
  · intro i hi j hj h
    let t : S × S := (⟨i,hi⟩,⟨j,hj⟩)
    have hdiv : m t ∣ N :=
      (Finset.dvd_prod_of_mem m (Finset.mem_univ t)).trans (dvd_mul_left _ _)
    obtain ⟨u,v,e⟩ := h
    exact he t ⟨u,v,reduce_refine hdiv e⟩

end OrbitTest

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures
