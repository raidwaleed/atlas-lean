/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Irreducible.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Logic.Equiv.Prod

/-!
# Extending multiplication to permutations

On the bottom level of `(M × M) × ℕ` we want to multiply the first coordinate by `a`.
The other levels let us fill the missing image, compatibly with the units on both sides of `a`.
-/

noncomputable section

namespace WordSeries.RigidMonoid

open Equiv

variable {M : Type*} [Monoid M]

private abbrev Space (M : Type*) := (M × M) × ℕ

/-- A unit acts by left multiplication on the first coordinate and fixes the others. -/
private def act : Mˣ →* Perm (Space M) where
  toFun u := prodCongr (prodCongr u.mulLeft (Equiv.refl _)) (Equiv.refl _)
  map_one' := by ext ⟨⟨x, y⟩, n⟩ <;> simp [Units.mulLeft]
  map_mul' u v := by ext ⟨⟨x, y⟩, n⟩ <;> simp [Units.mulLeft, mul_assoc]

/-- The product of a group with itself acts on a monoid through a homomorphism `φ` to it: `(u, v)`
sends `x` to `φ u * x * φ v⁻¹`. -/
private abbrev sides {G N : Type*} [Group G] [Monoid N] (φ : G →* N) : MulAction (G × G) N where
  smul p x := φ p.1 * x * φ p.2⁻¹
  one_smul x := show φ 1 * x * φ 1⁻¹ = x by simp
  mul_smul p q x := show φ (p.1 * q.1) * x * φ (p.2 * q.2)⁻¹ =
    φ p.1 * (φ q.1 * x * φ q.2⁻¹) * φ p.2⁻¹ by simp [mul_assoc]

/-- Let a group act on `X` and `Y`, and let `P` be a relation preserved by the diagonal action. If
every `x` is related to some `y` fixed by the stabilizer of `x`, then some equivariant map relates
every point to its image. -/
private lemma equivariant {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (P : X → Y → Prop) (hP : ∀ (g : G) x y, P x y → P (g • x) (g • y))
    (h : ∀ x, ∃ y, P x y ∧ ∀ g : G, g • x = x → g • y = y) :
    ∃ f : X → Y, (∀ x, P x (f x)) ∧ ∀ (g : G) x, f (g • x) = g • f x := by
  let q (x : X) : X := (Quotient.mk (MulAction.orbitRel G X) x).out
  choose t ht using show ∀ x, ∃ t : G, t • x = q x from
    fun x => Quotient.mk_out (s := MulAction.orbitRel G X) x
  choose y hy hs using h
  refine ⟨fun x => (t x)⁻¹ • y (q x), fun x => ?_, fun g x => ?_⟩
  · simpa only [← ht, inv_smul_smul] using hP (t x)⁻¹ _ _ (hy (q x))
  · have e : q (g • x) = q x := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
    simp only [e]
    rw [eq_comm, eq_inv_smul_iff, ← mul_smul, ← mul_smul]
    exact hs _ _ (by rw [mul_smul, mul_smul, ← ht x, inv_smul_smul, ht, ht, e])

-- Choose a coordinate in each orbit of a free action by units.
private lemma coordinate [IsRightCancelMul M] {H : Type*} [Group H] (f : H →* Mˣ)
    (hf : Function.Injective f) :
    ∃ t : M → H, ∀ g x, t (↑(f g) * x) = g * t x := by
  let := MulAction.compHom M f
  obtain ⟨t, -, ht⟩ := equivariant (G := H) (Y := H) (fun (_ : M) _ => True) (fun _ _ _ => id)
    fun x => ⟨1, trivial, fun g hg => by
      rw [(map_eq_one_iff f hf).1 (Units.ext (mul_eq_right.1 hg)), one_smul]⟩
  exact ⟨t, ht⟩

-- Two shears, with a swap between them, intertwine the actions on the spare levels.
private lemma intertwine [IsLeftCancelMul M] [IsRightCancelMul M] (a : M) :
    ∃ e : Perm (M × M), ∀ (u v : Mˣ), ↑u * a = a * ↑v → ∀ x y,
      e (↑v * x, y) = (↑u * (e (x, y)).1, (e (x, y)).2) := by
  let := sides (Units.coeHom M)
  let H := MulAction.stabilizer (Mˣ × Mˣ) a
  let l : H →* Mˣ := (MonoidHom.fst _ _).comp H.subtype
  let r : H →* Mˣ := (MonoidHom.snd _ _).comp H.subtype
  have e (p : H) : ↑(l p) * a = a * ↑(r p) := (Units.mul_inv_eq_iff_eq_mul _).1 p.2
  obtain ⟨t, ht⟩ := coordinate r fun p q h => Subtype.ext
    (Prod.ext (Units.ext (mul_right_cancel ((e p).trans (h ▸ (e q).symm)))) h)
  obtain ⟨s, hs⟩ := coordinate l fun p q h => Subtype.ext
    (Prod.ext h (Units.ext (mul_left_cancel ((e p).symm.trans (h ▸ e q)))))
  refine ⟨(prodCongrRight fun x => (l (t x)).mulLeft).trans <|
    (prodComm M M).trans (prodCongrRight fun y => (r (s y))⁻¹.mulLeft), ?_⟩
  intro u v huv x y
  let p : H := ⟨(u, v), (Units.mul_inv_eq_iff_eq_mul _).2 huv⟩
  change (↑(l (t (↑(r p) * x))) * y,
    ↑(r (s (↑(l (t (↑(r p) * x))) * y)))⁻¹ * (↑(r p) * x)) =
    (↑(l p) * (↑(l (t x)) * y), ↑(r (s (↑(l (t x)) * y)))⁻¹ * x)
  rw [ht, map_mul, Units.val_mul, mul_assoc, hs, map_mul, mul_inv_rev, Units.val_mul,
    mul_assoc, Units.inv_mul_cancel_left]

private def shift (a : M) : Space M → Space M
  | ((x, y), 0) => ((a * x, y), 0)
  | ((x, y), n + 1) => by
    classical
    exact ((x, y), if a ∣ x then n + 1 else n)

private lemma bijective_shift [IsLeftCancelMul M] (a : M) : Function.Bijective (shift a) := by
  classical
  constructor
  · rintro ⟨⟨x, y⟩, _ | n⟩ ⟨⟨z, w⟩, _ | m⟩ h <;>
      grind [shift, mul_left_cancel, dvd_mul_right]
  · rintro ⟨⟨x, y⟩, n⟩
    by_cases h : a ∣ x
    · cases n with
      | zero => obtain ⟨z, rfl⟩ := h; exact ⟨((z, y), 0), rfl⟩
      | succ n => exact ⟨((x, y), n + 1), by simp [shift, h]⟩
    · exact ⟨((x, y), n + 1), by simp [shift, h]⟩

private lemma extend [IsLeftCancelMul M] [IsRightCancelMul M] (a : M) :
    ∃ f : Perm (Space M), (∀ x, f ((x, 1), 0) = ((a * x, 1), 0)) ∧
      ∀ (u v : Mˣ), ↑u * a = a * ↑v → act u * f = f * act v := by
  classical
  obtain ⟨e, he⟩ := intertwine a
  let spare : Perm (Space M) := (prodComm _ _).trans <|
    (prodCongrRight (fun n => if n = 0 then Equiv.refl _ else e)).trans (prodComm _ _)
  refine ⟨spare.trans (Equiv.ofBijective _ (bijective_shift a)), fun x => rfl, ?_⟩
  intro u v huv
  have h (z : M) : a ∣ ↑u * z ↔ a ∣ z := by
    rw [← Units.mul_right_dvd (u := v), ← huv]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, mul_left_cancel (hm.trans (mul_assoc ..))⟩, mul_dvd_mul_left _⟩
  apply Perm.ext
  rintro ⟨⟨x, y⟩, _ | n⟩
  · change ((↑u * (a * x), y), 0) = ((a * (↑v * x), y), 0)
    rw [← mul_assoc, huv, mul_assoc]
  · change ((↑u * (e (x, y)).1, (e (x, y)).2), if a ∣ (e (x, y)).1 then n + 1 else n) =
      shift a (e (↑v * x, y), n + 1)
    rw [he u v huv, shift, h]

private lemma extensions [IsLeftCancelMul M] [IsRightCancelMul M] :
    ∃ f : M → Perm (Space M), (∀ a x, f a ((x, 1), 0) = ((a * x, 1), 0)) ∧
      ∀ (a : M) (u v : Mˣ), f (↑u * a * ↑v) = act u * f a * act v := by
  let := sides (Units.coeHom M)
  let := sides (act (M := M))
  obtain ⟨f, hf, he⟩ := equivariant (G := Mˣ × Mˣ)
    (fun a (p : Perm (Space M)) => ∀ x, p ((x, 1), 0) = ((a * x, 1), 0))
    (fun p a f h x => by
      change act p.1 (f ((↑p.2⁻¹ * x, 1), 0)) = ((↑p.1 * a * ↑p.2⁻¹ * x, 1), 0)
      rw [h, mul_assoc, mul_assoc]
      rfl)
    fun a => (extend a).imp fun f h => ⟨h.1, fun p hp => by
      change act p.1 * f * act p.2⁻¹ = f
      rw [h.2 _ _ ((Units.mul_inv_eq_iff_eq_mul _).1 hp), map_inv, mul_inv_cancel_right]⟩
  exact ⟨f, hf, fun a u v => (by simpa only [inv_inv] using! he (u, v⁻¹) a)⟩

-- The value of a factorization into atoms, allowing a final unit.
private inductive Value (f : M → Perm (Space M)) : M → Perm (Space M) → Prop
  | unit (u : Mˣ) : Value f u (act u)
  | step {a b : M} {p : Perm (Space M)} (ha : Irreducible a) (h : Value f b p) :
      Value f (a * b) (f a * p)

variable {f : M → Perm (Space M)}
  (hf : ∀ (a : M) (u v : Mˣ), f (↑u * a * ↑v) = act u * f a * act v)

include hf in
private lemma left_unit (u : Mˣ) {a : M} {p : Perm (Space M)} (h : Value f a p) :
    Value f (↑u * a) (act u * p) := by
  cases h with
  | unit v => rw [← map_mul]; exact .unit (u * v)
  | @step x y p hx hy =>
    have e := hf x u 1
    simp only [Units.val_one, map_one, mul_one] at e
    rw [← mul_assoc, ← mul_assoc, ← e]
    exact .step ((irreducible_units_mul _).2 hx) hy

include hf in
private lemma combine {a b : M} {p q : Perm (Space M)} (h : Value f a p) (k : Value f b q) :
    Value f (a * b) (p * q) := by
  induction h with
  | unit u => exact left_unit hf u k
  | step hx _ ih => rw [mul_assoc, mul_assoc]; exact .step hx ih

variable (ord : M → ℕ) (hm : ∀ a b, ord (a * b) = ord a + ord b)
  (hu : ∀ a, ord a = 0 ↔ IsUnit a)
  (hd : ∀ a b c d, a * b = c * d → ord a ≤ ord c → ∃ e, a * e = c)

include hf hm hu in
private lemma value_exists (a : M) : ∃ p, Value f a p := by
  induction a using WellFounded.induction (measure ord).wf with
  | h a ih =>
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      exact ⟨_, .unit u⟩
    rcases irreducible_or_factor ha with h | ⟨x, y, hx, hy, rfl⟩
    · simpa only [Units.val_one, mul_one] using
        (show ∃ p, Value f (a * ↑(1 : Mˣ)) p from ⟨_, .step h (.unit 1)⟩)
    have h₁ := mt (hu x).mp hx
    have h₂ := mt (hu y).mp hy
    obtain ⟨p, hp⟩ := ih x (show ord x < ord (x * y) by rw [hm]; omega)
    obtain ⟨q, hq⟩ := ih y (show ord y < ord (x * y) by rw [hm]; omega)
    exact ⟨_, combine hf hp hq⟩

include hd in
private lemma compare_atoms {a b c d : M} (ha : Irreducible a) (hc : Irreducible c)
    (h : a * b = c * d) : ∃ u : Mˣ, a * ↑u = c := by
  rcases le_total (ord a) (ord c) with le | le
  · obtain ⟨e, he⟩ := hd _ _ _ _ h le
    exact ha.associated_of_dvd hc ⟨e, he.symm⟩
  · obtain ⟨e, he⟩ := hd _ _ _ _ h.symm le
    exact (hc.associated_of_dvd ha ⟨e, he.symm⟩).symm

include hf hd in
private lemma unique [IsLeftCancelMul M] {a : M} {p q : Perm (Space M)} (h : Value f a p)
    (k : Value f a q) : p = q := by
  have bad (u : Mˣ) {x y : M} (hx : Irreducible x) (e : ↑u = x * y) : False :=
    hx.not_isUnit (isUnit_of_mul_isUnit_left (e ▸ u.isUnit))
  suffices ∀ {b q}, Value f b q → a = b → p = q from this k rfl
  clear k
  induction h with
  | unit u =>
    rintro b q h e
    cases h with
    | unit v => rw [Units.ext e]
    | step hx => exact (bad u hx e).elim
  | @step x y p hx _ ih =>
    rintro b q h e
    cases h with
    | unit v => exact (bad v hx e.symm).elim
    | @step z w q hz hw =>
      obtain ⟨u, rfl⟩ := compare_atoms ord hd hx hz e
      rw [mul_assoc] at e
      have eq := ih (left_unit hf u hw) (mul_left_cancel e)
      have ez := hf x 1 u
      simp only [map_one, Units.val_one, one_mul] at ez
      rw [ez, mul_assoc, eq]

/-- A cancellative monoid with additive natural order, zero exactly on the units, embeds in a
permutation group if left factors of a common product are comparable in order of divisibility. -/
public theorem embeds [IsLeftCancelMul M] [IsRightCancelMul M]
    (ord : M → ℕ) (hm : ∀ a b, ord (a * b) = ord a + ord b)
    (hu : ∀ a, ord a = 0 ↔ IsUnit a)
    (hd : ∀ a b c d, a * b = c * d → ord a ≤ ord c → ∃ e, a * e = c) :
    ∃ g : M →* Perm ((M × M) × ℕ), Function.Injective g := by
  obtain ⟨f, hbot, hf⟩ := extensions (M := M)
  choose g hg using value_exists hf ord hm hu
  have h1 : g 1 = 1 := (unique hf ord hd (hg 1) (.unit 1)).trans (map_one act)
  have hmul (x y) : g (x * y) = g x * g y :=
    unique hf ord hd (hg _) (combine hf (hg _) (hg _))
  have bottom {a : M} {p} (h : Value f a p) : p ((1, 1), 0) = ((a, 1), 0) := by
    induction h with
    | unit u => change ((↑u * (1 : M), 1), 0) = _; rw [mul_one]
    | step _ _ ih => rw [Perm.mul_apply, ih, hbot]
  refine ⟨⟨⟨g, h1⟩, hmul⟩, fun x y e => ?_⟩
  change g x = g y at e
  have h := bottom (hg x)
  rw [e, bottom (hg y)] at h
  exact (Prod.mk.inj (Prod.mk.inj h).1).1.symm

end WordSeries.RigidMonoid
