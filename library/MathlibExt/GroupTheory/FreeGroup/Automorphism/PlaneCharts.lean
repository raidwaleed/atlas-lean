/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.Automorphism.AffineOrbits
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Finite charts for twisted conjugacy classes in the commutator subgroup

Let `R` be a radial basis for an automorphism `β` of the free group of rank two. For an element `y`
of the commutator subgroup, the basis elements over the classes that the orbits of finitely many
points meet, labelled by their remainders, form a grid whose test functions are seen in finite
quotients of the free group of rank two (`finite_charts`).
-/

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures

open Multiplicative SemidirectProduct
open Group (IsPolynomialMap)
open MathlibExt.GroupTheory.FreeByCyclic.Internal (twist twist_apply)

-- The kernel of the action of the free group of rank two given by two permutations.
@[nolint docBlame]
public abbrev screen {B : Type} (s : Fin 2 → Equiv.Perm B) := (FreeGroup.lift s).ker

-- In a finite quotient of the free group of rank two, the image of `j u` determines `f (erase u)`.
@[expose, nolint docBlame] public def Visible {I : Type} (j : K →* F) (erase : K →* FreeGroup I)
    (f : FreeGroup I → ZMod 5) :=
  ∃ (B : Type) (_ : Finite B) (s : Fin 2 → Equiv.Perm B), ∀ u v,
    QuotientGroup.mk' (screen s) (j u) = QuotientGroup.mk' (screen s) (j v) →
      f (erase u) = f (erase v)

-- Two homomorphisms `erase` and `restore` between the free group on `ℤ²` and a free group on `I`
-- that intertwine the square of the affine permutation of `R` with a permutation `σ` of `I`, with
-- `restore ∘ erase` fixing `R.x` and `y`, together with labels of `I` that form a grid and test
-- functions seen in finite quotients. In `finite_charts`, `erase` deletes the basis elements
-- outside a set of points and `restore` is the inclusion.
@[nolint docBlame]
public structure Charts {β : MulAut F} (R : Radial β) (y : K) where
  /-- The index set of the second free group. -/
  I : Type
  /-- The labels. -/
  X : Type
  /-- The permutation of `I`. -/
  σ : Equiv.Perm I
  /-- The automorphism of the free group on `I` given by `σ`. -/
  α : MulAut (FreeGroup I)
  moves : ∀ i, α (FreeGroup.of i) = FreeGroup.of (σ i)
  /-- The homomorphism to the free group on `I`. -/
  erase : K →* FreeGroup I
  /-- The homomorphism back to the free group on `ℤ²`. -/
  restore : FreeGroup I →* K
  down : ∀ w, erase (FreeGroup.map (R.perm ^ 2 : Equiv.Perm Deck) w) = α (erase w)
  up : ∀ w, restore (α w) = FreeGroup.map (R.perm ^ 2 : Equiv.Perm Deck) (restore w)
  keepX : restore (erase R.x) = R.x
  keepY : restore (erase y) = y
  /-- A subset of `I` that `σ` maps into itself and that contains the letters of the images of
  `R.x` and `y`. -/
  D : Set I
  stable : Set.MapsTo σ D D
  hx : Contains D (erase R.x)
  hy : Contains D (erase y)
  /-- The labels at each level. -/
  q : ℕ → I → X
  /-- The labels form a grid. -/
  grid : Grid q σ 5 D
  /-- The test functions. -/
  V : (FreeGroup I → ZMod 5) → Prop
  visible : ∀ f, V f → Visible R.j erase f
  readout : Readout V q
  shiftClosed : ∀ f, V f → V (f ∘ shift α (erase R.x) (erase y))
  twistClosed : ∀ f, V f → V (fun w => f (twist α w (erase R.x)))
  constants : ∀ r, V (fun _ => r)

section Plane

variable {β : MulAut F}

-- The radial basis lies in the kernel of the abelianization.
public theorem Radial.zero (R : Radial β) (u : K) : pos (R.j u) = 1 :=
  MonoidHom.mem_ker.mp (R.plane ▸ show R.j u ∈ R.j.range from ⟨u, rfl⟩)

-- The radial basis generates the kernel of the abelianization.
public theorem Radial.lift (R : Radial β) {b : F} (h : pos b = 1) : ∃ u, R.j u = b := by
  have h' := MonoidHom.mem_ker.mpr h
  rw [← R.plane] at h'; exact h'

namespace Radial
variable {β : MulAut F} (R : Radial β)

-- The linear part of a power of the affine permutation is the power of its linear part.
public theorem diff_power (i j : Deck) (n : ℕ) :
    (R.perm ^ n) i / (R.perm ^ n) j = (R.A ^ n) (i / j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' R.A, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, MulAut.mul_apply,
      R.affine, R.affine, mul_div_mul_left_eq_div, ← map_div, ih]

-- The action of the square of the affine permutation on the free group with basis `ℤ²`.
@[expose, nolint docBlame] public def turn : K →* K := FreeGroup.map (R.perm ^ 2 : Equiv.Perm Deck)

end Radial

end Plane

section Monitor
variable {G : Type} [Group G] {n k : ℕ} {f : Deck → G}

private theorem row_jump (f : Deck → G) (i j : ℤ) (n : ℕ) :
    ∃ g : G, ∀ t : ℤ, (∀ x, f (point (x+t) j) = f (point x j)) →
      vertical f (point (i + n + t) j) = g * vertical f (point (i+t) j) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨f (point (i+n) j) * g, fun t ht => ?_⟩
    have he : point (i + (n + 1 : ℕ) + t) j = point (i+n+t) j * pos a := by
      rw [pos_a, pnt_mul]; congr 1 <;> omega
    rw [he, vertical_next, ht, hg t ht, mul_assoc]

private theorem vertical_period (hf : ∀ z w, reduceDeck n z = reduceDeck n w → f z = f w)
    (hk : ∀ g : G, g ^ k = 1) (i j : ℤ) :
    vertical f (point (i + n*k) j) = vertical f (point i j) := by
  obtain ⟨g, hg⟩ := row_jump f i j n
  have h (l : ℕ) : vertical f (point (i + n*l) j) = g ^ l * vertical f (point i j) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hh (x : ℤ) : f (point (x + n*l) j) = f (point x j) := by
        apply hf
        apply (reduce_eq _ _ _).mpr
        exact ⟨point l 0, by rw [point_pow, pnt_mul, mul_zero, add_zero]⟩
      rw [show i + (n : ℤ) * ↑(l+1) = i + n + (n : ℤ)*l by push_cast; ring, hg _ hh,
        ih, pow_succ', mul_assoc]
  rw [h k, hk, one_mul]

private theorem row_period (hf : ∀ z w, reduceDeck n z = reduceDeck n w → f z = f w)
    (x y j : ℤ) : vertical f (point x (y + n*j)) = vertical f (point x y) := by
  have e : stepRow f (y + n*j) = stepRow f y := by
    ext z
    · rfl
    · change f (point _ _) * _ = f (point _ _) * _
      congr 1
      apply hf
      exact (reduce_eq _ _ _).mpr ⟨point 0 j, by rw [point_pow, pnt_mul, mul_zero, add_zero]⟩
  change ((stepRow f (y + n*j) ^ x) (0,1)).2 = ((stepRow f y ^ x) (0,1)).2
  rw [e]

private theorem vertical_periodic (hf : ∀ z w, reduceDeck n z = reduceDeck n w → f z = f w)
    (hk : ∀ g : G, g ^ k = 1) (z w : Deck) (he : reduceDeck (n*k) z = reduceDeck (n*k) w) :
    vertical f z = vertical f w := by
  obtain ⟨r, rfl⟩ := (reduce_eq _ _ _).mp he
  let s : ℤ := (n : ℤ) * k
  have h (i j l : ℤ) : vertical f (point (i+s*l) j) = vertical f (point i j) := by
    induction l using Int.induction_on with
    | zero => simp
    | succ l ih =>
      rw [mul_add, mul_one, ← add_assoc]
      exact (vertical_period hf hk _ _).trans ih
    | pred l ih =>
      have e := vertical_period hf hk (i + s * (-(l : ℤ) - 1)) j
      have a : i + s * (-(l : ℤ) - 1) + s = i + s * (-(l : ℤ)) := by ring
      exact (e.symm.trans (congrArg (fun x => vertical f (point x j)) a)).trans ih
  change vertical f (point w.1.toAdd w.2.toAdd * point r.1.toAdd r.2.toAdd ^ (n*k)) = _
  rw [point_pow, pnt_mul, Nat.cast_mul, h, mul_assoc (n : ℤ), row_period hf]
  rfl

/- The scan of a function of period `n` with values in a group of exponent `k` has the period `n *
k`. -/
private theorem scan_periodic (hf : ∀ z w, reduceDeck n z = reduceDeck n w → f z = f w)
    (hk : ∀ g : G, g ^ k = 1) (x : F) (z w : Deck)
    (he : reduceDeck (n*k) z = reduceDeck (n*k) w) : scan f x z = scan f x w := by
  induction x using FreeGroup.induction_on generalizing z w with
  | one => rw [scan_one, scan_one]
  | of i => rw [scan_of, scan_of, weight, weight, vertical_periodic hf hk _ _ he]
  | inv_of i ih =>
    let a := FreeGroup.of i
    have h (u : Deck) : scan f a⁻¹ u = (scan f a (u * (pos a)⁻¹))⁻¹ := by
      simpa using scan_inv f a (u * (pos a)⁻¹)
    rw [h, h]; exact congrArg Inv.inv (ih _ _ (by rw [map_mul, map_mul, he]))
  | mul a b ha hb =>
    rw [scan_mul, scan_mul, ha z w he, hb _ (w * pos a) (by rw [map_mul, map_mul, he])]

end Monitor

/- The action of a group by translations on the functions on it. -/
private def deckShift (C G : Type) [Group C] [Group G] : C →* MulAut (C → G) where
  toFun z := {
    toFun u i := u (i * z)
    invFun u i := u (i * z⁻¹)
    left_inv u := by ext i; simp
    right_inv u := by ext i; simp
    map_mul' _ _ := rfl }
  map_one' := by ext u i; change u (i * 1) = u i; rw [mul_one]
  map_mul' z w := by ext u i; change u (i * (z * w)) = u (i * z * w); rw [mul_assoc]

-- The scan of a periodic function with values in a finite group is determined by a finite quotient.
public theorem scan_quotient {G : Type} [Group G] [Finite G] {f : Deck → G} {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (hf : ∀ z w, reduceDeck n z = reduceDeck n w → f z = f w)
    (he : ∀ g : G, g ^ k = 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (ρ : F →* Q),
      (∀ w, ρ w ^ (n * k * k) = 1) ∧ ∀ u v, ρ u = ρ v → scan f u 1 = scan f v 1 := by
  let : Inhabited G := ⟨1⟩
  let m := n * k
  let : NeZero m := ⟨(Nat.mul_pos hn hk).ne'⟩
  let X := Cells m
  let π := reduceDeck m
  let Q := (X → G) ⋊[deckShift X G] X
  choose L hL using fun w => descend_test π (scan f w) (scan_periodic hf he w)
  let ρ : F →* Q := FreeGroup.lift fun i => ⟨L (FreeGroup.of i), π (pos (FreeGroup.of i))⟩
  have hr (w : F) : (ρ w).right = π (pos w) := by
    have h : rightHom.comp ρ = π.comp pos := by
      apply FreeGroup.ext_hom
      intro i; simp [ρ]
    exact DFunLike.congr_fun h w
  have hl (w : F) (z : Deck) : (ρ w).left (π z) = scan f w z := by
    induction w using FreeGroup.induction_on generalizing z with
    | one => simp [scan_one]
    | of i => simp [ρ, hL]
    | inv_of i ih =>
      let w := FreeGroup.of i
      have h := scan_inv f w (z * (pos w)⁻¹)
      rw [inv_mul_cancel_right] at h
      rw [map_inv, inv_left, hr]
      change ((ρ w).left (π z * (π (pos w))⁻¹))⁻¹ = _
      rw [← map_inv π, ← map_mul π, ih, h]
    | mul u v hu hv =>
      rw [map_mul, mul_left, hr]
      change (ρ u).left (π z) * (ρ v).left (π z * π (pos u)) = _
      rw [← map_mul π, hu, hv, scan_mul]
  have hQ : Finite Q := Finite.of_injective (fun g : Q => (g.left, g.right))
    (fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine ⟨Q, inferInstance, hQ, ρ, ?_, fun u v h => by rw [← hl, ← hl, h]⟩
  intro w
  have hright : (ρ w ^ m).right = 1 := by
    rw [show (ρ w ^ m).right = (ρ w).right ^ m from map_pow rightHom _ _, hr, ← map_pow π]
    exact (reduce_one m _).mpr ⟨_, rfl⟩
  have hpow : ρ w ^ m = inl (ρ w ^ m).left := by
    apply SemidirectProduct.ext
    · rfl
    · exact hright
  rw [pow_mul, hpow, ← map_pow]
  have zero : (ρ w ^ m).left ^ k = 1 := by ext x; exact he _
  rw [zero, map_one]

-- The group of order two.
@[nolint docBlame]
public abbrev Bit := Multiplicative (ZMod 2)

section Screen

variable {β : MulAut F} {U : Set Deck} {m : ℕ}

open scoped Classical in
/- The homomorphism that deletes the generators outside `U`. -/
private noncomputable def erase (U : Set Deck) : K →* FreeGroup U :=
  FreeGroup.lift fun z => if h : z ∈ U then FreeGroup.of ⟨z, h⟩ else 1

/- The inclusion of the free group on `U`. -/
private abbrev restore (U : Set Deck) := FreeGroup.map (Subtype.val : U → Deck)

/- The generators in `U` are kept. -/
private theorem erase_keep {z : Deck} (h : z ∈ U) :
    erase U (FreeGroup.of z) = FreeGroup.of ⟨z, h⟩ := by simp [erase, h]

/- The generators outside `U` are deleted. -/
private theorem erase_drop {z : Deck} (h : z ∉ U) :
    erase U (FreeGroup.of z) = 1 := by simp [erase, h]

private theorem erase_restore (w : FreeGroup U) : erase U (restore U w) = w := by
  have h : (erase U).comp (restore U) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro z
    exact erase_keep z.property
  exact DFunLike.congr_fun h w

/- In a finite quotient of the free group of rank two whose exponent divides `m * ℓ ^ n`, the image
of `R.j u` determines `f (erase U u)`. -/
private def Captured {ℓ : ℕ} (R : Radial β) (m : ℕ) (U : Set Deck) (f : FreeGroup U → ZMod ℓ) :=
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (ρ : F →* Q) (n : ℕ),
    (∀ w, ρ w ^ (m * ℓ ^ n) = 1) ∧ ∀ u v, ρ (R.j u) = ρ (R.j v) → f (erase U u) = f (erase U v)

variable {R : Radial β}

private theorem Captured.visible {f : FreeGroup U → ZMod 5} (h : Captured R m U f) :
    Visible R.j (erase U) f := by
  obtain ⟨Q, _, _, ρ, _, _, he⟩ := h
  let π : F →* Equiv.Perm Q := (MulAction.toPermHom Q Q).comp ρ
  let s (i : Fin 2) := π (FreeGroup.of i)
  have hπ : FreeGroup.lift s = π := by apply FreeGroup.ext_hom; intro i; simp [s]
  refine ⟨Q, inferInstance, s, fun u v huv => he u v ?_⟩
  have e := MonoidHom.mem_ker.mp (QuotientGroup.eq.mp huv)
  rw [hπ, map_mul, map_inv, inv_mul_eq_one] at e
  have h' := congrArg (fun p : Equiv.Perm Q => p 1) e
  change ρ (R.j u) * 1 = ρ (R.j v) * 1 at h'
  simpa using h'

private theorem captured_const {ℓ : ℕ} (R : Radial β) (m : ℕ) (U : Set Deck) (r : ZMod ℓ) :
    Captured R m U (fun _ => r) :=
  ⟨Bit, inferInstance, inferInstance, 1, 0, by simp, fun _ _ _ => rfl⟩

/- Differences of captured functions are captured. -/
private theorem Captured.sub {ℓ : ℕ} {f g : FreeGroup U → ZMod ℓ} (hf : Captured R m U f)
    (hg : Captured R m U g) : Captured R m U (f - g) := by
  obtain ⟨Q, _, _, π, i, hi, he⟩ := hf
  obtain ⟨D, _, _, ρ, j, hj, hd⟩ := hg
  refine ⟨Q × D, inferInstance, inferInstance, π.prod ρ, i+j, ?_, ?_⟩
  · intro w
    apply Prod.ext
    · change π w ^ (m * ℓ ^ (i+j)) = 1
      rw [pow_add, ← mul_assoc, pow_mul, hi, one_pow]
    · change ρ w ^ (m * ℓ ^ (i+j)) = 1
      rw [add_comm, pow_add, ← mul_assoc, pow_mul, hj, one_pow]
  · intro u v h
    rw [Pi.sub_apply, Pi.sub_apply, he _ _ (congrArg Prod.fst h), hd _ _ (congrArg Prod.snd h)]

/- If `erase U` intertwines `R.turn` with `α`, captured functions stay captured after `shift` and
along twisted conjugacy classes. -/
private theorem Captured.both {ℓ : ℕ} {f : FreeGroup U → ZMod ℓ} (hf : Captured R m U f)
    {α : MulAut (FreeGroup U)} (ht : ∀ u, erase U (R.turn u) = α (erase U u))
    (y : K) : Captured R m U (f ∘ shift α (erase U R.x) (erase U y)) ∧
      Captured R m U (fun u => f (twist α u (erase U R.x))) := by
  obtain ⟨Q, _, _, π, n, hn, he⟩ := hf
  let ρ := π.prod (π.comp (β ^ 2 : MulAut F).toMonoidHom)
  have hρ (w : F) : ρ w ^ (m * ℓ ^ n) = 1 := Prod.ext (hn _) (hn _)
  have hpair (u v : K) (h : ρ (R.j u) = ρ (R.j v)) :
      π (R.j u) = π (R.j v) ∧ π (R.j (R.x * R.turn u)) = π (R.j (R.x * R.turn v)) := by
    have e : π ((β ^ 2) (R.j u)) = π ((β ^ 2) (R.j v)) := congrArg Prod.snd h
    rw [R.action, R.action, map_mul R.j _ R.x⁻¹, map_mul R.j _ R.x⁻¹,
      map_mul π, map_mul π, mul_left_inj] at e
    exact ⟨congrArg Prod.fst h, e⟩
  constructor
  · refine ⟨Q × Q, inferInstance, inferInstance, ρ, n, hρ, ?_⟩
    intro u v h
    have e := he (R.x * R.turn u * y⁻¹) (R.x * R.turn v * y⁻¹)
      (by rw [map_mul R.j _ y⁻¹, map_mul R.j _ y⁻¹, map_mul π, map_mul π, (hpair _ _ h).2])
    simpa only [map_mul, map_inv, ht, Function.comp_apply, shift] using e
  · refine ⟨Q × Q, inferInstance, inferInstance, ρ, n, hρ, ?_⟩
    intro u v h
    have e := he (u⁻¹ * (R.x * R.turn u)) (v⁻¹ * (R.x * R.turn v)) (by
      rw [map_mul R.j u⁻¹, map_mul R.j v⁻¹, map_inv R.j, map_inv R.j,
        map_mul π, map_mul π, map_inv π, map_inv π, (hpair _ _ h).1, (hpair _ _ h).2])
    simpa only [map_mul, map_inv, ht, twist_apply, mul_assoc] using e

/- The remainders modulo `m * 5 ^ n`. -/
private abbrev cell := primaryCell 5

end Screen

section PolynomialMonitor

variable {I G : Type} [Group G] {d : ℕ}

/- The maps of degree at most `d` from the free group on `I` to `ℤ / ℓ`. -/
private abbrev TestSpace (ℓ : ℕ) (I : Type) (d : ℕ) :=
  {f : FreeGroup I → ZMod ℓ // IsPolynomialMap d f}

private theorem finite_tests (ℓ : ℕ) [NeZero ℓ] (I : Type) [Finite I] (d : ℕ) :
    Finite (TestSpace ℓ I d) :=
  (MathlibExt.GroupTheory.PolynomialTrace.Internal.finite_setOf_isPolynomialMap
    (ι := I) d (ZMod ℓ)).to_subtype

private theorem test_period {ℓ : ℕ} {f : G → ZMod ℓ} (h : IsPolynomialMap d f) (x y : G) :
    f (x * y ^ (ℓ ^ d : ℕ)) = f x := by
  induction d generalizing f x with
  | zero => exact (congrFun h _).trans (congrFun h x).symm
  | succ d ih =>
    let a := y ^ (ℓ ^ d : ℕ)
    let step := fun z => f (z * a) - f z
    have he (z : G) : step (z * a) = step z := ih (h a) z
    have h' (n : ℕ) : step (x * a ^ n) = step x := by
      induction n with
      | zero => simp
      | succ n hn => rw [pow_succ, ← mul_assoc, he, hn]
    have e (n : ℕ) : f (x * a ^ n) = f x + n • step x := by
      induction n with
      | zero => simp
      | succ n hn =>
        have h₀ := h' n
        rw [sub_eq_iff_eq_add] at h₀
        rw [pow_succ, ← mul_assoc, h₀, hn, succ_nsmul]; abel
    rw [pow_succ ℓ, pow_mul]
    simpa only [nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero] using e ℓ

private theorem test_quotient (ℓ : ℕ) [NeZero ℓ] (I : Type) [Finite I] (d : ℕ) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (π : FreeGroup I →* Q),
      (∀ g : Q, g ^ (ℓ ^ d : ℕ) = 1) ∧
      ∀ f : FreeGroup I → ZMod ℓ, IsPolynomialMap d f → ∀ x y, π x = π y → f x = f y := by
  have : Finite (TestSpace ℓ I d) := finite_tests ℓ I d
  let A : MulAction (FreeGroup I) (TestSpace ℓ I d) := {
    smul := fun w f => ⟨fun x => f.val (x * w), comp_mul_right f.property w⟩
    one_smul f := Subtype.ext (funext fun x => congrArg f.val (mul_one x))
    mul_smul u v f := Subtype.ext (funext fun x => congrArg f.val (mul_assoc x u v).symm) }
  let ρ := MulAction.toPermHom (FreeGroup I) (TestSpace ℓ I d)
  refine ⟨ρ.range, inferInstance, inferInstance, ρ.rangeRestrict, ?_, ?_⟩
  · intro g
    obtain ⟨w, rfl⟩ := ρ.rangeRestrict_surjective g
    apply Subtype.ext
    change ρ w ^ (ℓ ^ d : ℕ) = 1
    rw [← map_pow]
    ext f x
    exact test_period f.property x w
  · intro f hf x y h
    let t : TestSpace ℓ I d := ⟨f, hf⟩
    have he : ρ x = ρ y := congrArg Subtype.val h
    have hh : f (1 * x) = f (1 * y) := congrArg (fun s : Equiv.Perm (TestSpace ℓ I d) =>
      (s t).val 1) he
    simpa using hh

private theorem vertical_map {H : Type} [Group H] (π : G →* H) (f : Deck → G) (z : Deck) :
    π (vertical f z) = vertical (π ∘ f) z := by
  let x := z.1.toAdd
  let y := z.2.toAdd
  have step' (i : ℤ) {T : Type} [Group T] (g : Deck → T) :
      vertical g (point (i + 1) y) = g (point i y) * vertical g (point i y) := by
    simpa only [pos_a, pnt_mul, add_zero] using vertical_next g (point i y)
  change π (vertical f (point x y)) = vertical (π ∘ f) (point x y)
  clear_value x
  induction x using Int.induction_on with
  | zero =>
    simp only [vertical, toAdd_ofAdd, zpow_zero, Equiv.Perm.one_apply, map_one]
  | succ i ih => rw [step', step', map_mul, ih]; rfl
  | pred i ih =>
    have a := step' (-(i : ℤ) - 1) f
    have b := step' (-(i : ℤ) - 1) (π ∘ f)
    rw [sub_add_cancel] at a b
    rw [a, b, map_mul, Function.comp_apply, mul_right_inj] at ih
    exact ih

/- The scan is compatible with homomorphisms. -/
private theorem scan_map {H : Type} [Group H] (π : G →* H) (f : Deck → G) (w : F) (z : Deck) :
    π (scan f w z) = scan (π ∘ f) w z := by
  induction w using FreeGroup.induction_on generalizing z with
  | one => rw [scan_one, scan_one, map_one]
  | of i => rw [scan_of, scan_of, weight, weight]; split <;> simp [vertical_map]
  | inv_of i ih =>
    have hh := scan_inv f (FreeGroup.of i) (z * (pos (FreeGroup.of i))⁻¹)
    have hg := scan_inv (π ∘ f) (FreeGroup.of i) (z * (pos (FreeGroup.of i))⁻¹)
    rw [inv_mul_cancel_right] at hh hg
    rw [hh, hg, map_inv, ih]
  | mul a b ha hb => rw [scan_mul, scan_mul, map_mul, ha, hb]

end PolynomialMonitor

section ChartObservations

variable {β : MulAut F} {R : Radial β} {m : ℕ} {U : Set Deck}

private theorem same_hole {Q : Type} [Group Q] (ρ : F →* Q)
    (hn : ∀ w, ρ w ^ m = 1) {i j : Deck} (he : reduceDeck m i = reduceDeck m j) :
    ∃ w : K, ρ (R.j (FreeGroup.of i)) = ρ (R.j (w * FreeGroup.of j * w⁻¹)) := by
  obtain ⟨r, hr⟩ := (reduce_eq _ _ _).mp he
  obtain ⟨g, hg, hg'⟩ := R.basis i
  obtain ⟨h, hh, hh'⟩ := R.basis j
  let u := g * ((strand r) ^ m)⁻¹ * h⁻¹
  have hv : pos u = 1 := by simp only [u, map_mul, map_inv, map_pow, pos_strand, hg, hh, hr]; group
  obtain ⟨w, hw⟩ := R.lift hv
  have eq : ρ (R.j w) = ρ g * (ρ h)⁻¹ := by rw [hw]; simp [u, hn]
  refine ⟨w, ?_⟩
  rw [map_mul R.j, map_mul R.j, map_inv R.j, hg', hh']
  simp only [map_mul ρ, map_inv ρ, eq]; group

private theorem observe_symbol {ℓ : ℕ} [NeZero ℓ] (hm : 0 < m) {f : FreeGroup U → ZMod ℓ}
    (vf : Captured R m U f) {d : ℕ} (hf : IsPolynomialMap (d + 1) f) :
    ∃ n, ∀ l r : List U, l.length = d → l.map (primaryCell ℓ m U n) = r.map (primaryCell ℓ m U n) →
      symbol f l = symbol f r := by
  classical
  obtain ⟨Q, _, _, ρ, n, hn, he⟩ := vf
  let q := primaryCell ℓ m U n
  let rep (i : U) := (show ∃ z : U, q z = q i from ⟨i,rfl⟩).choose
  have hrep (i : U) : q (rep i) = q i := (show ∃ z : U, q z = q i from ⟨i,rfl⟩).choose_spec
  have hq (x y : U) (h : q x = q y) : rep x = rep y := by
    unfold rep
    congr 1; rw [h]
  choose w hw using fun i : U => same_hole (R := R) ρ hn (i := i.val) (j := (rep i).val)
    ((corner_eq (Nat.mul_pos hm (Nat.pos_of_ne_zero (NeZero.ne _)))).mp (hrep i).symm)
  let θ := FreeGroup.lift (fun i : U => w i * FreeGroup.of (rep i).val * (w i)⁻¹)
  have eq : (ρ.comp R.j).comp (restore U) = (ρ.comp R.j).comp θ := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, restore, FreeGroup.map.of, θ, FreeGroup.lift_apply_of]
    exact hw i
  let π := (erase U).comp θ
  have hπ (i : U) : IsConj (π (FreeGroup.of i)) (FreeGroup.of (rep i)) := by
    apply IsConj.symm
    refine isConj_iff.mpr ⟨erase U (w i), ?_⟩
    rw [show π = _ from rfl, MonoidHom.comp_apply, show θ = _ from rfl,
      FreeGroup.lift_apply_of, map_mul, map_mul, map_inv, erase_keep (rep i).property]
  have eqf : f ∘ π = f := by
    ext a
    have e := he _ _ (show ρ (R.j (restore U a)) = ρ (R.j (θ a)) from DFunLike.congr_fun eq a)
    rw [erase_restore] at e
    exact e.symm
  refine ⟨n, ?_⟩
  intro l r hl hr
  have hd : r.length = d := by simpa [hl] using (congrArg List.length hr).symm
  have h₁ := symbol_pre π rep hπ hf l hl
  have h₂ := symbol_pre π rep hπ hf r hd
  rw [eqf] at h₁ h₂
  rw [h₁, h₂, refine_lists hq hr]

open scoped Classical in
/- The generator of the class modulo `m` of a point of `U`, and `1` for the points outside `U`. -/
private noncomputable def ink (U : Set Deck) (m : ℕ) (i : Deck) : FreeGroup (Cells m) :=
  if i ∈ U then FreeGroup.of (reduceDeck m i) else 1

private theorem scan_factor (R : Radial β) (m : ℕ) (U : Set Deck) :
    let C := decoder (ink U m) R.j R.zero
    ∀ w, C (restore U (erase U w)) = C w := by
  classical
  intro C
  have he : C.comp ((restore U).comp (erase U)) = C := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    by_cases hi : i ∈ U
    · rw [erase_keep hi]; rfl
    rw [erase_drop hi, map_one, map_one]
    obtain ⟨g, hg, he⟩ := R.basis i
    change 1 = scan _ (R.j _) 1
    rw [he, scan_conj, hg]
    simp [ink, hi]
  exact DFunLike.congr_fun he

private theorem chart_written {ℓ : ℕ} [NeZero ℓ] (R : Radial β) (hm : 0 < m) (hs : Saturated U m)
    (n d : ℕ) (f : List Deck → ZMod ℓ) :
    ∃ g, Captured R m U g ∧ IsPolynomialMap (d + 1) g ∧
      ∀ l : List U, l.length = d → symbol g l = f (l.map (primaryCell ℓ m U n)) := by
  classical
  let k := m * ℓ ^ n
  have hk : 0 < k := Nat.mul_pos hm (Nat.pos_of_ne_zero (NeZero.ne _))
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨q, hq⟩ := descend_test (reduceDeck k) (corner k) fun _ _ => (corner_eq hk).mpr
  obtain ⟨p, hp, ht⟩ := realize (fun l => f (l.map q)) d
  let C := decoder (ink U k) R.j R.zero
  let π := C.comp (restore U)
  refine ⟨p ∘ π, ?_, hp.comp π, ?_⟩
  · obtain ⟨Q, _, _, η, hη, hv⟩ := test_quotient ℓ (Cells k) (d + 1)
    have hi (i j : Deck) (he : reduceDeck k i = reduceDeck k j) :
        (η ∘ ink U k) i = (η ∘ ink U k) j := by
      have h := hs i j (reduce_refine (dvd_mul_right m _) he)
      simp only [Function.comp_apply, ink, he, h]
    obtain ⟨D, _, _, ρ, hρ, hu⟩ := scan_quotient hk (Nat.pos_of_ne_zero (NeZero.ne _)) hi hη
    refine ⟨D, inferInstance, inferInstance, ρ, n + (d + 1) + (d + 1), ?_, ?_⟩
    · intro w
      rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]; exact hρ w
    · intro u v he
      have hf (w : K) : π (erase U w) = scan (ink U k) (R.j w) 1 := scan_factor R k U w
      rw [Function.comp_apply, Function.comp_apply, hf, hf]
      apply hv p hp
      rw [scan_map, scan_map]
      exact hu _ _ he
  · intro l hl
    let q' (i : U) := reduceDeck k i.val
    have he (i : U) : IsConj (π (FreeGroup.of i)) (FreeGroup.of (q' i)) := by
      obtain ⟨g, hg, hg'⟩ := R.basis i.val
      change IsConj (scan (ink U k) (R.j (FreeGroup.of i.val)) 1) _
      rw [hg', scan_conj, hg]
      have h : ink U k i.val = FreeGroup.of (q' i) := by simp [ink, i.property, q']
      rw [h]
      exact (isConj_iff.mpr ⟨_, rfl⟩).symm
    rw [symbol_pre π q' he hp l hl, ht _ (by simpa using hl), List.map_map]
    congr 1
    exact List.map_inj_left.mpr fun i _ => hq i.val

/- The top symbols of the captured functions are the functions of the cells. -/
private theorem readout {ℓ : ℕ} [NeZero ℓ] {R : Radial β} (hm : 0 < m) (hU : Saturated U m) :
    Readout (p := ℓ) (Captured R m U) (primaryCell ℓ m U) := by
  exact ⟨captured_const _ _ _ 0, fun hf hg => hf.sub hg, fun _ _ vf hf => observe_symbol hm vf hf,
    chart_written R hm hU⟩

end ChartObservations

section Screen

variable {β : MulAut F}

/- A modulus `m`, a union `U` of classes modulo `m`, the permutation that the square of the affine
map of `R` induces on `U`, and a grid of labels on a subset of `U` that this permutation maps into
itself and that contains the points that `R.x` and `y` involve. -/
private structure Patch (R : Radial β) (y : K) where
  m : ℕ
  pos : 0 < m
  U : Set Deck
  sat : Saturated U m
  σ : Equiv.Perm U
  moves : ∀ i, (σ i).val = (R.perm ^ 2) i.val
  keepX : restore U (erase U R.x) = R.x
  keepY : restore U (erase U y) = y
  D : Set U
  stable : Set.MapsTo σ D D
  hx : Contains D (erase U R.x)
  hy : Contains D (erase U y)
  grid : Grid (cell m U) σ 5 D

/- The square of the affine permutation of a radial basis. -/
private def Radial.dynamics {β : MulAut F} (R : Radial β) : Dynamics where
  τ := R.perm ^ 2
  A := R.A ^ 2
  linear i j := R.diff_power i j 2
  free k hk z he := R.expanding (2 * k) (by omega) _ (by rwa [pow_mul])

namespace Dynamics.Cut
variable {M : Dynamics} {S : Finset Deck} {ℓ : ℕ} (C : Cut M S ℓ)

/- The words in the generators over `S` survive the deletion of the generators outside the zone. -/
private theorem restricted {w : K} (hw : w ∈ (incl S).range) :
    restore C.zone (erase C.zone w) = w ∧ Contains C.live (erase C.zone w) := by
  classical
  let j : S → C.zone := fun i => ⟨i, C.contains _ i.property⟩
  let T := Finset.univ.image j
  have ht : ↑T ⊆ C.live := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i,i.property,0,rfl⟩
  have he : (restore C.zone).comp ((erase C.zone).comp (incl S)) = incl S := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, incl, FreeGroup.map.of,
      erase_keep (C.contains _ i.property)]; rfl
  let l : S → T := fun i => ⟨j i, Finset.mem_image_of_mem j (Finset.mem_univ i)⟩
  have hm : (erase C.zone).comp (incl S) = (incl T).comp (FreeGroup.map l) := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, incl, FreeGroup.map.of, erase_keep (C.contains _ i.property)]
    rfl
  obtain ⟨a, rfl⟩ := hw
  exact ⟨DFunLike.congr_fun he a, T, ht, _, (DFunLike.congr_fun hm a).symm⟩

end Dynamics.Cut

private theorem make_patch {β : MulAut F} (R : Radial β) (y : K) : Nonempty (Patch R y) := by
  classical
  obtain ⟨X,hx⟩ := covered R.x
  obtain ⟨Y,hy⟩ := covered y
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨C⟩ := separated_cut 5 R.dynamics (X ∪ Y) (det_square R.A)
  have ex := C.restricted (range_mono Finset.subset_union_left hx)
  have ey := C.restricted (range_mono Finset.subset_union_right hy)
  exact ⟨C.m,C.pos,C.zone,C.sat,C.perm,fun _ => rfl,ex.1,ey.1,C.live,C.live_stable,
    ex.2,ey.2,C.grid⟩

end Screen

-- Every radial basis has charts for every element.
public theorem finite_charts {β : MulAut F} (R : Radial β) (y : K) : Nonempty (Charts R y) := by
  obtain ⟨P⟩ := make_patch R y
  let α := FreeGroup.freeGroupCongr P.σ
  have up (w : FreeGroup P.U) : restore P.U (α w) = R.turn (restore P.U w) := by
    have h : (restore P.U).comp α.toMonoidHom = R.turn.comp (restore P.U) := by
      apply FreeGroup.ext_hom
      intro i
      exact congrArg FreeGroup.of (P.moves i)
    exact DFunLike.congr_fun h w
  have down (w : K) : erase P.U (R.turn w) = α (erase P.U w) := by
    have h : (erase P.U).comp R.turn = α.toMonoidHom.comp (erase P.U) := by
      apply FreeGroup.ext_hom
      intro i
      change erase P.U (FreeGroup.of ((R.perm ^ 2) i)) = α (erase P.U (FreeGroup.of i))
      by_cases hi : i ∈ P.U
      · rw [← show (P.σ ⟨i, hi⟩).val = (R.perm ^ 2) i from P.moves _,
          erase_keep (P.σ ⟨i, hi⟩).property, erase_keep hi]; rfl
      · have he : (R.perm ^ 2) i ∉ P.U := by
          intro h
          obtain ⟨j, hj⟩ := P.σ.surjective ⟨_, h⟩
          have ee : j.val = i := (R.perm ^ 2).injective
            ((P.moves j).symm.trans (congrArg Subtype.val hj))
          exact hi (ee ▸ j.property)
        rw [erase_drop he, erase_drop hi, map_one]
    exact DFunLike.congr_fun h w
  exact ⟨P.U, Deck, P.σ, α, fun _ => rfl, erase P.U, restore P.U, down, up,
    P.keepX, P.keepY, P.D, P.stable, P.hx, P.hy, cell P.m P.U, P.grid, Captured R P.m P.U,
    fun _ h => h.visible, readout P.pos P.sat, fun _ h => (h.both down y).1,
    fun _ h => (h.both down y).2, captured_const _ _ _⟩

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures
