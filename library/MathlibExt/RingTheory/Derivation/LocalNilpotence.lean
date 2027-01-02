/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Find
import MathlibExt.RingTheory.Derivation.IteratedLeibniz

/-!
# Constants and locally nilpotent derivations

Local nilpotence means that each element is killed by a positive iterate. The exponent may
depend on the element. We use ordinary iterates, not divided powers.
-/

@[expose] public section

namespace Derivation

section Constants

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M]

/-- The constants of an `R`-derivation from a commutative `R`-algebra to a semimodule
form an `R`-subalgebra. Here `R` is a commutative semiring, and the target need not be
additively cancellative.

Source: [The Mathlib Community, *Mathlib* (definitions of Derivation and
Subalgebra)][mathlib-v4-36-0]. -/
def constants (D : Derivation R A M) : Subalgebra R A where
  carrier := {x | D x = 0}
  algebraMap_mem' := D.map_algebraMap
  add_mem' {x y} (hx : D x = 0) (hy : D y = 0) := by
    change D (x + y) = 0
    rw [map_add, hx, hy, add_zero]
  mul_mem' {x y} (hx : D x = 0) (hy : D y = 0) := by
    change D (x * y) = 0
    rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

/-- Membership in the constants subalgebra means that the derivation vanishes at the element. -/
@[simp] theorem mem_constants (D : Derivation R A M) {x : A} : x ∈ D.constants ↔ D x = 0 :=
  Iff.rfl

end Constants

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B]
  {D : Derivation R B B} {x y : B}

private theorem iterate_zero_of_le {m n : ℕ} (h : m ≤ n) (hx : D^[m] x = 0) :
    D^[n] x = 0 := by
  rw [← Nat.sub_add_cancel h, Function.iterate_add_apply, hx, iterate_map_zero]

-- Only the pair (i,j) can contribute at order i+j.
private theorem iterate_mul_top {i j : ℕ} (hx : D^[i + 1] x = 0) (hy : D^[j + 1] y = 0) :
    D^[i + j] (x * y) = (i + j).choose i • (D^[i] x * D^[j] y) := by
  rw [D.iterate_mul]
  refine Finset.sum_eq_single_of_mem (i, j) (Finset.mem_antidiagonal.mpr rfl) ?_
  rintro ⟨p, q⟩ hpq hne
  have hsum : p + q = i + j := Finset.mem_antidiagonal.mp hpq
  by_cases hp : i < p
  · simp [iterate_zero_of_le hp hx]
  have hq : j < q := by
    by_contra h
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  simp [iterate_zero_of_le hq hy]

private theorem last_nonzero (hx : x ≠ 0) (hk : ∃ n : ℕ, D^[n] x = 0) :
    ∃ i : ℕ, D^[i] x ≠ 0 ∧ D^[i + 1] x = 0 := by
  classical
  have h := Nat.find_spec hk
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hk ≠ 0 from fun h0 =>
    hx (by simpa [h0] using h))
  rw [hi] at h
  exact ⟨i, Nat.find_min hk (by omega), h⟩

private theorem factors [IsDomain B] [CharZero B] (hnil : ∀ a, ∃ n : ℕ, D^[n] a = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : D (x * y) = 0) : D x = 0 ∧ D y = 0 := by
  obtain ⟨i, hi, hi'⟩ := last_nonzero hx (hnil x)
  obtain ⟨j, hj, hj'⟩ := last_nonzero hy (hnil y)
  have hn : D^[i + j] (x * y) ≠ 0 := by
    rw [iterate_mul_top hi' hj', nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne')
      (mul_ne_zero hi hj)
  have h : ¬ 1 ≤ i + j := fun h => hn (iterate_zero_of_le (m := 1) h hxy)
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp (show i + j = 0 by omega)
  exact ⟨hi', hj'⟩

private theorem generator_test (D : Derivation R B B) {ι : Type*} [Finite ι] (b : ι → B)
    (hb : Algebra.adjoin R (Set.range b) = ⊤) :
    (∀ x, ∃ n : ℕ, 0 < n ∧ D^[n] x = 0) ↔ ∃ n : ℕ, 0 < n ∧ ∀ i, D^[n] (b i) = 0 := by
  constructor
  · intro h
    choose m hm using fun i => h (b i)
    obtain ⟨n, hn⟩ := Finite.exists_le m
    exact ⟨n + 1, Nat.succ_pos _, fun i =>
      iterate_zero_of_le (Nat.le_succ_of_le (hn i)) (hm i).2⟩
  · rintro ⟨n, hn, he⟩ x
    have hx : x ∈ Algebra.adjoin R (Set.range b) := by simp [hb]
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact ⟨n, hn, he i⟩
    | algebraMap r => exact ⟨1, zero_lt_one, D.map_algebraMap r⟩
    | add x y _ _ hx hy =>
      obtain ⟨i, hi, hxi⟩ := hx
      obtain ⟨j, _, hyj⟩ := hy
      refine ⟨max i j, hi.trans_le (le_max_left _ _), ?_⟩
      rw [iterate_map_add, iterate_zero_of_le (le_max_left i j) hxi,
        iterate_zero_of_le (le_max_right i j) hyj, add_zero]
    | mul x y _ _ hx hy =>
      obtain ⟨i, hi, hxi⟩ := hx
      obtain ⟨j, _, hyj⟩ := hy
      refine ⟨i + j, Nat.add_pos_left hi _, ?_⟩
      rw [iterate_mul_top (iterate_zero_of_le (Nat.le_succ i) hxi)
        (iterate_zero_of_le (Nat.le_succ j) hyj), hxi, zero_mul, smul_zero]

/-- On a nonzero commutative algebra over a field of any characteristic, a derivation is
locally nilpotent iff some positive iterate kills every member of a given finite generating
family. The test also works for the zero ring, so `_hA` is not needed in the proof.

Source: [H. Derksen, *Locally Nilpotent Derivations* (24 July 2014, opening convention on
p. 1 and §2, Lemma 2.5 and its proof, p. 3)][derksen2014locally] (not read; unverified).

Source: [N. Dasgupta and S. Gaifullin, *On locally nilpotent derivations of polynomial
algebra in three variables* (arXiv:2306.00510v1, 2023, §1, p. 1, elementwise definition in
characteristic zero only)][dasgupta2023locallyv1] (not read; unverified). -/
theorem locallyNilpotent_iff_on_generators {k A : Type*} [Field k] [CommRing A]
    [_hA : Nontrivial A] [Algebra k A] (D : Derivation k A A) {ι : Type*} [Finite ι] (b : ι → A)
    (hb : Algebra.adjoin k (Set.range b) = ⊤) :
    (∀ x, ∃ n : ℕ, 0 < n ∧ D^[n] x = 0) ↔ ∃ n : ℕ, 0 < n ∧ ∀ i, D^[n] (b i) = 0 :=
  generator_test D b hb

/-- In a characteristic-zero integral domain, both factors of a nonzero constant of a
nonzero locally nilpotent derivation are constants. The conclusion also holds for the zero
derivation, so the proof does not use `_hD`.

Source: [D. Daigle, *Locally nilpotent derivations and the structure of rings*
(arXiv:1806.10742v1, 2018, §1.1(i), p. 2)][daigle2018locallyv1] (not read; unverified).

Source: [N. Dasgupta and S. Gaifullin, *On locally nilpotent derivations of polynomial
algebra in three variables* (arXiv:2306.00510v1, 2023, §2, p. 5, paragraph after the degree
identities for affine domains)][dasgupta2023locallyv1] (not read; unverified).

Source: [H. Derksen, *Locally Nilpotent Derivations* (24 July 2014, §3, Lemma 3.2 and
proof, p. 5, degree argument over a field of characteristic
zero)][derksen2014locally] (not read; unverified). -/
theorem factors_mem_constants [IsDomain B] [CharZero B] (D : Derivation ℤ B B) (_hD : D ≠ 0)
    (hnil : ∀ a, ∃ n : ℕ, 0 < n ∧ D^[n] a = 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y ∈ D.constants) : x ∈ D.constants ∧ y ∈ D.constants :=
  factors (D := D) (fun a => (hnil a).imp fun _ h => h.2) hx hy hxy

/-- A slice of a locally nilpotent derivation is an element with derivative one. This
includes ordinary derivations on characteristic-zero domains and relative derivations on
nonzero algebras over characteristic-zero fields.

Source: [N. Dasgupta and S. Gaifullin, *On locally nilpotent derivations of polynomial
algebra in three variables* (arXiv:2306.00510v1, 2023, §2, Definition 2.4, p. 5, for a
characteristic-zero field algebra)][dasgupta2023locallyv1] (not read; unverified).

Source: [H. Derksen, *Locally Nilpotent Derivations* (24 July 2014, §4, Definitions 4.1
and 4.7, pp. 5–6)][derksen2014locally] (not read; unverified). -/
def IsSlice (D : Derivation R B B) (s : B) : Prop :=
  (∀ x, ∃ n : ℕ, 0 < n ∧ D^[n] x = 0) ∧ D s = 1

/-- A local slice of a locally nilpotent derivation has nonzero first derivative and zero
second derivative. As for `IsSlice`, the definition works for both ordinary and relative
derivations.

Source: [N. Dasgupta and S. Gaifullin, *On locally nilpotent derivations of polynomial
algebra in three variables* (arXiv:2306.00510v1, 2023, §2, Definition 2.4, p. 5, for a
characteristic-zero field algebra)][dasgupta2023locallyv1] (not read; unverified).

Source: [D. Daigle, *Locally nilpotent derivations and the structure of rings*
(arXiv:1806.10742v1, 2018, §1.1(ii)–(iii), p. 2, for local slices in a characteristic-zero
domain)][daigle2018locallyv1] (not read; unverified).

Source: [H. Derksen, *Locally Nilpotent Derivations* (24 July 2014, §4, Definitions 4.1
and 4.7, pp. 5–6, the latter called a pre-slice)][derksen2014locally] (not read; unverified). -/
def IsLocalSlice (D : Derivation R B B) (r : B) : Prop :=
  (∀ x, ∃ n : ℕ, 0 < n ∧ D^[n] x = 0) ∧ D r ≠ 0 ∧ D (D r) = 0

/-- For a locally nilpotent derivation, a local slice is exactly an element whose derivative
is a nonzero member of the constants subalgebra. -/
theorem isLocalSlice_iff (hnil : ∀ a, ∃ n : ℕ, 0 < n ∧ D^[n] a = 0) :
    D.IsLocalSlice x ↔ D x ∈ D.constants ∧ D x ≠ 0 := by
  rw [IsLocalSlice, and_iff_right hnil, mem_constants, and_comm]

end Derivation
