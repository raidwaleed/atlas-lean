/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Compressing a Hasse–Schmidt derivation

A family of length $m$ is represented by a sequence of linear maps whose entries are used
only in degrees $0$ through $m$. In degree $en$, the Cauchy product of two sequences reduces
to a sum over $0 \le j \le n$ if the first sequence vanishes off the multiples of $e$.
-/

@[expose] public section

namespace HasseSchmidtCompression

private lemma compress_convolution {A : Type*} [Semiring A] {e : ℕ} (he : 0 < e)
    (n : ℕ) (f g : ℕ → A) (hf : ∀ u ≤ e * n, ¬ e ∣ u → f u = 0) :
    ∑ u ∈ Finset.range (e * n + 1), f u * g (e * n - u) =
      ∑ j ∈ Finset.range (n + 1), f (e * j) * g (e * (n - j)) := by
  symm
  refine Finset.sum_of_injOn (e * ·) (fun _ _ _ _ h => Nat.mul_left_cancel he h) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range_succ_iff.mpr (Nat.mul_le_mul_left e (Finset.mem_range_succ_iff.mp hj))
  · intro u hu hout
    have hle := Finset.mem_range_succ_iff.mp hu
    have hnd : ¬ e ∣ u := by
      rintro ⟨j, rfl⟩
      exact hout ⟨j, Finset.mem_range_succ_iff.mpr (Nat.le_of_mul_le_mul_left hle he), rfl⟩
    rw [hf u hle hnd, zero_mul]
  · intro j _
    rw [Nat.mul_sub_left_distrib]

/-- **Compressing a sequence supported on multiples.** Let $A$ be a commutative algebra over
a commutative ring $k$, and let $e,m \ge 1$. Suppose $D$ is a Hasse–Schmidt derivation of
length $em$ over $k$ and $D_u=0$ for $1 \le u \le em$ whenever $e$ does not divide $u$.
Then $E_j=D_{ej}$ for $0 \le j \le m$ defines a Hasse–Schmidt derivation of length $m$.
Substituting $t^e$ for $t$ in $E$ recovers $D$ through degree $em$. For every ideal $I$ of
$A$ and each $j \le m$, if $D_{ej}$ maps $I$ into itself then so does $E_j$.

The length convention requires $m>0$, although the coefficient identities also hold for
$m=0$. There are no conditions on the maps beyond the respective truncations.

Source: [M. de la Paz Tirado Hernández, *Leaps of modules of integrable derivations in the
sense of Hasse–Schmidt* (arXiv:1901.03580v1, 11 January 2019, §1, Lemma 1.12,
pp. 4–5)][tiradohernandez2020leaps] (not read; unverified), for $e>1$. The case $e=1$ is
derived here. -/
theorem compress_and_expand {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (e m : ℕ) (D : ℕ → A →ₗ[k] A) (he : 0 < e) (_hm : 0 < m)
    (hzero : D 0 = LinearMap.id)
    (hmul : ∀ n ≤ e * m, ∀ a b, D n (a * b) = ∑ i ∈ Finset.range (n + 1), D i a * D (n - i) b)
    (hsupp : ∀ u, 1 ≤ u → u ≤ e * m → ¬ e ∣ u → D u = 0) :
    ∃ E : ℕ → A →ₗ[k] A, (∀ j ≤ m, E j = D (e * j)) ∧ E 0 = LinearMap.id ∧
      (∀ n ≤ m, ∀ a b, E n (a * b) = ∑ i ∈ Finset.range (n + 1), E i a * E (n - i) b) ∧
      (∀ u ≤ e * m, D u = if e ∣ u then E (u / e) else 0) ∧
      ∀ (I : Ideal A) (j : ℕ), j ≤ m → Set.MapsTo (D (e * j)) I I → Set.MapsTo (E j) I I := by
  have hz (u : ℕ) (hu : u ≤ e * m) (h : ¬ e ∣ u) : D u = 0 :=
    hsupp u (Nat.pos_of_ne_zero (by rintro rfl; exact h (Nat.dvd_zero e))) hu h
  refine ⟨fun j => D (e * j), fun _ _ => rfl, by simpa using hzero, ?_, ?_, fun _ _ _ h => h⟩
  · intro n hn a b
    have hle := Nat.mul_le_mul_left e hn
    rw [hmul _ hle]
    refine compress_convolution he n (fun i => D i a) (fun i => D i b) ?_
    intro u hu h
    rw [hz u (hu.trans hle) h, LinearMap.zero_apply]
  · intro u hu
    split
    · rename_i h
      exact congrArg D (Nat.mul_div_cancel' h).symm
    · exact hz u hu ‹¬ e ∣ u›

end HasseSchmidtCompression
