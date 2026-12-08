/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double-remainder identity for negative residues

This file proves the negative-residue double-remainder lemma of Prunescu and Shunia (Lemma 7(i)):
if $C \mid A$, $B \equiv a \pmod C$ with $a < 0$, and $|a| \cdot (\lfloor A/B \rfloor \bmod C) < C$,
then $(A \bmod B) \bmod C = |a| \cdot (\lfloor A/B \rfloor \bmod C)$.

## References

* M. Prunescu and J. M. Shunia, *On Modular Representations of C-Recursive Integer Sequences*,
  Journal of Integer Sequences 28 (2025), Article 25.5.3, Lemma 7(i).
-/

namespace MetaMathlibExt

@[expose] public section

/--
**Remainder of a remainder, negative residue case.** Let $a$, $A$, $B$ and $C$ be integers with
$A > 0$, $B > 0$ and $C \ge 2$ such that $C$ divides $A$, $B$ does not divide $A$, $a < 0$ and
$B \equiv a \pmod C$. Write $\lfloor A/B \rfloor$ for the floor of $A/B$ and $X \bmod M$ for the
remainder of $X$ modulo $M$ in $\{0, 1, \dots, M - 1\}$. If
$|a| \cdot (\lfloor A/B \rfloor \bmod C) < C$, then
$(A \bmod B) \bmod C = |a| \cdot (\lfloor A/B \rfloor \bmod C)$.

Source: M. Prunescu and J. M. Shunia, *On Modular Representations of C-Recursive Integer Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.3, Lemma 7(i).
-/
public theorem emod_emod_eq_abs_mul_ediv_emod_of_neg
    (a A B C : ℤ)
    (hA : 0 < A) (hB : 0 < B) (hC : 2 ≤ C)
    (hCA : C ∣ A) (hBA : ¬ B ∣ A)
    (hcongr : B % C = a % C) (ha : a < 0)
    (hbound : |a| * ((A / B) % C) < C) :
    (A % B) % C = |a| * ((A / B) % C) := by
  have _ : 0 < A ∧ 0 < B ∧ ¬ B ∣ A := ⟨hA, hB, hBA⟩
  have hC0 : C ≠ 0 := by omega
  have hdiv : A % B = A - B * (A / B) := by linarith [Int.mul_ediv_add_emod A B]
  have habs : |a| = -a := abs_of_neg ha
  have hBa : C ∣ B - a :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hcongr)
  have hq : A / B - (A / B) % C = C * ((A / B) / C) := by
    linarith [Int.mul_ediv_add_emod (A / B) C]
  have hdvd : C ∣ A % B - |a| * ((A / B) % C) := by
    have hEq : A % B - |a| * ((A / B) % C) =
        A - (B - a) * (A / B) - a * (A / B - (A / B) % C) := by
      rw [hdiv, habs]; ring
    rw [hEq, hq]
    exact (hCA.sub (dvd_mul_of_dvd_left hBa _)).sub
      (dvd_mul_of_dvd_right (dvd_mul_right C _) _)
  have hmod : (A % B) % C = (|a| * ((A / B) % C)) % C :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  have hnonneg : 0 ≤ |a| * ((A / B) % C) :=
    mul_nonneg (abs_nonneg a) (Int.emod_nonneg (A / B) hC0)
  rw [hmod, Int.emod_eq_of_lt hnonneg hbound]

end

end MetaMathlibExt
