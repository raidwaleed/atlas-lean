/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.LeftoverHashLemma
public import CSLibExt.Crypto.RandomnessExtraction.LeftoverHash
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Cslib.Crypto.LeftoverHash

open Cslib.Algorithms.Lean.UniversalHashing
open Cslib.Security.QuantitativeInformationFlow
open scoped Cslib.Probability.PMF

/-- A strong `(k, ε)`-extractor retains its independent uniform seed: for every source
of min-entropy at least `k`, the joint seed and output law has statistical distance at most
`ε` from uniform. Fixed-length `r`-bit strings are encoded by `Fin (2 ^ r)`, and uniform
on the seed-output product encodes uniform on `d + m` bits. The min-entropy condition
is expressed equivalently as vulnerability at most `2 ^ (-k)`.

Source: S. Vadhan, *Pseudorandomness* (2012), Chapter 6, Definitions 6.13 and 6.16. -/
def IsStrongExtractor {n d m : ℕ}
    (Ext : Fin (2 ^ n) → Fin (2 ^ d) → Fin (2 ^ m)) (k ε : ℝ) : Prop :=
  ∀ X : PMF (Fin (2 ^ n)), vulnerability X ≤ (2 : ℝ) ^ (-k) →
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d))).bind fun s =>
        X.map fun x => (s, Ext x s))
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d) × Fin (2 ^ m))) ≤ ε

/-- **Leftover hash lemma as a strong extractor.** A 2-universal family indexed by all
`d`-bit seeds, hashing `n` bits to `m` bits, gives the strong `(k, ε)`-extractor
`Ext x s = h s x` whenever `ε > 0` and `m ≤ k - 2 log₂(1 / ε)`. Pairwise-independent
families are included, since 2-universality is the weaker sufficient hypothesis.
The natural-number output length supplies `0 ≤ m`; all encoded bitstring spaces are
finite and nonempty, including length zero.

Source: S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer
Science 7(1–3) (2012), Chapter 6, Definitions 6.13 and 6.16 and Theorem 6.18,
https://people.seas.harvard.edu/~salil/pseudorandomness/extractors.pdf. -/
theorem leftoverHash_isStrongExtractor (n d m : ℕ)
    (h : Fin (2 ^ d) → Fin (2 ^ n) → Fin (2 ^ m)) (k ε : ℝ)
    (hu : IsUniversalOn Finset.univ h) (hε : 0 < ε)
    (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 (1 / ε)) :
    IsStrongExtractor (fun x s => h s x) k ε := by
  intro X hX
  classical
  let e : Fin (2 ^ d) × (Fin 1 → Fin (2 ^ m)) ≃ Fin (2 ^ d) × Fin (2 ^ m) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Fin (2 ^ m)))
  have hν : ∀ s : Fin 1 → Fin (2 ^ n),
      (X.map fun x (_ : Fin 1) => x) s = ∏ i : Fin 1, X (s i) := by
    intro s
    rw [Fin.prod_univ_one, PMF.map_apply, tsum_eq_single (s 0)]
    · rw [ite_eq_left (funext fun i => by rw [Subsingleton.elim i 0])]
    · intro x hx
      exact ite_eq_right fun hs => hx (congrFun hs 0).symm
  have hH : Cslib.Crypto.BoundedUniversalHashing.IsBoundedUniversal h
      ((1 + 0) / Fintype.card (Fin (2 ^ m))) := by
    simpa [Fintype.card_fin] using isBoundedUniversal_of_isUniversalOn hu
  have hL := leftoverHash h 0 ((2 : ℝ) ^ (-k)) hH (fun _ : Fin 1 => X) (fun _ => hX) _ hν
  have hP : ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d))).bind fun s =>
        X.map fun x => (s, (fun x s => h s x) x s)) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d))).bind fun s =>
        (X.map fun x (_ : Fin 1) => x).map fun t => (s, fun i => h s (t i))).map e := by
    rw [PMF.map_bind]
    congr 1
    funext s
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hP, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  refine (Cslib.Probability.PMF.dist_map_le _ _ e).trans (hL.trans ?_)
  have hcard : (Fintype.card (Fin (2 ^ m)) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hlog : (2 : ℝ) ^ (-(2 * Real.logb 2 (1 / ε))) = ε ^ 2 := by
    rw [show -(2 * Real.logb 2 (1 / ε)) = Real.logb 2 (1 / ε) * (-2) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_two]
    field_simp
  have hexp : (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-k) ≤ ε ^ 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← hlog]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsq : Real.sqrt ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-k) + 0) ≤ ε := by
    rw [add_zero]
    calc Real.sqrt ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-k)) ≤ Real.sqrt (ε ^ 2) :=
          Real.sqrt_le_sqrt hexp
      _ = ε := Real.sqrt_sq hε.le
  rw [hcard, Nat.cast_one]
  linarith

end Cslib.Crypto.LeftoverHash
