/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.DumontThomasNumerationComplete
import Mathlib.Order.Filter.AtTopBot.Basic

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Words.DumontThomasNumerationComplete

private def dbl : Unit → List Unit := fun _ => [(), ()]

private lemma dbl_iter_len (k : ℕ) (w : List Unit) :
    (morphIterate dbl k w).length = 2 ^ k * w.length := by
  induction k generalizing w with
  | zero => simp [morphIterate_zero]
  | succ k ih =>
    rw [morphIterate_succ_right, ih]
    have hlen : (morphExtend dbl w).length = 2 * w.length := by
      induction w with
      | nil => simp [morphExtend]
      | cons a ws _ => simp [morphExtend, dbl]; omega
    rw [hlen]
    ring

private lemma dbl_iter_eq (k : ℕ) : morphIterate dbl k [()] = List.replicate (2 ^ k) () := by
  apply List.ext_getElem
  · simpa using dbl_iter_len k [()]
  · intro i _ _
    simp

private lemma dbl_growing :
    Filter.Tendsto (fun k => (morphIterate dbl k [()]).length) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨M, fun k hk => ?_⟩
  rw [dbl_iter_eq, List.length_replicate]
  exact hk.trans Nat.lt_two_pow_self.le

private lemma dbl_periodic : IsPeriodicPointWithGrowingSeed dbl (fun _ : ℤ => ()) 1 :=
  ⟨IsSubstitution.of_nonempty_images (a := ()) (fun _ => by simp [dbl]) dbl_growing,
    ⟨⟨le_rfl, fun _ _ _ => by simp, fun _ _ _ => by simp⟩, fun _ hq => hq.1⟩,
    dbl_growing, dbl_growing⟩

/-- Positive test for `dumontThomasRep_quotient_remainder_neg` on the doubling morphism
`() ↦ [(), ()]` with `p = 1, N = 3, k = 2`, `s 1 = ([], ())`, `s 0 = ([()], ())`.
Here `q = 0 - 2 = -2`, `r = 1`, and the quotient representation is `[1, 0]`. -/
example :
    let s : ℕ → List Unit × Unit := fun j => if j = 0 then ([()], ()) else ([], ())
    (morphIterate dbl 1 [()])[1]? = some () ∧
      IsDumontThomasRep dbl (fun _ => ()) 1 (-2) [1, 0] ∧
      IsLetterAdmissibleSequence dbl () s 0 := by
  intro s
  have h := dumontThomasRep_quotient_remainder_neg dbl (fun _ => ()) 1 dbl_periodic 3 2 s
    (by omega) (by decide)
    (by rw [dbl_iter_eq]; decide)
    (by
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        simp [s, dbl]
      · simp [s, dbl])
    (by simp [s, dbl, morphIterate_zero, morphIterate_succ_right, morphExtend])
    (by
      rw [dbl_iter_eq]
      simp [s, List.range_succ, morphIterate_zero, morphIterate_succ_right, morphExtend])
  simpa [s, dbl, morphIterate_zero, dbl_iter_eq] using h

/-- Negative boundary test: dropping `htop` in `dumontThomasRep_quotient_remainder_neg` causes
the conclusion to fail. On `dbl`, `p = 1, N = 2, k = 2`, `s 1 = ([()], ())`, `s 0 = ([], ())`,
every hypothesis except `htop` holds (`N = 2 ≤ 4`, `1 ∣ 2`, `hs`, `hpre`), yet `q = 1 - 2 = -1`
and the stated word `[1, 1]` is NOT a Dumont–Thomas representation of `-1`. -/
example :
    let s : ℕ → List Unit × Unit := fun j => if j = 1 then ([()], ()) else ([], ())
    (2 ≤ 2) ∧ (1 ∣ 2) ∧ (2 ≤ (morphIterate dbl 2 [()]).length) ∧
      IsLetterAdmissibleSequence dbl () s (2 - 1) ∧
      ((List.range ((morphIterate dbl 2 [()]).length - 2)).map
          (fun _ : ℕ => ()) =
        ((List.range 2).reverse.map fun j => morphIterate dbl j (s j).1).flatten) ∧
      ¬ IsDumontThomasRep dbl (fun _ => ()) 1 (-1) [1, 1] := by
  intro s
  refine ⟨le_rfl, by decide, by rw [dbl_iter_eq]; decide, ?_, ?_, ?_⟩
  · refine ⟨fun i hi => ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [s, dbl]
    · simp [s, dbl]
  · rw [dbl_iter_eq]
    simp [s, dbl, List.range_succ, morphIterate_zero, morphIterate_succ_right, morphExtend]
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ | ⟨N, _, _, hN, hneg, _⟩)
    · norm_num at h
    · simp at h
    · simp at h
    · omega

end MathlibExtTest.Combinatorics.Words.DumontThomasNumerationComplete
