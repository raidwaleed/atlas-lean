/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.SegmentCoverage

/-!
# Joining the quotient interval and the periodic tail

Write the target as `f n` in the branch with divisor `f`. In the periodic part we
restrict the fourth coordinate to multiples of `f`. In the finite interval both
ordinary trials and these additional multiples can be used, since the masks there
evaluate the full transfer test. The threshold between the two parts is recovered from
the last periodic trial.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

structure BranchData where
  last : ℕ
  trials : ℕ
  multiples : Bool

namespace BranchData

def threshold (D : BranchData) (P : Tail.Part) (A : Extension) (s : ℕ) : ℕ :=
  startAt A ((P.factor * s * D.last : ℕ) : ℤ)

def segment (D : BranchData) (P : Tail.Part) (A : Extension) (s : ℕ) : Segment :=
  let lo := 5000 / P.factor + 1
  let hi := (D.threshold P A s - 1) / P.factor + 1
  ⟨P.factor, lo, hi - lo⟩

def search (D : BranchData) (P : Tail.Part) (s : ℕ) : List ℤ :=
  RangeData.progression s D.trials ++
    if D.multiples then RangeData.progression (P.factor * s) D.last else []

def check (D : BranchData) (P : Tail.Part) (B : LocalBlock) (A : Extension)
    (r : List ℤ) (L s : ℕ) : Bool :=
  let t := D.threshold P A s
  decide (0 < P.factor) &&
    P.check B A r L t (RangeData.progression s (D.last + 1)) &&
    (decide (t ≤ 5001) || (D.segment P A s).check P B A L (D.search P s))

theorem index {D : BranchData} {P : Tail.Part} {A : Extension} {s m : ℕ}
    (hf : 0 < P.factor) (hp : P.fits m) (hm : 5000 < m) (ht : m < D.threshold P A s) :
    ∃ j < (D.segment P A s).width, (D.segment P A s).value j = m := by
  obtain ⟨n, hn⟩ := hp.1
  rw [hn] at hm ht ⊢
  have hlow : 5000 / P.factor < n := by
    rw [Nat.div_lt_iff_lt_mul hf, mul_comm]
    exact hm
  have hhigh : n ≤ (D.threshold P A s - 1) / P.factor := by
    rw [Nat.le_div_iff_mul_le hf, mul_comm]
    omega
  refine ⟨n - (5000 / P.factor + 1), ?_, ?_⟩
  · simp only [segment]
    omega
  · simp only [segment, Segment.value, Nat.add_sub_of_le (show 5000 / P.factor + 1 ≤ n from hlow)]

theorem sound {D : BranchData} {P : Tail.Part} {B : LocalBlock} {A : Extension}
    {r : List ℤ} {L s m : ℕ} (hb : B.valid) (ha : A.T = B.keys.stage.T)
    (hr : r ∈ B.keys.stage.rules) (h : D.check P B A r L s = true)
    (hp : P.fits m) (hm : 5000 < m) (hs : Squarefree m) : Extension.covered B.keys.stage A m := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hf, htail⟩, hmid⟩ := h
  rcases lt_or_ge m (D.threshold P A s) with ht | ht
  · have hseg := hmid.resolve_left (by omega)
    obtain ⟨j, hj, he⟩ := index hf hp hm ht
    rw [← he] at hp hs ⊢
    exact Segment.check_sound hb ha hf hseg hj hp hs
  · exact Tail.Part.check_sound hb ha hr hp ht hs htail

end BranchData

end NumberTheory.QuadraticForms.Internal.Sieve
