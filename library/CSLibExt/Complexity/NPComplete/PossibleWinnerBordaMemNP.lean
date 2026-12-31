/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PossibleWinnerBordaDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# POSSIBLE WINNER for Borda belongs to NP

`possibleWinnerBorda_mem_NP` states that the decision problem POSSIBLE WINNER for Borda
(`possibleWinnerBordaDec`) belongs to NP. A certificate lists one ranking of the alternatives for
each voter.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

/-! ### Points and raw polynomial-time tests

The declarations of this section are public, without pages, for reuse in
`CSLibExt.Complexity.NPComplete.PossibleWinnerBordaHardness`. -/

-- The points a ranking gives an alternative count the alternatives ranked below it.
public theorem points_eq_card {C l : List ℕ} (hC : C.Nodup) (h : l.Perm C) {a : ℕ} (ha : a ∈ C) :
    C.length - 1 - l.idxOf a = {b ∈ C.toFinset | l.idxOf a < l.idxOf b}.card := by
  have ha' : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr (h.mem_iff.mpr ha)
  have himg : {b ∈ C.toFinset | l.idxOf a < l.idxOf b}.image l.idxOf =
      Finset.Ioo (l.idxOf a) l.length := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset, Finset.mem_Ioo]
    constructor
    · rintro ⟨b, ⟨hb, hab⟩, rfl⟩
      exact ⟨hab, List.idxOf_lt_length_iff.mpr (h.mem_iff.mpr hb)⟩
    · rintro ⟨hai, hi⟩
      have hn : l.idxOf l[i] = i := (h.nodup_iff.mpr hC).idxOf_getElem i hi
      exact ⟨l[i], ⟨h.mem_iff.mp (List.getElem_mem hi), by rwa [hn]⟩, hn⟩
  rw [← Finset.card_image_of_injOn (f := l.idxOf), himg, Nat.card_Ioo, h.length_eq]
  · omega
  · intro b hb b' _ hbb
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    exact (List.idxOf_inj (h.mem_iff.mpr (List.mem_toFinset.mp hb'))).mp hbb

section Tests

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

public theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := hf.decide_lt hg

public theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := hf.decide_eq hg

public theorem polyFilter {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).filter (p a) :=
  hh.filter_comp hp

public theorem polyAny {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).any (p a) :=
  hh.any_comp hp

end Tests

/-! ### The certificate check -/

private abbrev Ballots := List (List ℕ)

-- The pairs `o` name alternatives of `C` and form a strict partial order.
private def orderOK (C : List ℕ) (o : List (ℕ × ℕ)) : Bool :=
  o.all fun q => decide (q.1 ∈ C) && decide (q.2 ∈ C) && !decide (q.1 = q.2) &&
    o.all fun r => !decide (q.2 = r.1) || decide ((q.1, r.2) ∈ o)

-- The instance is well formed.
private def instanceOK (i : PossibleWinnerBordaInstance) : Bool :=
  decide (i.1.dedup = i.1) && decide (i.2.2 ∈ i.1) && i.2.1.all (orderOK i.1)

-- `p` lists every alternative of `C` once, for `C` without repetition.
private def isRanking (C p : List ℕ) : Bool :=
  decide (p.length = C.length) && C.all fun a => decide (a ∈ p)

-- The points of `a`, summed over the rankings in `P`.
private def score (C : List ℕ) (P : Ballots) (a : ℕ) : ℕ :=
  (P.map fun p => C.length - 1 - p.idxOf a).sum

-- The instance is well formed, there is one ranking for each voter, which respects the voter's
-- pairs, and every alternative other than the one that is to win has fewer points than it.
private def check (x : PossibleWinnerBordaInstance × Ballots) : Bool :=
  instanceOK x.1 && (decide (x.2.length = x.1.2.1.length) && (x.2.all (isRanking x.1.1) &&
    ((x.1.2.1.zip x.2).all (fun y => y.1.all fun q => decide (y.2.idxOf q.1 < y.2.idxOf q.2)) &&
      x.1.1.all fun a => decide (a = x.1.2.2) ||
        decide (score x.1.1 x.2 a < score x.1.1 x.2 x.1.2.2))))

attribute [local fun_prop] PolyRaw.listSum PolyRaw.zip in
private theorem polyCheck : PolyRaw check := by
  unfold check instanceOK orderOK isRanking score
  fun_prop

/-! ### Correctness of the check -/

private theorem orderOK_iff {C : List ℕ} {o : List (ℕ × ℕ)} : orderOK C o = true ↔
    (∀ q ∈ o, q.1 ∈ C ∧ q.2 ∈ C) ∧ (∀ a, (a, a) ∉ o) ∧
      ∀ a b c, (a, b) ∈ o → (b, c) ∈ o → (a, c) ∈ o := by
  simp only [orderOK, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or]
  constructor
  · exact fun h => ⟨fun q hq => (h q hq).1.1, fun a ha => (h _ ha).1.2 rfl,
      fun a b c hab hbc => (h _ hab).2 _ hbc rfl⟩
  · rintro ⟨h₁, h₂, h₃⟩ ⟨a, b⟩ hab
    refine ⟨⟨h₁ _ hab, ?_⟩, ?_⟩
    · intro h
      obtain rfl : a = b := h
      exact h₂ a hab
    · rintro ⟨_, c⟩ hbc rfl
      exact h₃ a b c hab hbc

private theorem instanceOK_iff {i : PossibleWinnerBordaInstance} :
    instanceOK i = true ↔ WellFormed i := by
  simp only [instanceOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, orderOK_iff,
    WellFormed, List.dedup_eq_self, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ⟨fun o ho => (h o ho).1, fun v => ?_⟩,
    fun h o ho => ⟨h.1 o ho, ?_⟩⟩)
  · obtain ⟨-, h₁, h₂⟩ := h _ (List.get_mem i.2.1 v)
    exact { irrefl := h₁, trans := h₂ }
  · obtain ⟨v, rfl⟩ := List.mem_iff_get.mp ho
    have := h.2 v
    exact ⟨irrefl_of (Pref i v), fun _ _ _ => trans_of (Pref i v)⟩

private theorem isRanking_iff {C p : List ℕ} (hC : C.Nodup) : isRanking C p = true ↔ p.Perm C := by
  simp only [isRanking, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨fun h => ((hC.subperm h.2).perm_of_length_le h.1.le).symm,
    fun h => ⟨h.length_eq, fun a ha => h.mem_iff.mpr ha⟩⟩

private theorem check_iff {i : PossibleWinnerBordaInstance} {P : Ballots} :
    check (i, P) = true ↔ WellFormed i ∧ P.length = i.2.1.length ∧ (∀ p ∈ P, p.Perm i.1) ∧
      (∀ y ∈ i.2.1.zip P, ∀ q ∈ y.1, y.2.idxOf q.1 < y.2.idxOf q.2) ∧
      ∀ a ∈ i.1, a ≠ i.2.2 → score i.1 P a < score i.1 P i.2.2 := by
  simp only [check, Bool.and_eq_true, instanceOK_iff, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, or_iff_not_imp_left]
  exact and_congr_right fun hw => and_congr_right fun _ => and_congr_left fun _ =>
    forall₂_congr fun p _ => isRanking_iff hw.1

private theorem sound {i : PossibleWinnerBordaInstance} {P : Ballots} (h : check (i, P) = true) :
    WellFormed i ∧ PossibleWinnerBordaFeasible i := by
  obtain ⟨hw, hl, hP, hv, hwin⟩ := check_iff.mp h
  have hlt (v : Voter i) : v.val < P.length := v.isLt.trans_eq hl.symm
  have hs (a : ℕ) : bordaScore i (fun v => P[v.val]'(hlt v)) a = score i.1 P a := by
    rw [bordaScore, score, ← Fin.sum_univ_fun_getElem]
    exact Fintype.sum_equiv (finCongr hl.symm) _ _ fun _ => rfl
  refine ⟨hw, fun v => P[v.val]'(hlt v), fun v => hP _ (List.getElem_mem _), fun v a b hab => ?_,
    fun a ha hac => ?_⟩
  · refine hv (i.2.1[v.val], P[v.val]'(hlt v)) ?_ (a, b) hab
    rw [← List.getElem_zip (h := by simp [hl])]
    exact List.getElem_mem _
  · rw [hs, hs]
    exact hwin a ha hac

private theorem complete {i : PossibleWinnerBordaInstance} (hw : WellFormed i)
    (h : PossibleWinnerBordaFeasible i) : ∃ P : Ballots, check (i, P) = true := by
  obtain ⟨P, hP, hv, hwin⟩ := h
  have hs (a : ℕ) : score i.1 (List.ofFn P) a = bordaScore i P a := by
    rw [score, List.map_ofFn, List.sum_ofFn]
    rfl
  refine ⟨List.ofFn P, check_iff.mpr ⟨hw, List.length_ofFn, fun p hp => ?_, fun y hy q hq => ?_,
    fun a ha hac => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    exact hP v
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj' : j < i.2.1.length := by simp at hj; omega
    rw [List.getElem_zip] at hq ⊢
    simp only [List.getElem_ofFn] at hq ⊢
    exact hv ⟨j, hj'⟩ q.1 q.2 hq
  · rw [hs, hs]
    exact hwin a ha hac

private theorem length_ballots_le {i : PossibleWinnerBordaInstance} {P : Ballots}
    (h : check (i, P) = true) :
    (bitEncode P).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨-, hl, hP, -⟩ := check_iff.mp h
  refine (PolyRaw.length_encode_list_le P _ fun p hp => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · rw [PolyRaw.encode_list, (((hP p hp).map bitEncode).map delimit).flatten.length_eq,
      ← PolyRaw.encode_list]
    exact PolyRaw.length_encode_fst_le i
  · rw [hl]
    exact (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le _).trans (PolyRaw.length_encode_snd_le i))

/-- **POSSIBLE WINNER for Borda belongs to NP.** The decision problem `possibleWinnerBordaDec`
belongs to `MetaMathlibExt.ComplexityTheory.NP`: a yes-instance has a certificate of polynomially
bounded length, which lists one ranking of the alternatives for each voter and is checked in
polynomial time. This is derived here. -/
public theorem possibleWinnerBorda_mem_NP :
    possibleWinnerBordaDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  have c := polyCanonical_nat
  have d := FrameLoop.polyDecodable_nat
  have cs := polyCanonical_list c
  have ds := FrameLoop.polyDecodable_list d
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PossibleWinnerBordaFeasible i)
    (polyCanonical_prod cs (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod c c))) c))
    (FrameLoop.polyDecodable_prod ds (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod d d))) d))
    (polyCanonical_list cs) (FrameLoop.polyDecodable_list ds) (fun x => ?_) polyCheck
    (fun _ _ => sound) (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, h⟩ => ?_
  · cases h : bitDecode (α := PossibleWinnerBordaInstance) x <;> simp [possibleWinnerBordaDec, h]
  · obtain ⟨P, hP⟩ := complete hw h
    exact ⟨P, hP, by simpa using length_ballots_le hP⟩

end MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda
