/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# FLOW SHOP `F3|p_ij=1;chains|ΣU_i` belongs to NP

The verifier takes three columns of start times, one per machine. It checks the column lengths,
distinct starts on each machine, and the order of operations within and between jobs. It checks
that the input arcs have distinct sources and distinct targets in range. Strictly increasing
start times along the arcs rule out cycles. The verifier counts late jobs by comparing each
last-machine completion time with the corresponding due date.

For a well-formed instance with a feasible schedule meeting the late-job limit, ranking the
occupied start times gives another such schedule with all starts at most three times the job
count. Its three columns give an accepted witness of encoded length at most `5n(6n + 1) + 2`,
where `n` is the length of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Certificate := List ℕ × List ℕ × List ℕ

private def verify (z : F3UnitChainsLateJobsInstance × Certificate) : Bool :=
  let d := z.1.1
  let E := z.1.2.1
  let A := z.2.1
  let B := z.2.2.1
  let C := z.2.2.2
  decide (A.length = d.length ∧ B.length = d.length ∧ C.length = d.length ∧
    A.Nodup ∧ B.Nodup ∧ C.Nodup ∧ (E.map Prod.fst).Nodup ∧ (E.map Prod.snd).Nodup ∧
    (∀ i ∈ List.range d.length, A.getD i 0 < B.getD i 0 ∧ B.getD i 0 < C.getD i 0) ∧
    (∀ e ∈ E, e.1 < d.length ∧ e.2 < d.length ∧ C.getD e.1 0 < A.getD e.2 0) ∧
    ((List.range d.length).filter fun i => decide (d.getD i 0 < C.getD i 0 + 1)).length ≤ z.1.2.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [Bool.decide_and, ← List.dedup_eq_self, List.decide_forall_mem]
  fun_prop

private theorem late_count (d C : List ℕ) :
    ((List.range d.length).filter fun i => decide (d.getD i 0 < C.getD i 0 + 1)).length =
      (Finset.univ.filter fun i : Fin d.length => d.get i < C.getD i 0 + 1).card := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  simp only [Function.comp_apply, decide_eq_true_eq, List.getD_eq_getElem d 0 (Fin.isLt _),
    List.get_eq_getElem]

private theorem sound {d : List ℕ} {E : List (ℕ × ℕ)} {K : ℕ} {A B C : List ℕ}
    (h : verify ((d, E, K), (A, B, C)) = true) :
    WellFormed (d, E, K) ∧ F3UnitChainsLateJobsFeasible (d, E, K) := by
  simp only [verify, decide_eq_true_eq, List.mem_range, late_count] at h
  obtain ⟨la, lb, lc, ha, hb, hc, hu, hv, ho, he, hl⟩ := h
  have inc (i j : ℕ) (hij : (i, j) ∈ E) : A.getD i 0 < A.getD j 0 := by
    obtain ⟨hi, _, hlt⟩ := he (i, j) hij
    exact lt_trans (lt_trans (ho i hi).1 (ho i hi).2) hlt
  constructor
  · refine ⟨hu.of_map _, fun e hmem => ⟨(he e hmem).1, (he e hmem).2.1⟩,
      fun _ hx _ hy => List.inj_on_of_nodup_map hu hx hy,
      fun _ hx _ hy => List.inj_on_of_nodup_map hv hx hy, fun i cycle => ?_⟩
    have path {x y : ℕ} (hp : Relation.TransGen (fun i j => (i, j) ∈ E) x y) :
        A.getD x 0 < A.getD y 0 := by
      induction hp with
      | single h => exact inc _ _ h
      | tail _ h ih => exact lt_trans ih (inc _ _ h)
    exact lt_irrefl _ (path cycle)
  · let S (i : Fin d.length) : Fin 3 → ℕ := ![A.getD i 0, B.getD i 0, C.getD i 0]
    have inj (xs : List ℕ) (hn : xs.Nodup) (hx : xs.length = d.length) :
        Function.Injective (fun i : Fin d.length => xs.getD i 0) := by
      rw [← hx]
      simpa only [List.getD_eq_getElem xs 0 (Fin.isLt _)] using
        List.nodup_iff_injective_getElem.mp hn
    have uniq (k : Fin 3) : Function.Injective (fun i => S i k) := by
      fin_cases k
      · exact inj A ha la
      · exact inj B hb lb
      · exact inj C hc lc
    refine ⟨S, ⟨fun i => ho i i.isLt, ?_, fun i j hij => (he (i, j) hij).2.2⟩, hl⟩
    intro k i j hij
    exact lt_or_gt_of_ne (show S i k ≠ S j k from fun h => hij (uniq k h))

/-- Compress starts by counting the occupied times strictly below each one. -/
private theorem compact_schedule {d : List ℕ} {E : List (ℕ × ℕ)} {K : ℕ}
    (h : F3UnitChainsLateJobsFeasible (d, E, K)) :
    ∃ S : Fin d.length → Fin 3 → ℕ, IsSchedule d.length E S ∧
      (Finset.univ.filter fun j => d.get j < S j 2 + 1).card ≤ K ∧
      ∀ i k, S i k ≤ d.length * 3 := by
  obtain ⟨S, ⟨ho, hm, he⟩, hl⟩ := h
  let times := Finset.univ.image fun p : Fin d.length × Fin 3 => S p.1 p.2
  let rank (t : ℕ) := (times.filter (· < t)).card
  have strict {i j : Fin d.length} {k l : Fin 3} (hlt : S i k < S j l) :
      rank (S i k) < rank (S j l) := by
    apply Finset.card_lt_card
    constructor
    · intro t ht
      obtain ⟨ht, h⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht, lt_trans h hlt⟩
    · intro hsub
      have hi : S i k ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ (i, k))
      exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hi, hlt⟩))).2
  have early (t : ℕ) : rank t ≤ t := by
    refine (Finset.card_le_card (t := Finset.range t) fun a ha => ?_).trans_eq (Finset.card_range t)
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  refine ⟨fun i k => rank (S i k), ⟨fun i => ⟨strict (ho i).1, strict (ho i).2⟩,
    fun k i j hij => (hm k i j hij).imp strict strict, fun i j hij => strict (he i j hij)⟩,
    le_trans (Finset.card_le_card ?_) hl, fun i k => ?_⟩
  · intro i hi
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, lt_of_lt_of_le hi' (Nat.succ_le_succ (early _))⟩
  · refine (Finset.card_filter_le times _).trans (Finset.card_image_le.trans ?_)
    simp

private theorem column_get {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

private theorem complete {d : List ℕ} {E : List (ℕ × ℕ)} {K : ℕ}
    (hw : WellFormed (d, E, K)) (hf : F3UnitChainsLateJobsFeasible (d, E, K)) :
    let n := (bitEncode (d, E, K)).length
    ∃ w, verify ((d, E, K), w) = true ∧ (bitEncode w).length ≤ 5 * (n * (6 * n + 1)) + 2 := by
  intro n
  obtain ⟨S, ⟨ho, hm, he⟩, hl, ht⟩ := compact_schedule hf
  obtain ⟨hn, hr, hu, hv, _⟩ := hw
  let col (k : Fin 3) := List.ofFn fun i => S i k
  have hcol (k) : (col k).length = d.length := List.length_ofFn
  have distinct (k) : (col k).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j hij
    by_contra hne
    have h := hm k i j hne
    change S i k = S j k at hij
    omega
  refine ⟨(col 0, col 1, col 2), ?_, ?_⟩
  · simp only [verify, decide_eq_true_eq, List.mem_range, late_count]
    refine ⟨hcol 0, hcol 1, hcol 2, distinct 0, distinct 1, distinct 2, hn.map_on hu,
      hn.map_on hv, ?_, ?_, ?_⟩
    · intro i hi
      simp only [col, column_get _ i hi]
      exact ho ⟨i, hi⟩
    · rintro ⟨i, j⟩ hij
      obtain ⟨hi, hj⟩ := hr (i, j) hij
      simp only [col, column_get _ i hi, column_get _ j hj]
      exact ⟨hi, hj, he ⟨i, hi⟩ ⟨j, hj⟩ hij⟩
    · simpa only [col, column_get _ _ (Fin.isLt _), Fin.eta] using hl
  · have hd : d.length ≤ n :=
      (PolyRaw.length_le_encode_list d).trans (PolyRaw.length_encode_fst_le (d, E, K))
    have bound (k) : (bitEncode (col k)).length ≤ n * (6 * n + 1) := by
      rw [show 6 * n = 2 * (3 * n) by omega]
      refine (PolyRaw.length_encode_list_le _ (3 * n) ?_).trans
        (Nat.mul_le_mul_right _ ((hcol k).trans_le hd))
      intro t h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
      have := ht i k
      exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    simp only [PolyRaw.length_encode_prod]
    have := bound 0
    have := bound 1
    have := bound 2
    omega

/-- **FLOW SHOP `F3|p_ij=1;chains|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem f3UnitChainsLateJobs_mem_NP :
    f3UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_list polyCanonical_nat
  have dn := polyDecodable_list polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ce polyCanonical_nat))
    (polyDecodable_prod dn (polyDecodable_prod de polyDecodable_nat))
    (polyCanonical_prod cn (polyCanonical_prod cn cn))
    (polyDecodable_prod dn (polyDecodable_prod dn dn))
    (P := fun i => WellFormed i ∧ F3UnitChainsLateJobsFeasible i) ?_ polyVerify
    (fun _ _ => sound)
    (Polynomial.C 5 * (Polynomial.X * (Polynomial.C 6 * Polynomial.X + 1)) + Polynomial.C 2) ?_
  · intro x
    cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x <;>
      simp [f3UnitChainsLateJobsDec, hx]
  · rintro ⟨d, E, K⟩ ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs
