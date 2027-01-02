/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Single-machine weighted completion with rejection belongs to NP

The witness supplies indices for the verification loops, acceptance flags, start times and
prefix costs in input order. Closure under successor up to the job count forces coverage even
when indices repeat. Each step checks the increase in the prefix cost by binary arithmetic;
there is no loop up to the numerical budget. A pairwise check excludes overlaps.

Zero weights mean that the budget need not bound start times. Cap each start by the total
processing time of earlier accepted jobs to obtain a witness of quadratic bit length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejection

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := SingleMachineWeightedCompletionWithRejectionInstance
private abbrev Witness := List ℕ × List ℕ × List ℕ × List ℕ

private def chosen (w : Witness) (j : ℕ) : Bool := decide (0 < w.2.1.getD j 0)

private def start (w : Witness) (j : ℕ) : ℕ := w.2.2.1.getD j 0

private def budget (w : Witness) (j : ℕ) : ℕ := w.2.2.2.getD j 0

private def entry (i : Instance) (j : ℕ) := i.1.getD j (0, 0, 0)

private def finish (i : Instance) (w : Witness) (j : ℕ) := start w j + (entry i j).1

private def charge (i : Instance) (w : Witness) (j : ℕ) :=
  if chosen w j then (entry i j).2.1 * finish i w j else (entry i j).2.2

private def apart (i : Instance) (w : Witness) (j k : ℕ) : Bool :=
  decide (j = k) || !chosen w j || !chosen w k ||
    decide (finish i w j ≤ start w k) || decide (finish i w k ≤ start w j)

private def covered (i : Instance) (w : Witness) (j : ℕ) : Bool :=
  !decide (j < i.1.length) || decide (j ∈ w.1)

private def verify (p : Instance × Witness) : Bool :=
  let (i, w) := p
  covered i w 0 && w.1.all fun j =>
    decide (j < i.1.length) && covered i w (j + 1) && decide (0 < (entry i j).1) &&
    decide (budget w j + charge i w j ≤ budget w (j + 1)) &&
    decide (budget w (j + 1) ≤ i.2) && w.1.all (apart i w j)

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify covered budget charge apart chosen finish entry start
  fun_prop

variable {i : Instance} {w : Witness}

private theorem verify_iff : verify (i, w) ↔ (0 < i.1.length → 0 ∈ w.1) ∧
    ∀ j ∈ w.1, j < i.1.length ∧ (j + 1 < i.1.length → j + 1 ∈ w.1) ∧
      0 < (entry i j).1 ∧ budget w j + charge i w j ≤ budget w (j + 1) ∧
      budget w (j + 1) ≤ i.2 ∧ ∀ k ∈ w.1, apart i w j k := by
  simp only [verify, covered, Bool.and_eq_true, List.all_eq_true, and_assoc, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, imp_iff_not_or]

private def cost (i : Instance) (S : Finset (Job i)) (σ : Job i → ℕ) (j : Job i) : ℕ :=
  if j ∈ S then weight i j * (σ j + processingTime i j) else penalty i j

private theorem sum_cost (S : Finset (Job i)) (σ : Job i → ℕ) :
    ∑ j, cost i S σ j = ∑ j ∈ S, weight i j * (σ j + processingTime i j) +
      ∑ j ∈ Sᶜ, penalty i j := by
  rw [← Finset.sum_add_sum_compl S]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ite_eq_left hj)
    (Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_compl.mp hj))

variable {S : Finset (Job i)} {σ : Job i → ℕ}

private theorem charge_eq (j : Job i) (hs : chosen w j ↔ j ∈ S) (ht : start w j = σ j) :
    charge i w j = cost i S σ j := by
  simp only [charge, finish, hs, ht, entry, List.getD_eq_get, cost, processingTime, weight, penalty]

private theorem apart_iff (hs : ∀ j : Job i, chosen w j ↔ j ∈ S)
    (ht : ∀ j : Job i, start w j = σ j) (j k : Job i) :
    apart i w j k ↔ (j ≠ k → j ∈ S → k ∈ S →
      σ j + processingTime i j ≤ σ k ∨ σ k + processingTime i k ≤ σ j) := by
  simp only [apart, finish, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, hs, ht, entry, List.getD_eq_get, processingTime, Fin.val_inj]
  tauto

private def spent (S : Finset (Job i)) (σ : Job i → ℕ) (n : ℕ) : ℕ :=
  ∑ j : Job i with j.val < n, cost i S σ j

private theorem spent_next (S : Finset (Job i)) (σ : Job i → ℕ) (j : Job i) :
    spent S σ (j.val + 1) = spent S σ j + cost i S σ j := by
  have h : Finset.univ.filter (fun k : Job i => k.val < j.val + 1) =
      insert j (Finset.univ.filter fun k : Job i => k.val < j.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold spent
  rw [h, Finset.sum_insert (by simp), add_comm]

private theorem sound (hv : verify (i, w)) :
    WellFormed i ∧ SingleMachineWeightedCompletionWithRejectionFeasible i := by
  obtain ⟨hzero, hr⟩ := verify_iff.mp hv
  have hmem (j : ℕ) (hj : j < i.1.length) : j ∈ w.1 := by
    induction j with
    | zero => exact hzero hj
    | succ j ih => exact (hr j (ih (by omega))).2.1 hj
  let S := Finset.univ.filter fun j : Job i => chosen w j
  let σ := fun j : Job i => start w j
  have hs (j : Job i) : chosen w j ↔ j ∈ S := by simp [S]
  have ht (j : Job i) : start w j = σ j := rfl
  have hpos (j : Job i) : 0 < processingTime i j := by
    simpa only [entry, List.getD_eq_get, processingTime] using (hr _ (hmem _ j.isLt)).2.2.1
  have sep (a b : Fin S.card) (hne : a ≠ b) :=
    let j := S.orderEmbOfFin rfl a
    let k := S.orderEmbOfFin rfl b
    (apart_iff hs ht j k).mp ((hr _ (hmem _ j.isLt)).2.2.2.2.2 _ (hmem _ k.isLt))
      (fun he => hne ((S.orderEmbOfFin rfl).injective he)) (S.orderEmbOfFin_mem rfl a)
      (S.orderEmbOfFin_mem rfl b)
  refine ⟨?_, S, σ, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact hpos j
  · intro a b he
    dsimp only at he
    by_contra hne
    have := sep a b hne
    have := hpos (S.orderEmbOfFin rfl a)
    have := hpos (S.orderEmbOfFin rfl b)
    omega
  · intro a b hlt
    dsimp only at hlt ⊢
    have := sep b a (by rintro rfl; exact lt_irrefl _ hlt)
    omega
  · have hb (n : ℕ) (hn : n ≤ i.1.length) : spent S σ n ≤ budget w n ∧ spent S σ n ≤ i.2 := by
      induction n with
      | zero => simp [spent]
      | succ n ih =>
        let j : Job i := ⟨n, hn⟩
        obtain ⟨-, -, -, hstep, hbound, -⟩ := hr _ (hmem n hn)
        have hn' := (Nat.add_le_add_right (ih (by omega)).1 (charge i w j)).trans hstep
        rw [charge_eq j (hs j) (ht j)] at hn'
        have h := (spent_next S σ j).le.trans hn'
        exact ⟨h, h.trans hbound⟩
    rw [← sum_cost]
    simpa [spent] using (hb _ le_rfl).2

/-! ## Producing a certificate -/

private def Separated (S : Finset (Job i)) (σ : Job i → ℕ) : Prop :=
  ∀ j k : Job i, j ≠ k → j ∈ S → k ∈ S →
    σ j + processingTime i j ≤ σ k ∨ σ k + processingTime i k ≤ σ j

-- Capping both sides of a precedence constraint preserves it: the later job's cap includes
-- the earlier job's processing time as well as everything counted by the earlier cap.
private theorem bounded_schedule (hf : SingleMachineWeightedCompletionWithRejectionFeasible i) :
    ∃ (S : Finset (Job i)) (τ : Job i → ℕ), Separated S τ ∧ (∑ j, cost i S τ j) ≤ i.2 ∧
      ∀ j, τ j ≤ ∑ k, processingTime i k := by
  obtain ⟨S, σ, ⟨hinj, hseq⟩, hcost⟩ := hf
  let earlier := fun j => S.filter (fun k => σ k < σ j)
  let τ := fun j => min (σ j) (∑ k ∈ earlier j, processingTime i k)
  have hle (j) : τ j ≤ σ j := min_le_left _ _
  have step (a b : Fin S.card) (hlt : σ (S.orderEmbOfFin rfl a) < σ (S.orderEmbOfFin rfl b)) :
      τ (S.orderEmbOfFin rfl a) + processingTime i (S.orderEmbOfFin rfl a) ≤
        τ (S.orderEmbOfFin rfl b) := by
    let j := S.orderEmbOfFin rfl a
    let k := S.orderEmbOfFin rfl b
    refine le_min ((Nat.add_le_add_right (hle j) _).trans (hseq b a hlt)) ?_
    have hsub : insert j (earlier j) ⊆ earlier k := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl a, hlt⟩
      · obtain ⟨hs, h⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨hs, h.trans hlt⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_insert (by simp [earlier]), add_comm]
    exact Nat.add_le_add_left (min_le_right _ _) _
  refine ⟨S, τ, ?_, ?_, fun j => (min_le_right _ _).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))⟩
  · intro j k hne hj hk
    obtain ⟨a, rfl⟩ : j ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hj
    obtain ⟨b, rfl⟩ : k ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hk
    rcases lt_or_gt_of_ne (show σ (S.orderEmbOfFin rfl a) ≠ σ (S.orderEmbOfFin rfl b) from
      fun he => hne (congrArg _ (hinj he))) with h | h
    · exact Or.inl (step a b h)
    · exact Or.inr (step b a h)
  · rw [sum_cost]
    exact le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (hle j) _)) _) hcost

private def certificate (S : Finset (Job i)) (σ : Job i → ℕ) : Witness :=
  (List.range i.1.length, List.ofFn (fun j : Job i => if j ∈ S then (1 : ℕ) else 0),
    List.ofFn σ, List.ofFn fun j : Fin (i.1.length + 1) => spent S σ j)

private theorem spent_le (hc : (∑ j, cost i S σ j) ≤ i.2) (n : ℕ) : spent S σ n ≤ i.2 :=
  (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hc

private theorem complete (hwf : WellFormed i) (hsep : Separated S σ)
    (hc : (∑ j, cost i S σ j) ≤ i.2) : verify (i, certificate S σ) := by
  let w := certificate S σ
  have lookup {n : ℕ} (f : Fin n → ℕ) (j : Fin n) : (List.ofFn f).getD j 0 = f j := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hs (j : Job i) : chosen w j ↔ j ∈ S := by
    simp only [chosen, w, certificate, lookup, decide_eq_true_eq]
    by_cases h : j ∈ S <;> simp [h]
  have ht (j : Job i) : start w j = σ j := lookup σ j
  have hb (n : ℕ) (hn : n ≤ i.1.length) : budget w n = spent S σ n :=
    lookup (fun j : Fin (i.1.length + 1) => spent S σ j) ⟨n, Nat.lt_succ_of_le hn⟩
  apply verify_iff.mpr
  refine ⟨List.mem_range.mpr, fun n hn => ?_⟩
  let j : Job i := ⟨n, List.mem_range.mp hn⟩
  refine ⟨j.isLt, List.mem_range.mpr, ?_, ?_, ?_, ?_⟩
  · rw [entry, List.getD_eq_get _ _ j]
    exact hwf _ (List.get_mem i.1 j)
  · rw [hb n j.isLt.le, hb (n + 1) j.isLt]
    exact (Nat.add_le_add_left (charge_eq j (hs j) (ht j)).le _).trans (spent_next S σ j).ge
  · rw [hb (n + 1) j.isLt]
    exact spent_le hc _
  · intro k hk
    exact (apart_iff hs ht j ⟨k, List.mem_range.mp hk⟩).mpr (hsep _ _)

private theorem short (hc : (∑ j, cost i S σ j) ≤ i.2)
    (ht : ∀ j, σ j ≤ ∑ k, processingTime i k) :
    (bitEncode (certificate S σ)).length ≤ 40 * ((bitEncode i).length + 1) ^ 2 := by
  let m := (bitEncode i).length
  have hl := PolyRaw.length_encode_fst_le i
  have hn : i.1.length ≤ m := (PolyRaw.length_le_encode_list _).trans hl
  have hk : i.2.size ≤ m := by
    simpa only [BinaryNatEncoding.length_bitEncode] using PolyRaw.length_encode_snd_le i
  have hp : (∑ j, processingTime i j).size ≤ m + m := by
    rw [Nat.size_le, pow_add]
    calc
      _ ≤ ∑ _ : Job i, 2 ^ m := Finset.sum_le_sum fun j _ => by
        have h := (PolyRaw.length_encode_fst_le (i.1.get j)).trans
          ((PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans hl)
        rw [BinaryNatEncoding.length_bitEncode] at h
        exact (Nat.size_le.mp h).le
      _ = i.1.length * 2 ^ m := by simp [Job]
      _ < _ := Nat.mul_lt_mul_of_pos_right (hn.trans_lt Nat.lt_two_pow_self) (by positivity)
  have hcol {n : ℕ} (f : Fin n → ℕ) (hl : n ≤ m + 1) (hb : ∀ j, (f j).size ≤ 2 * m + 1) :
      (bitEncode (List.ofFn f)).length ≤ (m + 1) * (2 * (2 * m + 1) + 1) := by
    apply (list_nat_encode_length_le _ _ ?_).trans (Nat.mul_le_mul_right _ (by simpa using hl))
    simpa only [List.forall_mem_ofFn_iff] using hb
  have hflags := hcol (fun j : Job i => if j ∈ S then (1 : ℕ) else 0) (by omega) (by
    intro j
    split <;> simp)
  have hstart := hcol σ (by omega) fun j => ((Nat.size_le_size (ht j)).trans hp).trans (by omega)
  have hspent := hcol (fun j : Fin (i.1.length + 1) => spent S σ j) (by omega) fun j =>
    ((Nat.size_le_size (spent_le hc j)).trans hk).trans (by omega)
  have hids := bounded_nat_list_encode_length_le (List.range i.1.length) m
    (by simpa using hn) fun _ hj => (List.mem_range.mp hj).trans_le hn
  conv_lhs => simp only [certificate, PolyRaw.length_encode_prod]
  nlinarith

/-- **SINGLE-MACHINE SCHEDULING WITH REJECTION (weighted completion time) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem singleMachineWeightedCompletionWithRejection_mem_NP :
    singleMachineWeightedCompletionWithRejectionDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_list polyCanonical_nat
  have d := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧
      SingleMachineWeightedCompletionWithRejectionFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat)
    (polyCanonical_prod c (polyCanonical_prod c (polyCanonical_prod c c)))
    (polyDecodable_prod d (polyDecodable_prod d (polyDecodable_prod d d)))
    ?_ polyVerify (fun _ _ => sound) (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;>
      simp [singleMachineWeightedCompletionWithRejectionDec, hx]
  · rintro i ⟨hwf, hf⟩
    obtain ⟨S, σ, hsep, hc, ht⟩ := bounded_schedule hf
    exact ⟨certificate S σ, complete hwf hsep hc, by simpa using short hc ht⟩

end MetaMathlibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejection
