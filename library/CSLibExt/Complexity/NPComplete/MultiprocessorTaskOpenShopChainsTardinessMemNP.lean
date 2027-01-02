/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Membership in NP for the two-machine MPT open shop with chains and total tardiness

A certificate gives start times, an allowance for each job's tardiness, and a list of indices
for the bounded quantifiers. The verifier checks that the list covers every required index.
Precedence at a single stage already rules out cycles. With unit processing times, disjointness
means unequal starts, and a job meets its allowance exactly when every operation starts strictly
before its due date plus the allowance.

The typed verifier handles decoding, including noncanonical number payloads. The check compares
stage machine sets by mutual inclusion and tests the two lists of arc endpoints for duplicates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)
open UnitFlowShopPrecedenceMakespan (UnitJobs)

/-! ### Certificate conditions -/

private abbrev Input := MultiprocessorTaskOpenShopChainsTardinessInstance

-- Indices, rows of start times, and tardiness allowances.
private abbrev Witness := List ℕ × List (List ℕ) × List ℕ

-- Missing entries denote time zero. This still defines a total schedule; all the feasibility
-- constraints apply also to those entries. The canonical witness fills the entire rectangle.
private def start (w : Witness) (j s : ℕ) : ℕ := (w.2.1.getD j []).getD s 0

private def Covers (l : List ℕ) (n : ℕ) : Prop :=
  0 ∈ l ∧ ∀ a ∈ l, a < n → a + 1 ∈ l

private def Below (l : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ a ∈ l, a < n → P a

private def arcs (i : Input) : Prop :=
  (∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length) ∧
  (i.2.2.2.1.map Prod.fst).Nodup ∧ (i.2.2.2.1.map Prod.snd).Nodup

private def ordered (i : Input) (w : Witness) : Prop :=
  ∀ e ∈ i.2.2.2.1, Below w.1 i.2.1.length fun s => Below w.1 i.2.1.length fun t =>
    start w e.1 s < start w e.2 t

private def separated (i : Input) (w : Witness) : Prop :=
  Below w.1 i.2.2.1.length fun j => Below w.1 i.2.2.1.length fun k =>
  Below w.1 i.2.1.length fun s => Below w.1 i.2.1.length fun t =>
    start w j s = start w k t →
      (j = k → s = t) ∧ (∀ m ∈ i.2.1.getD s [], m ∈ i.2.1.getD t [] → j = k)

private def budget (i : Input) (w : Witness) : Prop :=
  w.2.2.length = i.2.2.1.length ∧ ¬ i.2.2.2.2 < w.2.2.sum ∧
  Below w.1 i.2.2.1.length fun j => Below w.1 i.2.1.length fun s =>
    start w j s < (i.2.2.1.getD j ([], 0)).2 + w.2.2.getD j 0

private def check (i : Input) (w : Witness) : Prop :=
  Covers w.1 i.2.1.length ∧ Covers w.1 i.2.2.1.length ∧ i.1 = 2 ∧
  StagesWellFormed i.1 i.2.1 ∧ UnitJobs i.2.1.length (i.2.2.1.map Prod.fst) ∧
  arcs i ∧ ordered i w ∧ separated i w ∧ budget i w

open Classical in
attribute [local fun_prop] PolyRaw.listSum in
private theorem polyCheck : PolyRaw fun z : Input × Witness => decide (check z.1 z.2) := by
  have hs : PolyRaw fun z : Input × Witness => decide (z.1.2.1.map List.toFinset).Nodup := by
    refine (PolyRaw.listPairwise (h := fun z : Input × Witness => z.1.2.1)
      (R := fun _ M N => decide (M.toFinset ≠ N.toFinset)) (by fun_prop) ?_).congr ?_
    · simp only [ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset,
        decide_not, Bool.decide_and, List.decide_forall_mem]
      fun_prop
    · intro z
      simp only [List.Nodup, List.pairwise_map, decide_eq_true_eq]
  simp only [check, StagesWellFormed, UnitJobs, List.forall_mem_map, arcs, ordered, separated,
    budget, start, Covers, Below, ← List.dedup_eq_self (α := ℕ), ne_eq, Bool.decide_and,
    decide_not, List.decide_forall_mem, decide_implies, dite_eq_ite]
  fun_prop

/-! ### Correctness of the certificate conditions -/

private theorem Covers.below {l : List ℕ} {n : ℕ} (h : Covers l n) (P : ℕ → Prop) :
    Below l n P ↔ ∀ a : Fin n, P a := by
  have hm (a : ℕ) (ha : a ≤ n) : a ∈ l := by
    induction a with
    | zero => exact h.1
    | succ a ih => exact h.2 _ (ih (by omega)) ha
  exact ⟨fun hb a => hb _ (hm _ a.isLt.le) a.isLt, fun hb a _ ha => hb ⟨a, ha⟩⟩

private theorem arcs_iff {i : Input} {w : Witness} (hs : Covers w.1 i.2.1.length)
    (hn : i.2.1 ≠ []) (ho : ordered i w) :
    arcs i ↔ ChainsWellFormed i.2.2.1.length i.2.2.2.1 := by
  constructor
  · rintro ⟨hb, hout, hin⟩
    have hd := List.Nodup.of_map Prod.fst hout
    refine ⟨hd, hb, (List.nodup_map_iff_inj_on hd).mp hout, (List.nodup_map_iff_inj_on hd).mp hin,
      ?_⟩
    simp only [ordered, hs.below] at ho
    let s : Fin i.2.1.length := ⟨0, List.length_pos_iff_ne_nil.mpr hn⟩
    have inc {a b : ℕ} (h : Relation.TransGen (fun x y => (x, y) ∈ i.2.2.2.1) a b) :
        start w a s < start w b s := by
      induction h with
      | single h => exact ho _ h s s
      | tail _ h ih => exact ih.trans (ho _ h s s)
    exact fun _ h => lt_irrefl _ (inc h)
  · rintro ⟨hd, hb, hout, hin, -⟩
    exact ⟨hb, (List.nodup_map_iff_inj_on hd).mpr hout, (List.nodup_map_iff_inj_on hd).mpr hin⟩

private abbrev Times (i : Input) := Fin i.2.2.1.length → Fin i.2.1.length → ℕ

private theorem schedule_iff {i : Input} {w : Witness} (hs : Covers w.1 i.2.1.length)
    (hj : Covers w.1 i.2.2.1.length)
    (hb : ∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length)
    (σ : Times i) (he : ∀ j s, start w j.val s.val = σ j s) :
    ordered i w ∧ separated i w ↔ IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ := by
  simp only [ordered, separated, hs.below, hj.below, he, List.getD_eq_getElem _ _ (Fin.isLt _),
    Fin.val_inj, IsMPTOpenShopPrecedenceSchedule,
    MultiprocessorTaskOpenShopPrecedenceMakespan.IsMPTOpenShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, completionTime, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left, Nat.succ_le_iff]
  constructor
  · rintro ⟨ho, hsep⟩
    refine ⟨⟨fun j s t hst eq => hst ((hsep j j s t eq).1 rfl), ?_⟩, ?_⟩
    · rintro j s k t hne ⟨m, hm, hm'⟩ eq
      have hjk := (hsep j k s t eq).2 m hm hm'
      exact hne (Prod.ext hjk ((hsep j k s t eq).1 hjk))
    · intro j k h t s
      rw [← he, ← he]
      exact ho (j.val, k.val) h s t
  · rintro ⟨⟨hjob, hmach⟩, hprec⟩
    constructor
    · intro e h s t
      let j : Fin i.2.2.1.length := ⟨e.1, (hb e h).1⟩
      let k : Fin i.2.2.1.length := ⟨e.2, (hb e h).2⟩
      exact (he j s).trans_lt ((hprec j k h t s).trans_eq (he k t).symm)
    · intro j k s t eq
      constructor
      · rintro rfl
        exact of_not_not fun h => hjob j s t h eq
      · intro m hm hm'
        by_contra h
        exact hmach j s k t (fun e => h (congrArg Prod.fst e)) ⟨m, hm, hm'⟩ eq

private def late (i : Input) (σ : Times i) (j : Fin i.2.2.1.length) : ℕ :=
  completionTime (fun _ _ => 1) σ j - dueDate i j

private theorem budget_iff {i : Input} {w : Witness} (hs : Covers w.1 i.2.1.length)
    (hj : Covers w.1 i.2.2.1.length) (σ : Times i) (he : ∀ j s, start w j.val s.val = σ j s) :
    budget i w ↔ w.2.2.length = i.2.2.1.length ∧ w.2.2.sum ≤ i.2.2.2.2 ∧
      ∀ j, late i σ j ≤ w.2.2.getD j.val 0 := by
  simp only [budget, hs.below, hj.below, not_lt, late, Nat.sub_le_iff_le_add, dueDate,
    completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Nat.succ_le_iff,
    List.getD_eq_getElem _ _ (Fin.isLt _), he, List.get_eq_getElem, add_comm]

private theorem sound {i : Input} {w : Witness} (hc : check i w) :
    WellFormed i ∧ MultiprocessorTaskOpenShopChainsTardinessFeasible i := by
  obtain ⟨hs, hj, hm, hst, hu, har, ho, hsep, hcost⟩ := hc
  have hchains := (arcs_iff hs hst.1 ho).mp har
  let σ : Times i := fun j s => start w j.val s.val
  have hσ := (schedule_iff hs hj har.1 σ (fun _ _ => rfl)).mp ⟨ho, hsep⟩
  obtain ⟨hlen, hsum, hlate⟩ := (budget_iff hs hj σ (fun _ _ => rfl)).mp hcost
  refine ⟨⟨hm, hst, hu, hchains⟩, σ, hσ, ?_⟩
  have he : List.ofFn (fun j : Fin i.2.2.1.length => w.2.2.getD j.val 0) = w.2.2 := by
    apply List.ext_getElem (by simp [hlen])
    intro j _ h
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h]
  apply le_trans (Finset.sum_le_sum (fun j _ => hlate j))
  rwa [← Fin.sum_ofFn, he]

private def indices (i : Input) := List.range (max i.2.1.length i.2.2.1.length + 1)

private def witness (i : Input) (σ : Times i) : Witness :=
  (indices i, List.ofFn (fun j => List.ofFn (σ j)), List.ofFn (late i σ))

private theorem complete {i : Input} (hw : WellFormed i) {σ : Times i}
    (hσ : IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ)
    (hcost : ∑ j, late i σ j ≤ i.2.2.2.2) : check i (witness i σ) := by
  have cover (n : ℕ) (hn : n ≤ max i.2.1.length i.2.2.1.length) : Covers (witness i σ).1 n := by
    simp only [Covers, witness, indices, List.mem_range]
    exact ⟨by omega, fun a _ ha => by omega⟩
  have hs := cover _ (le_max_left _ _)
  have hj := cover _ (le_max_right _ _)
  have he (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) :
      start (witness i σ) j.val s.val = σ j s := by
    simp [start, witness, List.getD]
  obtain ⟨hm, hst, hu, hchains⟩ := hw
  obtain ⟨ho, hsep⟩ := (schedule_iff hs hj hchains.2.1 σ he).mpr hσ
  refine ⟨hs, hj, hm, hst, hu, (arcs_iff hs hst.1 ho).mpr hchains, ho, hsep,
    (budget_iff hs hj σ he).mpr ?_⟩
  simp [witness, Fin.sum_ofFn, hcost, List.getD]

/-! ### Size of the witness constructed from a schedule within budget -/

open PolyRaw in
private theorem witness_length {i : Input} {σ : Times i} (hcost : ∑ j, late i σ j ≤ i.2.2.2.2) :
    (bitEncode (witness i σ)).length ≤ 32 * ((bitEncode i).length + 1) ^ 3 := by
  let n := (bitEncode i).length
  have htail := (length_encode_snd_le i.2).trans (length_encode_snd_le i)
  have hjobs := (length_encode_fst_le i.2.2).trans htail
  have hj := (length_le_encode_list _).trans hjobs
  have hs := (length_le_encode_list i.2.1).trans
    ((length_encode_fst_le i.2).trans (length_encode_snd_le i))
  have hk := (length_encode_snd_le i.2.2.2).trans ((length_encode_snd_le i.2.2).trans htail)
  have hl (j) : late i σ j ≤ i.2.2.2.2 :=
    (Finset.single_le_sum (f := late i σ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans hcost
  have hstart (j s) : (bitEncode (σ j s)).length ≤ 2 * n + 1 := by
    have ht := hl j
    unfold late at ht
    have hu : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
      Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
    have hle : σ j s ≤ dueDate i j + i.2.2.2.2 := by omega
    have hd : (bitEncode (dueDate i j)).length ≤ n := (length_encode_snd_le _).trans
      ((length_encode_mem_le (i.2.2.1.get_mem j)).trans hjobs)
    exact (length_encode_nat_mono hle).trans ((length_encode_add_le _ _).trans (by omega))
  have hidx := bounded_nat_list_encode_length_le (indices i) (n + 1)
    (by simp [indices, n, hs, hj]) (by simp [indices]; omega)
  have hlate : (bitEncode (List.ofFn (late i σ))).length ≤ listSize n n := by
    refine list_bound (by simpa using hj) ?_
    rw [List.forall_mem_ofFn_iff]
    exact fun j => (length_encode_nat_mono (hl j)).trans hk
  have hrows : (bitEncode (List.ofFn (fun j => List.ofFn (σ j)))).length ≤
      listSize n (listSize n (2 * n + 1)) := by
    refine list_bound (by simpa using hj) ?_
    rw [List.forall_mem_ofFn_iff]
    intro j
    exact list_bound (by simpa using hs) (List.forall_mem_ofFn_iff.mpr (hstart j))
  refine (pair_bound hidx (pair_bound hrows hlate)).trans ?_
  unfold pairSize listSize n
  nlinarith

/-- **`OMPT2|chains; p_ij = 1|∑ T_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopChainsTardiness_mem_NP :
    multiprocessorTaskOpenShopChainsTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := Input) (β := Witness)
    (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopChainsTardinessFeasible i)
    ?_ ?_ ?_ ?_ (fun x => ?_) polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 32 * (Polynomial.X + 1) ^ 3) ?_
  · apply_rules [polyCanonical_prod, polyCanonical_list, polyCanonical_nat]
  · apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  · apply_rules [polyCanonical_prod, polyCanonical_list, polyCanonical_nat]
  · apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  · cases hx : bitDecode (α := Input) x <;>
      simp [multiprocessorTaskOpenShopChainsTardinessDec, hx]
  · rintro i ⟨hwf, σ, hσ, hcost⟩
    exact ⟨witness i σ, decide_eq_true (complete hwf hσ hcost),
      by simpa using witness_length (σ := σ) hcost⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
