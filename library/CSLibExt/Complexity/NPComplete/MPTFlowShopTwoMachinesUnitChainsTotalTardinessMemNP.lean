/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn

/-!
# NP membership for the two-machine MPT flow shop with unit chains and total tardiness

Rank the occupied start times to remove idle slots. A yes-instance then has a short certificate
listing start times and a ticket for each pair `(j, t)` with `d_j ≤ t < C_j`. The verifier requires
a ticket at each start time at or after the due date and checks that tickets extend backwards to
that date. Counting at most `K` tickets bounds total tardiness without looping up to a binary input
number. The start times also witness acyclicity of the arcs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness

open MPMOpenShopTwoMachinesUnitChainsLateJobs (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)
open MPTFlowShopTwoMachinesUnitChainsLateJobs (WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule IsMPTFlowShopSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)

private abbrev Input := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Rows := List (List ℕ)
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Cert := Rows × Pairs

/-! ## The certificate checks -/

private abbrev Each {α : Type} (xs : List α) (P : ℕ → Prop) := ∀ i ∈ List.range xs.length, P i

private def start (r : Rows) (j s : ℕ) := (r.getD j []).getD s 0

private abbrev stages (μ : Rows) :=
  μ ≠ [] ∧ (∀ m ∈ μ, ∀ k ∈ m, k < 2) ∧
    μ.Pairwise fun a b => decide (¬ ((∀ k ∈ a, k ∈ b) ∧ (∀ k ∈ b, k ∈ a))) = true

private abbrev arcs (due : List ℕ) (ps : Pairs) :=
  ps.Nodup ∧ (∀ p ∈ ps, p.1 < due.length ∧ p.2 < due.length) ∧
    (∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p = q) ∧ (∀ p ∈ ps, ∀ q ∈ ps, p.2 = q.2 → p = q)

private abbrev timing (r μ : Rows) (due : List ℕ) (ps : Pairs) :=
  (Each due fun j => Each μ fun s => s + 1 < μ.length → start r j s < start r j (s + 1)) ∧
  (Each due fun j => Each μ fun s => Each due fun k => Each μ fun t =>
    start r j s = start r k t → ∀ m ∈ μ.getD s [], m ∈ μ.getD t [] → j = k ∧ s = t) ∧
  ∀ p ∈ ps, Each μ fun s => Each μ fun t => start r p.1 s < start r p.2 t

private abbrev Closed (due : List ℕ) (tickets : Pairs) :=
  ∀ p ∈ tickets, due.getD p.1 0 < p.2 → (p.1, p.2 - 1) ∈ tickets

private abbrev account (r μ : Rows) (due : List ℕ) (tickets : Pairs) :=
  Closed due tickets ∧ Each due fun j => Each μ fun s =>
    due.getD j 0 ≤ start r j s → (j, start r j s) ∈ tickets

private abbrev Accept (i : Input) (c : Cert) :=
  stages i.1 ∧ arcs i.2.1 i.2.2.1 ∧ timing c.1 i.1 i.2.1 i.2.2.1 ∧
    account c.1 i.1 i.2.1 c.2 ∧ c.2.length ≤ i.2.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem test_accept : PolyRaw fun z : Input × Cert => decide (Accept z.1 z.2) := by
  simp only [Accept, stages, arcs, timing, account, Closed, Each, start, ← List.dedup_eq_self,
    ↓List.decide_forall_mem, ne_eq, decide_not, Bool.decide_and, decide_implies, dite_eq_ite]
  fun_prop

/-! ## Interpreting the loops -/

private theorem each_iff {α : Type} {xs : List α} (P : ℕ → Prop) :
    Each xs P ↔ ∀ i : Fin xs.length, P i.val := by simp only [Each, List.mem_range, Fin.forall_iff]

private theorem stages_iff {μ : Rows} : stages μ ↔ StagesWellFormed 2 μ := by
  simp only [stages, StagesWellFormed, List.nodup_iff_pairwise_ne, List.pairwise_map,
    decide_eq_true_eq, ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset]

private abbrev Schedule (i : Input) := Fin i.2.1.length → Fin i.1.length → ℕ

private def readRows (i : Input) (r : Rows) : Schedule i := fun j s => start r j s

private theorem edges_and_times {μ : Rows} {due : List ℕ} {ps : Pairs} {r : Rows}
    (hne : μ ≠ []) : arcs due ps ∧ timing r μ due ps ↔ ChainsWellFormed due.length ps ∧
      IsMPTPrecedenceSchedule μ ps (fun (j : Fin due.length) s => start r j s) := by
  simp only [arcs, timing, each_iff, IsMPTPrecedenceSchedule, IsMPTFlowShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, completionTime, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, UnitFlowShopPrecedenceMakespan.Prec]
  constructor
  · rintro ⟨⟨hu, hb, hl, hr⟩, ho, hc, he⟩
    refine ⟨⟨hu, hb, hl, hr, ?_⟩, ⟨ho, ?_⟩, fun i j h t s => he _ h s t⟩
    · let z : Fin μ.length := ⟨0, List.length_pos_iff.mpr hne⟩
      have inc : ∀ {a b}, Relation.TransGen (fun i j => (i, j) ∈ ps) a b →
          start r a z < start r b z := by
        intro a b hab
        induction hab with
        | single h => exact he _ h z z
        | tail _ h ih => exact lt_trans ih (he _ h z z)
      exact fun j h => lt_irrefl _ (inc h)
    · rintro j s k t hne' ⟨m, hm, hm'⟩ h
      have e := hc j s k t h m (by simpa [List.get_eq_getElem] using hm)
        (by simpa [List.get_eq_getElem] using hm')
      exact hne' (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
  · rintro ⟨⟨hu, hb, hl, hr, _⟩, ⟨ho, hc⟩, he⟩
    refine ⟨⟨hu, hb, hl, hr⟩, ho, ?_, ?_⟩
    · intro j s k t h m hm hm'
      have e : (j, s) = (k, t) := by
        by_contra hn'
        exact hc j s k t hn' ⟨m, by simpa [List.get_eq_getElem] using hm,
          by simpa [List.get_eq_getElem] using hm'⟩ h
      cases e
      exact ⟨rfl, rfl⟩
    · intro p h s t
      exact he ⟨p.1, (hb p h).1⟩ ⟨p.2, (hb p h).2⟩ h t s

/-! ## Accounting for late time slots -/

private def late (i : Input) (σ : Schedule i) : Finset (ℕ × ℕ) :=
  (Finset.univ.sigma fun j : Fin i.2.1.length =>
    Finset.Ico (i.2.1.get j) (completionTime (fun _ _ => 1) σ j)).image fun p => (p.1.val, p.2)

private theorem card_late (i : Input) (σ : Schedule i) :
    (late i σ).card = ∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j) := by
  unfold late
  rw [Finset.card_image_of_injective, Finset.card_sigma]
  · simp only [Nat.card_Ico]
  · rintro ⟨j, t⟩ ⟨k, u⟩ h
    obtain ⟨rfl, rfl⟩ : j = k ∧ t = u := ⟨Fin.ext (congrArg Prod.fst h), congrArg Prod.snd h⟩
    rfl

private theorem accept_sound {i : Input} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i := by
  obtain ⟨hw, ha, ht, ⟨hd, hc⟩, hk⟩ := h
  have hs := stages_iff.mp hw
  obtain ⟨hch, hsch⟩ := (edges_and_times hs.1).mp ⟨ha, ht⟩
  refine ⟨⟨hs, hch⟩, readRows i c.1, hsch, ?_⟩
  rw [← card_late i]
  apply le_trans _ ((List.toFinset_card_le c.2).trans hk)
  apply Finset.card_le_card
  simp only [each_iff] at hc
  intro p hmem
  obtain ⟨⟨j, t⟩, hslot, rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_sigma.mp hslot).2
  obtain ⟨s, _, hts⟩ := Finset.lt_sup_iff.mp hhi
  have hl : t ≤ start c.1 j s := Nat.le_of_lt_succ hts
  have hlow : i.2.1.getD j 0 ≤ t := by simpa [List.get_eq_getElem] using hlo
  apply List.mem_toFinset.mpr
  clear hmem hslot hhi hts hlo
  induction hl using Nat.decreasingInduction with
  | self => exact hc j s hlow
  | of_succ k _ ih => exact hd (j, k + 1) (ih (Nat.le_succ_of_le hlow)) (Nat.lt_succ_of_le hlow)

private def writeRows (i : Input) (σ : Schedule i) : Rows :=
  List.ofFn fun j => List.ofFn (σ j)

private theorem read_written (i : Input) (σ : Schedule i) : readRows i (writeRows i σ) = σ := by
  funext j s
  simp [readRows, start, writeRows]

private noncomputable def witness (i : Input) (σ : Schedule i) : Cert :=
  (writeRows i σ, (late i σ).toList)

private theorem accept_witness {i : Input} {σ : Schedule i} (hw : WellFormed i)
    (hs : IsMPTPrecedenceSchedule i.1 i.2.2.1 σ) (hk : (late i σ).card ≤ i.2.2.2) :
    Accept i (witness i σ) := by
  have ht : IsMPTPrecedenceSchedule i.1 i.2.2.1 (readRows i (writeRows i σ)) := by
    rwa [read_written]
  obtain ⟨ha, htime⟩ := (edges_and_times hw.1.1).mpr ⟨hw.2, ht⟩
  refine ⟨stages_iff.mpr hw.1, ha, htime, ⟨?_, ?_⟩, by simpa [witness] using hk⟩
  · intro p hp h
    obtain ⟨⟨j, t⟩, hslot, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hp)
    have hlt := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hslot).2).2
    have hlo : i.2.1.get j < t := by simpa [List.get_eq_getElem] using h
    exact Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨⟨j, t - 1⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_Ico.mpr
        ⟨Nat.le_sub_of_add_le hlo, (Nat.sub_le t 1).trans_lt hlt⟩⟩, rfl⟩)
  · simp only [witness, each_iff]
    intro j s
    have e : start (writeRows i σ) j s = σ j s := congrFun (congrFun (read_written i σ) j) s
    rw [e, List.getD_eq_getElem _ _ j.isLt]
    intro hlo
    exact Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨⟨j, σ j s⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨hlo, Finset.lt_sup_iff.mpr
        ⟨s, Finset.mem_univ _, Nat.lt_succ_self _⟩⟩⟩, rfl⟩)

/-! ## Compressing time and bounding the certificate -/

private theorem compress {i : Input}
    (h : MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i) :
    ∃ σ : Schedule i, IsMPTPrecedenceSchedule i.1 i.2.2.1 σ ∧ (late i σ).card ≤ i.2.2.2 ∧
      ∀ j s, σ j s < i.2.1.length * i.1.length := by
  obtain ⟨σ, ⟨⟨ho, hc⟩, he⟩, hk⟩ := h
  let times := Finset.univ.image (Function.uncurry σ)
  let rank (t : ℕ) := (times.filter (· < t)).card
  have mem (j s) : σ j s ∈ times := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  have mono {j s k t} (h : σ j s < σ k t) : rank (σ j s) < rank (σ k t) := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ hu => lt_trans hu h), ?_⟩
    intro hsub
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨mem j s, h⟩))).2
  have bound (t : ℕ) : rank t ≤ t := by
    calc
      rank t ≤ (Finset.range t).card := Finset.card_le_card fun _ hx =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      _ = t := Finset.card_range _
  refine ⟨fun j s => rank (σ j s), ⟨⟨fun j s hs => mono (ho j s hs), ?_⟩, ?_⟩, ?_, ?_⟩
  · intro j s k t hne hm
    have hdis := hc j s k t hne hm
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hdis ⊢
    exact (lt_or_gt_of_ne hdis).elim (fun h => (mono h).ne) (fun h => (mono h).ne')
  · intro j k hj t
    apply Finset.sup_le
    intro s hs
    exact mono (le_trans (Finset.le_sup (f := fun u => σ j u + 1) hs) (he j k hj t))
  · rw [card_late]
    refine le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right ?_ _) hk
    exact Finset.sup_le fun s hs =>
      (Nat.succ_le_succ (bound _)).trans (Finset.le_sup (f := fun u => σ j u + 1) hs)
  · intro j s
    have hr : rank (σ j s) < times.card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨_, mem j s, lt_irrefl _⟩)
    simpa using lt_of_lt_of_le hr (Finset.card_image_le (s := Finset.univ))

-- Here m bounds both input dimensions and all start times of the compressed schedule.
private def budget {R : Type} [Semiring R] (m : R) : R :=
  let b := m + 1
  let row := b * (2 * b + 1)
  let rows := b * (2 * row + 1)
  let tickets := b * b * (2 * (2 * b + b + 1) + 1)
  2 * rows + 1 + tickets

private theorem witness_length {i : Input} {σ : Schedule i} {m : ℕ}
    (hμ : i.1.length ≤ m) (hn : i.2.1.length ≤ m) (hb : ∀ j s, σ j s ≤ m) :
    (bitEncode (witness i σ)).length ≤ budget m := by
  let b := m + 1
  let row := b * (2 * b + 1)
  have size {t : ℕ} (h : t ≤ m) : t.size ≤ b :=
    (size_le_self t).trans (Nat.le_succ_of_le h)
  have hr : (bitEncode (writeRows i σ)).length ≤ b * (2 * row + 1) := by
    apply Decoded.list_bound (by simpa [writeRows] using Nat.le_succ_of_le hn)
    rw [writeRows, List.forall_mem_ofFn_iff]
    intro j
    apply bounded_nat_list_encode_length_le _ b (by simpa using Nat.le_succ_of_le hμ)
    exact List.forall_mem_ofFn_iff.mpr fun s => Nat.lt_succ_of_le (hb j s)
  have hc (j) : completionTime (fun _ _ => 1) σ j ≤ b :=
    Finset.sup_le fun s _ => Nat.succ_le_succ (hb j s)
  have hl : (late i σ).toList.length ≤ b * b := by
    rw [Finset.length_toList, card_late]
    refine (Finset.sum_le_card_nsmul _ _ b (fun j _ => (Nat.sub_le _ _).trans (hc j))).trans ?_
    simpa using Nat.mul_le_mul_right b (Nat.le_succ_of_le hn)
  have hp : (bitEncode (late i σ).toList).length ≤ b * b * (2 * (2 * b + b + 1) + 1) := by
    apply Decoded.list_bound hl
    intro p h
    obtain ⟨⟨j, t⟩, hslot, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp h)
    have hlt : t < b := (Finset.mem_Ico.mp (Finset.mem_sigma.mp hslot).2).2.trans_le (hc j)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (size (j.isLt.le.trans hn)))
      (size (Nat.le_of_lt_succ hlt))) _
  exact Decoded.pair_bound hr hp

/-! ## Passing from decoded tests to bit strings -/

/-- **MPT FLOW SHOP FMPT2|chains;p_ij=1|ΣT_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mptFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP :
    mptFlowShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have cr := polyCanonical_list cl
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  have dr := polyDecodable_list dl
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i =>
    WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i)
    (polyCanonical_prod cr (polyCanonical_prod cl (polyCanonical_prod cp cn)))
    (polyDecodable_prod dr (polyDecodable_prod dl (polyDecodable_prod dp dn)))
    (polyCanonical_prod cr cp) (polyDecodable_prod dr dp) (fun x => ?_) test_accept
    (fun _ _ h => accept_sound (of_decide_eq_true h))
    (budget (Polynomial.X * Polynomial.X + Polynomial.X)) (fun i h => ?_)
  · cases hx : bitDecode (α := Input) x <;>
      simp [mptFlowShopTwoMachinesUnitChainsTotalTardinessDec, hx]
  · obtain ⟨σ, hs, hk, hb⟩ := compress h.2
    let n := (bitEncode i).length
    let m := n * n + n
    have hμ : i.1.length ≤ n := decoded_fst_list_length_le (bitDecode_bitEncode i)
    have hn : i.2.1.length ≤ n := decoded_middle_list_length_le (bitDecode_bitEncode i)
    have hsiz : n ≤ m := Nat.le_add_left _ _
    have hb' (j s) : σ j s ≤ m := (hb j s).le.trans
      ((Nat.mul_le_mul hn hμ).trans (Nat.le_add_right _ _))
    refine ⟨witness i σ, decide_eq_true (accept_witness h.1 hs hk), ?_⟩
    simpa [budget, m, n] using witness_length (hμ.trans hsiz) (hn.trans hsiz) hb'

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsTotalTardiness
