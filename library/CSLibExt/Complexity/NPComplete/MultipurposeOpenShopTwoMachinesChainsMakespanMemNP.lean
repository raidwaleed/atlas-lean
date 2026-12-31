/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.Linarith

/-!
# NP membership for `OMPM2|chains|C_max`

A certificate gives a rank for each job and a machine and a start time for each operation. The
check asks that the ranks increase along every arc, which rules out directed cycles
independently of the times, since processing times can vanish. It compares machine sets
extensionally, computes finishes by binary addition, and loops only over entries and positions of
the lists of the instance and of the certificate. The check is polynomial-time on decoded values,
and the shared theorem on verifiers of decoded values gives membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultipurposeOpenShopMakespan (MultipurposeOpenShopMakespanInstance)

private abbrev Input := MultipurposeOpenShopTwoMachinesChainsMakespanInstance

/-! ### The check on decoded values -/

/-- The ranks of the jobs, and for each job and stage a machine and a start time. -/
private abbrev Cert := List ℕ × List (List (ℕ × ℕ))

private abbrev slot (c : Cert) (j s : ℕ) : ℕ × ℕ := (c.2.getD j []).getD s (0, 0)

/-- The half-open interval of times during which operation `(j, s)` runs. -/
private abbrev span (i : Input) (c : Cert) (j s : ℕ) : Finset ℕ :=
  Finset.Ico (slot c j s).2 ((slot c j s).2 + (i.1.2.2.1.getD j []).getD s 0)

/-- The arcs are distinct and join jobs `0, …, n - 1`, no two different arcs share a source or a
target, and the rank increases along every arc. -/
private abbrev arcsOk (n : ℕ) (rank : List ℕ) (arcs : List (ℕ × ℕ)) : Prop :=
  arcs.Nodup ∧ (∀ a ∈ arcs, a.1 < n ∧ a.2 < n) ∧ (∀ a ∈ arcs, ∀ b ∈ arcs, a.1 = b.1 → a = b) ∧
    (∀ a ∈ arcs, ∀ b ∈ arcs, a.2 = b.2 → a = b) ∧ ∀ a ∈ arcs, rank.getD a.1 0 < rank.getD a.2 0

private abbrev scheduleOk (i : Input) (c : Cert) : Prop :=
  ∀ j ∈ List.range i.1.2.2.1.length, ∀ s ∈ List.range i.1.2.1.length,
    (slot c j s).1 ∈ i.1.2.1.getD s [] ∧
    (slot c j s).2 + (i.1.2.2.1.getD j []).getD s 0 ≤ i.1.2.2.2 ∧
    ∀ k ∈ List.range i.1.2.2.1.length, ∀ u ∈ List.range i.1.2.1.length,
      ((j, s) ≠ (k, u) → j = k ∨ (slot c j s).1 = (slot c k u).1 →
        Disjoint (span i c j s) (span i c k u)) ∧
      ((j, k) ∈ i.2 → (slot c j s).2 + (i.1.2.2.1.getD j []).getD s 0 ≤ (slot c k u).2)

/-- Well-formedness of a multipurpose open-shop instance, with different machine sets told apart by
inclusion tests. -/
private theorem wellFormed_iff (i : MultipurposeOpenShopMakespanInstance) :
    MultipurposeOpenShopMakespan.WellFormed i ↔
      (i.2.1 ≠ [] ∧ (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧
        i.2.1.Pairwise fun M N => (!(M.all (· ∈ N) && N.all (· ∈ M))) = true) ∧
      (∀ M ∈ i.2.1, M ≠ []) ∧ ∀ job ∈ i.2.2.1, job.length = i.2.1.length := by
  simp only [MultipurposeOpenShopMakespan.WellFormed, StagesWellFormed, List.Nodup,
    List.pairwise_map, ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset,
    Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

private instance decidableWellFormed (i : MultipurposeOpenShopMakespanInstance) :
    Decidable (MultipurposeOpenShopMakespan.WellFormed i) :=
  decidable_of_iff _ (wellFormed_iff i).symm

private abbrev check (i : Input) (c : Cert) : Prop :=
  MultipurposeOpenShopMakespan.WellFormed i.1 ∧ i.1.1 = 2 ∧
    arcsOk i.1.2.2.1.length c.1 i.2 ∧ scheduleOk i c

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem polyCheck : PolyRaw fun z : Input × Cert => decide (check z.1 z.2) := by
  simp only [check, wellFormed_iff]
  simp only [arcsOk, scheduleOk, span, slot, ← List.dedup_eq_self, ← Finset.disjoint_coe,
    Finset.coe_Ico, Set.Ico_disjoint_Ico, min_le_iff, le_max_iff, imp_iff_not_or, ne_eq, not_not,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-! ### Recovering a schedule -/

private theorem forall_range (n : ℕ) (p : ℕ → Prop) :
    (∀ k ∈ List.range n, p k) ↔ ∀ k : Fin n, p k := by
  simp [Fin.forall_iff]

private theorem schedule_iff {i : Input} {c : Cert} : scheduleOk i c ↔
    ∀ (j : Job i.1) (s : Stage i.1), (slot c j s).1 ∈ i.1.2.1.get s ∧
      (slot c j s).2 + processingTime i.1 j s ≤ i.1.2.2.2 ∧
      ∀ (k : Job i.1) (u : Stage i.1),
        ((j, s) ≠ (k, u) → j = k ∨ (slot c j s).1 = (slot c k u).1 →
          Disjoint (Finset.Ico (slot c j s).2 ((slot c j s).2 + processingTime i.1 j s))
            (Finset.Ico (slot c k u).2 ((slot c k u).2 + processingTime i.1 k u))) ∧
        (((j : ℕ), (k : ℕ)) ∈ i.2 →
          (slot c j s).2 + processingTime i.1 j s ≤ (slot c k u).2) := by
  simp only [scheduleOk, span, forall_range, List.getD_eq_get, processingTime, ne_eq,
    Prod.mk.injEq, Fin.val_inj]

private theorem sound {i : Input} {c : Cert} (h : check i c) :
    WellFormed i ∧ MultipurposeOpenShopTwoMachinesChainsMakespanFeasible i := by
  obtain ⟨hw, h₂, ⟨hd, hb, hs, ht, hr⟩, hc⟩ := h
  rw [schedule_iff] at hc
  have inc {a b : ℕ} (hab : Relation.TransGen (fun j k => (j, k) ∈ i.2) a b) :
      c.1.getD a 0 < c.1.getD b 0 := by
    induction hab with
    | single he => exact hr _ he
    | tail _ he ih => exact ih.trans (hr _ he)
  refine ⟨⟨hw, h₂, hd, hb, hs, ht, fun j hj => lt_irrefl _ (inc hj)⟩, fun j s => (slot c j s).2,
    fun j s => ⟨(slot c j s).1, hw.1.2.1 _ (List.get_mem _ s) _ (hc j s).1⟩,
    ⟨fun j s => (hc j s).1, fun j s u hsu => ((hc j s).2.2 j u).1 (by simpa using hsu) (.inl rfl),
      fun j s k u hne he => ((hc j s).2.2 k u).1 hne (.inr (congrArg Fin.val he))⟩,
    fun j k hprec u => Finset.sup_le fun s _ => ((hc j s).2.2 k u).2 hprec,
    fun j => Finset.sup_le fun s _ => (hc j s).2.1⟩

/-! ### Constructing a certificate -/

/-- Counting strict ancestors supplies ranks even for chains of zero-duration jobs. -/
private theorem ranks {n : ℕ} {arcs : List (ℕ × ℕ)}
    (h : F3UnitChainsLateJobs.ChainsWellFormed n arcs) :
    ∃ r : List ℕ, r.length = n ∧ (∀ k ∈ r, k ≤ n) ∧
      ∀ a ∈ arcs, r.getD a.1 0 < r.getD a.2 0 := by
  classical
  let R := Relation.TransGen (fun j k => (j, k) ∈ arcs)
  let pred (k : ℕ) := (Finset.range n).filter fun j => R j k
  refine ⟨List.ofFn fun k : Fin n => (pred k).card, List.length_ofFn, ?_, ?_⟩
  · rw [List.forall_mem_ofFn_iff]
    intro k
    simpa using Finset.card_le_card (Finset.filter_subset (fun j => R j k) (Finset.range n))
  · rintro ⟨j, k⟩ he
    obtain ⟨hj, hk⟩ := h.2.1 _ he
    simp only at hj hk ⊢
    suffices (pred j).card < (pred k).card by simpa [List.getD, hj, hk] using this
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · obtain ⟨hx, hxj⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, Relation.TransGen.tail hxj he⟩
    · have hmem : j ∈ pred k := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hj, Relation.TransGen.single he⟩
      exact h.2.2.2.2 j (Finset.mem_filter.mp (hsub hmem)).2

/-- A well-formed instance with a schedule that respects the chains and the makespan bound has a
certificate that passes the check and has encoded length at most `4 N ^ 3 + 18 N ^ 2 + 3 N + 1`,
where `N` is the encoded length of the instance. -/
private theorem complete {i : Input} (hw : WellFormed i)
    (hf : MultipurposeOpenShopTwoMachinesChainsMakespanFeasible i) :
    ∃ c, check i c ∧ (bitEncode c).length ≤
      4 * (bitEncode i).length ^ 3 + 18 * (bitEncode i).length ^ 2 +
        3 * (bitEncode i).length + 1 := by
  obtain ⟨σ, a, ⟨helig, hjob, hmach⟩, hprec, hK⟩ := hf
  obtain ⟨r, hr, hb, hi⟩ := ranks hw.2.2
  have end_le (j : Job i.1) (s : Stage i.1) :
      σ j s + processingTime i.1 j s ≤ completionTime (processingTime i.1) σ j :=
    Finset.le_sup (f := fun u => σ j u + processingTime i.1 j u) (Finset.mem_univ s)
  let t := List.ofFn fun j => List.ofFn fun s => ((a j s : ℕ), σ j s)
  have get (j : Job i.1) (s : Stage i.1) : slot (r, t) j s = (↑(a j s), σ j s) := by
    simp [slot, t, List.getD]
  refine ⟨(r, t), ⟨hw.1, hw.2.1, ⟨hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hi⟩,
    schedule_iff.mpr fun j s => ?_⟩, ?_⟩
  · simp only [get]
    refine ⟨helig j s, (end_le j s).trans (hK j), fun k u => ⟨fun hne hc => ?_,
      fun h => (end_le j s).trans (hprec j k h u)⟩⟩
    rcases hc with rfl | h
    · exact hjob j s u fun hsu => hne (by rw [hsu])
    · exact hmach j s k u hne (Fin.ext h)
  have hN := PolyRaw.length_encode_prod i
  rw [PolyRaw.length_encode_prod i.1, PolyRaw.length_encode_prod i.1.2,
    PolyRaw.length_encode_prod i.1.2.2] at hN
  have hm := PolyRaw.length_le_encode_list i.1.2.1
  have hj := PolyRaw.length_le_encode_list i.1.2.2.1
  generalize (bitEncode i).length = N at hN ⊢
  have hR := PolyRaw.length_encode_list_le r N fun k hk => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self k).trans ((hb k hk).trans (by omega))
  have hT : (bitEncode t).length ≤ t.length * (2 * (N * (2 * (N + 3) + 1)) + 1) := by
    refine PolyRaw.length_encode_list_le t _ ?_
    simp only [t, List.forall_mem_ofFn_iff]
    refine fun j => (PolyRaw.length_encode_list_le _ (N + 3) ?_).trans
      (Nat.mul_le_mul_right _ (by simp; omega))
    simp only [List.forall_mem_ofFn_iff]
    intro s
    have h₁ := PolyRaw.length_encode_nat_mono (show (a j s : ℕ) ≤ 1 by
      have := (a j s).isLt.trans_eq hw.2.1; omega)
    have h₂ := PolyRaw.length_encode_nat_mono
      ((Nat.le_add_right _ _).trans ((end_le j s).trans (hK j)))
    have h₃ : (bitEncode 1).length = 1 := rfl
    rw [PolyRaw.length_encode_prod]
    dsimp only
    omega
  have h₁ := hR.trans (Nat.mul_le_mul_right _ (show r.length ≤ N by omega))
  have h₂ := hT.trans (Nat.mul_le_mul_right _ (show t.length ≤ N by simp [t]; omega))
  rw [PolyRaw.length_encode_prod]
  nlinarith

/-! ### Membership in NP -/

/-- **`OMPM2|chains|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopTwoMachinesChainsMakespan_mem_NP :
    multipurposeOpenShopTwoMachinesChainsMakespanDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultipurposeOpenShopTwoMachinesChainsMakespanFeasible i)
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl)
      (polyCanonical_prod (polyCanonical_list cl) cn))) (polyCanonical_list cp))
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl)
      (polyDecodable_prod (polyDecodable_list dl) dn))) (polyDecodable_list dp))
    (polyCanonical_prod cl (polyCanonical_list (polyCanonical_list cp)))
    (polyDecodable_prod dl (polyDecodable_list (polyDecodable_list dp)))
    (fun x => ?_) polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (4 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1) fun i h => ?_
  · cases hx : bitDecode (α := Input) x <;>
      simp [multipurposeOpenShopTwoMachinesChainsMakespanDec, hx]
  · obtain ⟨c, hc, hl⟩ := complete h.1 h.2
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan
