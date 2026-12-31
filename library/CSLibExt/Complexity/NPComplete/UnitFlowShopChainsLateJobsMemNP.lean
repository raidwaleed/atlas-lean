/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# NP membership for the two-machine unit flow shop with chains and a late-job budget

A certificate gives the start times on each machine in job order and a list of at most `K`
second-machine start times that may miss their deadlines. Distinctness on that machine makes
these times unambiguous job identifiers. The precedence checks also rule out cycles, so the
verifier need not compute a transitive closure. Ranking the occupied start times on both
machines together preserves all strict comparisons and never makes an operation later.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs

open TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance Job dueDate Arc WellFormed)
open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := TwoProcessorUnitFlowShopChainsTardinessInstance
private abbrev Certificate := List ℕ × List ℕ × List ℕ

/-! ### Checking decoded schedules -/

-- The lists `u` and `v` give the start times of the jobs on the first and the second machine, and
-- `late` lists second-machine start times that may miss their deadlines. The last two conditions
-- say that each arc `(j, k)` names two jobs, with `k` starting after `j` ends, and that two arcs
-- with the same tail or the same head are equal.
private abbrev Valid (i : Input) (u v late : List ℕ) : Prop :=
  u.Nodup ∧ v.Nodup ∧ late.length ≤ i.2.2 ∧ u.length = v.length ∧ i.1.length = v.length ∧
  (∀ j ∈ List.range v.length,
    u.getD j 0 < v.getD j 0 ∧ (v.getD j 0 < i.1.getD j 0 ∨ v.getD j 0 ∈ late)) ∧
  (∀ e ∈ i.2.1, e.1 < v.length ∧ e.2 < u.length ∧ v.getD e.1 0 < u.getD e.2 0) ∧
  ∀ e ∈ i.2.1, ∀ f ∈ i.2.1, (e.1 = f.1 ↔ e.2 = f.2)

private theorem sound {i : Input} {u v late : List ℕ} (h : Valid i u v late) :
    WellFormed i ∧ UnitFlowShopChainsLateJobsFeasible i := by
  obtain ⟨hu, hv, hk, huv, hdv, hjob, ht, hc⟩ := h
  let σ : Fin 2 → Job i → ℕ := fun m j => (if m = 0 then u else v).getD j.val 0
  have inj (m : Fin 2) : Function.Injective (σ m) := by
    let l := if m = 0 then u else v
    have hl : l.Nodup := by unfold l; split <;> assumption
    have he : i.1.length = l.length := by unfold l; split <;> omega
    intro j k hjk
    change l.getD j.val 0 = l.getD k.val 0 at hjk
    rw [List.getD_eq_getElem _ _ (he ▸ j.isLt), List.getD_eq_getElem _ _ (he ▸ k.isLt)] at hjk
    exact Fin.ext (hl.getElem_inj_iff.mp hjk)
  have flow (j : Job i) : σ 0 j < σ 1 j := (hjob j (List.mem_range.mpr (hdv ▸ j.isLt))).1
  have prec (j k : Job i) (he : Arc i j k) : σ 1 j < σ 0 k := (ht _ he).2.2
  have path {j k : Job i} (he : Relation.TransGen (Arc i) j k) : σ 0 j < σ 0 k := by
    induction he with
    | single e => exact (flow _).trans (prec _ _ e)
    | tail _ e ih => exact ih.trans ((flow _).trans (prec _ _ e))
  refine ⟨⟨?_, ?_, ?_, fun j e => (lt_irrefl (σ 0 j)) (path e)⟩,
    σ, ⟨fun m => ⟨inj m, fun _ _ hlt => hlt⟩, flow⟩, prec, ?_⟩
  · intro e he
    obtain ⟨ha, hb, -⟩ := ht e he
    omega
  · exact fun e he f hf heq => Prod.ext heq ((hc e he f hf).mp heq)
  · exact fun e he f hf heq => Prod.ext ((hc e he f hf).mpr heq) heq
  · refine le_trans (Finset.card_le_card_of_injOn (σ 1) ?_ (inj 1).injOn)
      (late.toFinset_card_le.trans hk)
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hp := (hjob j (List.mem_range.mpr (hdv ▸ j.isLt))).2
    rw [List.getD_eq_get i.1 0 j] at hp
    exact List.mem_toFinset.mpr (hp.resolve_left (not_lt.mpr (Nat.le_of_lt_succ hj')))

/-! ### A short certificate exists -/

private theorem compress {i : Input} (hf : UnitFlowShopChainsLateJobsFeasible i) :
    ∃ σ : Fin 2 → Job i → ℕ, IsUnitFlowShopSchedule (fun _ => 0) σ ∧
      (∀ a b, Arc i a b → σ 1 a + 1 ≤ σ 0 b) ∧
      (Finset.univ.filter fun j => dueDate i j < σ 1 j + 1).card ≤ i.2.2 ∧
      ∀ m j, σ m j < 2 * i.1.length := by
  obtain ⟨σ, ⟨hm, hf⟩, hp, hk⟩ := hf
  let times := Finset.univ.image (fun p : Fin 2 × Job i => σ p.1 p.2)
  let rank (t : ℕ) := (times.filter (· < t)).card
  have mem (m : Fin 2) (j : Job i) : σ m j ∈ times :=
    Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩
  have mono {m n : Fin 2} {j k : Job i} (hlt : σ m j < σ n k) :
      rank (σ m j) < rank (σ n k) := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ h => h.trans hlt), ?_⟩
    intro h
    exact (lt_irrefl _) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨mem m j, hlt⟩))).2
  have le (t : ℕ) : rank t ≤ t := by
    exact (Finset.card_le_card (t := Finset.range t)
      (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans (Finset.card_range t).le
  refine ⟨fun m j => rank (σ m j), ⟨fun m => ⟨?_, fun _ _ h => h⟩,
    fun j => mono (hf j)⟩, fun a b h => mono (hp a b h), ?_, ?_⟩
  · intro j k he
    apply (hm m).1
    exact le_antisymm (le_of_not_gt (fun h => (mono h).ne he.symm))
      (le_of_not_gt (fun h => (mono h).ne he))
  · refine le_trans (Finset.card_le_card ?_) hk
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hj).2 (Nat.succ_le_succ (le _))⟩
  · intro m j
    have hb : times.card ≤ 2 * i.1.length := by
      simpa [Job, Fintype.card_prod] using
        (Finset.card_image_le (s := Finset.univ) (f := fun p : Fin 2 × Job i => σ p.1 p.2))
    refine lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩) hb
    intro h
    exact (lt_irrefl _) (Finset.mem_filter.mp (h (mem m j))).2

private theorem atTime {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    (List.ofFn f).getD j.val 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : UnitFlowShopChainsLateJobsFeasible i) :
    ∃ u v late, Valid i u v late ∧
      (bitEncode (u, v, late)).length ≤ 50 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨σ, ⟨hm, hflow⟩, hp, hk, hb⟩ := compress hf
  let u := List.ofFn (σ 0)
  let v := List.ofFn (σ 1)
  let jobs := Finset.univ.filter fun j => dueDate i j < σ 1 j + 1
  let late := jobs.toList.map (σ 1)
  have hu : u.length = i.1.length := List.length_ofFn
  have hv : v.length = i.1.length := List.length_ofFn
  have hl : late.length = jobs.card := by simp [late]
  refine ⟨u, v, late, ⟨List.nodup_ofFn.mpr (hm 0).1, List.nodup_ofFn.mpr (hm 1).1,
    hl.le.trans hk, hu.trans hv.symm, hv.symm, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    let k : Job i := ⟨j, hv ▸ List.mem_range.mp hj⟩
    change u.getD k.val 0 < v.getD k.val 0 ∧
      (v.getD k.val 0 < i.1.getD k.val 0 ∨ v.getD k.val 0 ∈ late)
    rw [atTime, atTime, List.getD_eq_get i.1 0 k]
    refine ⟨hflow k, or_iff_not_imp_left.mpr fun h =>
      List.mem_map.mpr ⟨k, Finset.mem_toList.mpr ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le (le_of_not_gt h)⟩
  · intro e he
    obtain ⟨ha, hb⟩ := hw.1 e he
    refine ⟨hv.symm ▸ ha, hu.symm ▸ hb, ?_⟩
    rw [atTime (σ 1) ⟨e.1, ha⟩, atTime (σ 0) ⟨e.2, hb⟩]
    exact hp _ _ he
  · exact fun e he f hf => ⟨fun h => congrArg Prod.snd (hw.2.1 e he f hf h),
      fun h => congrArg Prod.fst (hw.2.2.1 e he f hf h)⟩
  · set y := (bitEncode i).length
    have hn : i.1.length ≤ y :=
      (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    have hj : jobs.card ≤ i.1.length := by simpa [Job] using jobs.card_le_univ
    have bound (m : Fin 2) := bounded_nat_list_encode_length_le (List.ofFn (σ m))
      (2 * y) (by simp; omega) (by
        intro t ht
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
        exact (hb m j).trans_le (by omega))
    have bl := bounded_nat_list_encode_length_le late (2 * y) (by omega) (by
      intro t ht
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
      exact (hb 1 j).trans_le (by omega))
    simp only [PolyRaw.length_encode_prod, u, v]
    nlinarith [bound 0, bound 1]

/-! ### NP membership -/

attribute [local fun_prop] PolyRaw.le in
/-- **FLOW SHOP `F2|p_ij=1;chains|∑ U_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unitFlowShopChainsLateJobs_mem_NP :
    unitFlowShopChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  have hV : PolyRaw fun z : Input × Certificate => decide (Valid z.1 z.2.1 z.2.2.1 z.2.2.2) := by
    simp only [← List.dedup_eq_self, Bool.decide_and, Bool.decide_or, List.decide_forall_mem]
    fun_prop
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ UnitFlowShopChainsLateJobsFeasible i)
    (polyCanonical_prod cl
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dl
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod cl (polyCanonical_prod cl cl))
    (polyDecodable_prod dl (polyDecodable_prod dl dl)) (fun x => ?_) hV
    (fun i c h => sound (of_decide_eq_true h)) (Polynomial.C 50 * (Polynomial.X + 1) ^ 2) ?_
  · unfold unitFlowShopChainsLateJobsDec
    cases bitDecode (α := Input) x <;> simp
  · rintro i ⟨hw, hf⟩
    obtain ⟨u, v, late, h, hlen⟩ := complete hw hf
    exact ⟨(u, v, late), decide_eq_true h, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs
