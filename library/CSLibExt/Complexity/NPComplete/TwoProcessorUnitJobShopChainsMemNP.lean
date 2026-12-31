/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Chain

/-!
# Two-processor unit job shop with chains belongs to NP

Each certificate row names a job by an increasing label and lists its (processor, start time)
slots in task order. The labels distinguish rows even when the jobs are identical. Within a row,
times increase strictly; between differently labelled rows, no slot may be shared. For each arc
we compare every slot of its source with every slot of its target. This also rules out cycles,
since every job has a first task. Neither the certificate nor the verifier enumerates the time
horizon: times are binary numbers compared directly on the decoded payloads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open JobShopScheduling (Task taskProcessor taskLength)

private abbrev Row := ℕ × List (ℕ × ℕ)
private abbrev Instance := TwoProcessorUnitJobShopChainsInstance

private def Fits (D : ℕ) (t s : ℕ × ℕ) : Prop :=
  t.1 = 1 ∧ 0 < t.2 ∧ t.2 < 3 ∧ t.2 = s.1 ∧ s.2 < D

private def RowOk (D : ℕ) (job : List (ℕ × ℕ)) (r : Row) : Prop :=
  job ≠ [] ∧ (job.IsChain fun a b => a.2 ≠ b.2) ∧
    (r.2.IsChain fun a b => a.2 < b.2) ∧ List.Forall₂ (Fits D) job r.2

private def ArcOk (C : List Row) (a : ℕ × ℕ) : Prop :=
  ∃ (h : a.1 < C.length) (k : a.2 < C.length),
    ∀ s ∈ C[a.1].2, ∀ t ∈ C[a.2].2, s.2 < t.2

private def Check (i : Instance) (C : List Row) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ List.Forall₂ (RowOk i.1.2.2) i.1.2.1 C ∧
    (C.IsChain fun a b => a.1 < b.1) ∧
    (∀ r ∈ C, ∀ q ∈ C, r.1 = q.1 ∨ ∀ s ∈ r.2, ∀ t ∈ q.2, s ≠ t) ∧
    (∀ a ∈ i.2, ArcOk C a) ∧
    ∀ a ∈ i.2, ∀ b ∈ i.2, a.1 = b.1 ↔ a.2 = b.2

private theorem increasing {α : Type} {l : List α} (f : α → ℕ)
    (h : l.IsChain fun a b => f a < f b) : StrictMono (fun k => f (l.get k)) := by
  have : Trans (fun a b => f a < f b) (fun a b => f a < f b) (fun a b => f a < f b) :=
    ⟨fun hab hbc => lt_trans hab hbc⟩
  exact fun _ _ hlt => List.pairwise_iff_get.mp h.pairwise _ _ hlt

private theorem sound {i : Instance} {C : List Row} (h : Check i C) :
    WellFormed i ∧ TwoProcessorUnitJobShopChainsFeasible i := by
  obtain ⟨hm, hD, hr, hlabels, hsep, ha, hu⟩ := h
  let idx (j : Fin i.1.2.1.length) := j.cast hr.length_eq
  let row (j : Fin i.1.2.1.length) := C.get (idx j)
  have ok (j) : RowOk i.1.2.2 (i.1.2.1.get j) (row j) := hr.get j.isLt (idx j).isLt
  let pos (t : Task i.1) := t.2.cast (ok t.1).2.2.2.length_eq
  let slot (t : Task i.1) := (row t.1).2.get (pos t)
  let σ (t : Task i.1) := (slot t).2
  have mem (t) : slot t ∈ (row t.1).2 := List.get_mem _ _
  have fits (t : Task i.1) : Fits i.1.2.2 ((i.1.2.1.get t.1).get t.2) (slot t) :=
    (ok t.1).2.2.2.get t.2.isLt (pos t).isLt
  have unit (t) : taskLength i.1 t = 1 := (fits t).1
  have inc (j) : StrictMono (fun k => σ ⟨j, k⟩) :=
    fun k k' hlt => increasing Prod.snd (ok j).2.2.1 (show pos ⟨j, k⟩ < pos ⟨j, k'⟩ from hlt)
  have prior (j j') (e : Arc i j j') (k k') : σ ⟨j, k⟩ < σ ⟨j', k'⟩ := by
    obtain ⟨_, _, hb⟩ := ha (j.val, j'.val) e
    exact hb _ (mem ⟨j, k⟩) _ (mem ⟨j', k'⟩)
  have each (job) (hj : job ∈ i.1.2.1) : job ≠ [] ∧
      (job.IsChain fun a b => a.2 ≠ b.2) ∧ ∀ t ∈ job, t.1 = 1 ∧ 1 ≤ t.2 ∧ t.2 ≤ i.1.1 := by
    obtain ⟨j, rfl⟩ := List.get_of_mem hj
    refine ⟨(ok j).1, (ok j).2.1, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := List.get_of_mem ht
    obtain ⟨hl, hlo, hhi, -⟩ := fits ⟨j, k⟩
    exact ⟨hl, hlo, by rw [hm]; exact Nat.le_of_lt_succ hhi⟩
  constructor
  · refine ⟨⟨by omega, fun j hj => (each j hj).1, fun j hj t ht => (each j hj).2.2 t ht |>.2,
        fun j hj => (each j hj).2.1, hD⟩, hm, fun j hj t ht => ((each j hj).2.2 t ht).1,
      fun a h => ?_, fun a h b h' he => Prod.ext he ((hu a h b h').mp he),
      fun a h b h' he => Prod.ext ((hu a h b h').mpr he) he, ?_⟩
    · obtain ⟨hl, hr', -⟩ := ha a h
      rw [hr.length_eq]
      exact ⟨hl, hr'⟩
    · let first (j) := σ ⟨j, ⟨0, List.length_pos_of_ne_nil (ok j).1⟩⟩
      have path (j j') (e : Relation.TransGen (Arc i) j j') : first j < first j' := by
        induction e with
        | single he => exact prior _ _ he _ _
        | tail _ he ih => exact lt_trans ih (prior _ _ he _ _)
      exact fun j e => (lt_irrefl _ (path j j e))
  · refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨j, k⟩ ⟨j', k'⟩ hp ht
      have same : slot ⟨j, k⟩ = slot ⟨j', k'⟩ :=
        Prod.ext (((fits ⟨j, k⟩).2.2.2.1.symm.trans hp).trans (fits ⟨j', k'⟩).2.2.2.1) ht
      have eq := (hsep (row j) (List.get_mem _ _) (row j') (List.get_mem _ _)).resolve_right
        fun h => h _ (mem ⟨j, k⟩) _ (mem ⟨j', k'⟩) same
      have heq : idx j = idx j' := (increasing Prod.fst hlabels).injective eq
      have hj : j = j' := Fin.ext (congrArg (@Fin.val C.length) heq)
      subst j'
      exact congrArg (fun u => Sigma.mk j u) ((inc j).injective ht)
    · intro t t' _ ht
      rw [unit]
      exact ht
    · intro j k k' hk
      rw [unit]
      exact inc j (show k < k' by omega)
    · intro j k _
      rw [unit]
      exact (fits ⟨j, k⟩).2.2.2.2
    · intro j j' he k k' _ _
      rw [unit]
      exact prior j j' he k k'

private def schedule (i : Instance) (σ : Task i.1 → ℕ) : List Row :=
  List.ofFn fun j : Fin i.1.2.1.length =>
    (j.val, List.ofFn fun k => (taskProcessor i.1 ⟨j, k⟩, σ ⟨j, k⟩))

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : TwoProcessorUnitJobShopChainsFeasible i) :
    ∃ σ, Check i (schedule i σ) := by
  obtain ⟨⟨-, hne, hp, hch, hD⟩, hm, hl, hb, ht, hh, -⟩ := hw
  obtain ⟨σ, hinj, -, hstep, hend, ha⟩ := hf
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    hl _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  have inc (j : Fin i.1.2.1.length) : StrictMono (fun k => σ ⟨j, k⟩) := by
    let times := List.ofFn fun k => σ ⟨j, k⟩
    have hc : times.IsChain (· < ·) := by
      rw [List.isChain_iff_getElem]
      intro k hk
      simp only [times, List.length_ofFn] at hk
      simp only [times, List.getElem_ofFn]
      have hs := hstep j ⟨k, by omega⟩ ⟨k+1, hk⟩ rfl
      rwa [unit] at hs
    exact fun _ _ h => List.pairwise_ofFn.mp hc.pairwise h
  let lastIdx (j : Fin i.1.2.1.length) : Fin (i.1.2.1.get j).length :=
    ⟨(i.1.2.1.get j).length - 1, by
      have := List.length_pos_of_ne_nil (hne _ (List.get_mem _ j))
      omega⟩
  have lastEq (j) : (lastIdx j).val + 1 = (i.1.2.1.get j).length := by
    have := List.length_pos_of_ne_nil (hne _ (List.get_mem _ j))
    simp only [lastIdx]; omega
  have leLast (j k) : σ ⟨j, k⟩ ≤ σ ⟨j, lastIdx j⟩ :=
    (inc j).monotone (by have := lastEq j; omega)
  refine ⟨σ, hm, hD, ?_, ?_, ?_, ?_, fun a h b h' =>
    ⟨fun he => congrArg Prod.snd (ht a h b h' he), fun he => congrArg Prod.fst (hh a h b h' he)⟩⟩
  · refine List.forall₂_of_length_eq_of_get (by simp [schedule]) fun j hj hj' => ?_
    simp only [schedule, List.get_ofFn]
    let u : Fin i.1.2.1.length := ⟨j, hj⟩
    refine ⟨hne _ (List.get_mem _ u), hch _ (List.get_mem _ u), ?_,
      List.forall₂_of_length_eq_of_get List.length_ofFn.symm fun k hk hk' => ?_⟩
    · apply List.Pairwise.isChain
      exact List.pairwise_ofFn.mpr fun _ _ h => inc u h
    rw [List.get_ofFn]
    have hproc := hp _ (List.get_mem _ u) _ (List.get_mem _ ⟨k, hk⟩)
    rw [hm] at hproc
    have hd := hend u _ (lastEq u)
    rw [unit] at hd
    exact ⟨unit ⟨u, ⟨k, hk⟩⟩, hproc.1, Nat.lt_succ_of_le hproc.2, rfl,
      lt_of_le_of_lt (leLast u ⟨k, hk⟩) hd⟩
  · apply List.Pairwise.isChain
    exact List.pairwise_ofFn.mpr fun _ _ h => h
  · intro r hr q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hq
    refine or_iff_not_imp_left.mpr fun h s hs t ht' he => h ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨k', rfl⟩ := List.mem_ofFn.mp ht'
    exact congrArg (fun t : Task i.1 => t.1.val)
      (hinj ⟨j, k⟩ ⟨j', k'⟩ (congrArg Prod.fst he) (congrArg Prod.snd he))
  · rintro ⟨a, b⟩ h
    obtain ⟨hu, hv⟩ := hb _ h
    let u : Fin i.1.2.1.length := ⟨a, hu⟩
    let v : Fin i.1.2.1.length := ⟨b, hv⟩
    refine ⟨by simpa [schedule] using hu, by simpa [schedule] using hv, ?_⟩
    simp only [schedule, List.getElem_ofFn]
    intro s hs t ht'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨k', rfl⟩ := List.mem_ofFn.mp ht'
    let z : Fin (i.1.2.1.get v).length := ⟨0, List.length_pos_of_ne_nil (hne _ (List.get_mem _ v))⟩
    have he := ha u v h _ z (lastEq u) rfl
    rw [unit] at he
    exact lt_of_le_of_lt (leLast u k) (lt_of_lt_of_le he ((inc v).monotone (show z ≤ k' from
      Nat.zero_le _)))

private instance instDecidableCheck (i : Instance) (C : List Row) : Decidable (Check i C) := by
  unfold Check RowOk Fits ArcOk
  infer_instance

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail in
private theorem polyVerify : PolyRaw (fun z : Instance × List Row => decide (Check z.1 z.2)) := by
  have chain {α : Type} (l : List α) (R : α → α → Prop) [d : DecidableRel R] :
      decide (l.IsChain R) = (l.dropLast.zip l.tail).all fun p => decide (R p.1 p.2) := by
    rw [Bool.eq_iff_iff]
    simp [List.isChain_iff_forall₂, List.forall₂_iff_zip, Prod.forall]
  have aligned {α β : Type} (l : List α) (m : List β) (R : α → β → Prop)
      [d : ∀ a b, Decidable (R a b)] :
      decide (List.Forall₂ R l m) =
        (decide (l.length = m.length) && (l.zip m).all fun p => decide (R p.1 p.2)) := by
    rw [Bool.eq_iff_iff]
    simp [List.forall₂_iff_zip, Prod.forall]
  -- The two endpoint bounds make the default row irrelevant.
  have arc (C : List Row) (a : ℕ × ℕ) [d : Decidable (ArcOk C a)] :
      decide (ArcOk C a) = decide (a.1 < C.length ∧ a.2 < C.length ∧
        ∀ s ∈ (C.getD a.1 (0, [])).2, ∀ t ∈ (C.getD a.2 (0, [])).2, s.2 < t.2) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ArcOk]
    by_cases h : a.1 < C.length <;> by_cases k : a.2 < C.length <;> simp [h, k]
  unfold ArcOk at arc
  unfold instDecidableCheck Check RowOk Fits ArcOk
  simp only [Bool.decide_and, List.decide_forall_mem, aligned, chain, List.dropLast_eq_take,
    arc, ne_eq, decide_not, Bool.decide_or, Bool.decide_iff_dist, beq_eq_decide]
  fun_prop

open PolyRaw in
private theorem short {i : Instance} {σ : Task i.1 → ℕ} (hc : Check i (schedule i σ)) :
    (bitEncode (schedule i σ)).length ≤ (bitEncode i).length * (4 * (bitEncode i).length + 11) := by
  let n := (bitEncode i).length
  have hdata := (length_encode_snd_le i.1).trans (length_encode_fst_le i)
  have hjobs : (bitEncode i.1.2.1).length ≤ n := (length_encode_fst_le i.1.2).trans hdata
  have hd : (bitEncode i.1.2.2).length ≤ n := (length_encode_snd_le i.1.2).trans hdata
  -- Charge each row to the corresponding job, including its frame and its label.
  have bound {jobs rows} (h : List.Forall₂ (RowOk i.1.2.2) jobs rows)
      (labels : ∀ r ∈ rows, r.1.size ≤ n) :
      (bitEncode rows).length ≤ (bitEncode jobs).length * (4 * n + 11) := by
    induction h with
    | nil => simp [encode_nil]
    | @cons job r jobs rows hr _ ih =>
      have ht := ih fun s hs => labels s (List.mem_cons_of_mem _ hs)
      have hl := labels r List.mem_cons_self
      have hfit := hr.2.2.2
      have hlen := hfit.length_eq.symm.le.trans (length_le_encode_list job)
      have hs : (bitEncode r.2).length ≤ (bitEncode job).length * (4 * n + 11) := by
        refine (length_encode_list_le _ (n + 5) ?_).trans (Nat.mul_le_mul hlen (by omega))
        intro s hmem
        obtain ⟨⟨k, hk⟩, rfl⟩ := List.get_of_mem hmem
        obtain ⟨-, -, hp, he, htime⟩ := hfit.get (hfit.length_eq.symm ▸ hk) hk
        rw [length_encode_prod, ← he]
        have hp' := length_encode_nat_mono (Nat.le_of_lt_succ hp)
        have ht' := (length_encode_nat_mono htime.le).trans hd
        have : (bitEncode (2 : ℕ)).length = 2 := by decide
        omega
      simp only [encode_cons, List.length_append, length_delimit, length_encode_prod r,
        BinaryNatEncoding.length_bitEncode, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
  refine (bound hc.2.2.1 ?_).trans (Nat.mul_le_mul_right _ hjobs)
  intro r hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans
    (j.isLt.le.trans ((length_le_encode_list _).trans hjobs))

/-- **JOB SHOP J2|chains;p_ij=1|Cmax belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoProcessorUnitJobShopChains_mem_NP :
    twoProcessorUnitJobShopChainsDec ∈ Cslib.Complexity.NP := by
  have pairs := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have decPairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyCanonical Instance := polyCanonical_prod (polyCanonical_prod
    polyCanonical_nat (polyCanonical_prod (polyCanonical_list pairs) polyCanonical_nat)) pairs
  have decInst : PolyDecodable Instance := polyDecodable_prod (polyDecodable_prod
    polyDecodable_nat (polyDecodable_prod (polyDecodable_list decPairs) polyDecodable_nat)) decPairs
  refine mem_NP_of_polyRaw inst decInst
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat pairs))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat decPairs))
    (P := fun i => WellFormed i ∧ TwoProcessorUnitJobShopChainsFeasible i) ?_ polyVerify
    (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 11)) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;> simp [twoProcessorUnitJobShopChainsDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨σ, hc⟩ := complete hw hf
    exact ⟨schedule i σ, decide_eq_true hc, by simpa using short hc⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains
