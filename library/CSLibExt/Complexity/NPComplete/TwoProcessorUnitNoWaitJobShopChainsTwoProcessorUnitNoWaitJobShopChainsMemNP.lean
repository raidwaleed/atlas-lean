/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NP membership for two-processor unit-time no-wait job shops with chains

`twoProcessorUnitNoWaitJobShopChains_mem_NP` uses a list of start times, one for each job. Without
waits and with unit lengths, the task at position `k` of a job starts `k` after the job, so these
times fix the schedule. The check asks that all jobs are nonempty and that the first job of every
precedence arc finishes no later than the second one starts. The start times then strictly increase
along the arcs, which rules out cycles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open JobShopScheduling (Task taskLength taskProcessor)

private abbrev Instance := TwoProcessorUnitNoWaitJobShopChainsInstance

private abbrev job (i : Instance) (j : ℕ) := i.1.2.1.getD j []

-- The check of a list `s` of job start times, where a job that `s` leaves out starts at `0`.
-- The last condition asks that two tasks on the same processor, at position `k` of job `j` and at
-- position `k'` of job `j'`, do not directly follow each other in one job, and that they start at
-- different times unless they belong to the same job.
private abbrev Valid (i : Instance) (s : List ℕ) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧
  (∀ l ∈ i.1.2.1, l ≠ [] ∧ ∀ t ∈ l, t.1 = 1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 2) ∧
  (∀ a ∈ i.2, (a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length) ∧
    s.getD a.1 0 + (job i a.1).length ≤ s.getD a.2 0 ∧
    ∀ b ∈ i.2, (a.1 = b.1 → a = b) ∧ (a.2 = b.2 → a = b)) ∧
  ∀ j ∈ List.range i.1.2.1.length, s.getD j 0 + (job i j).length ≤ i.1.2.2 ∧
    ∀ k ∈ List.range (job i j).length,
    ∀ j' ∈ List.range i.1.2.1.length, ∀ k' ∈ List.range (job i j').length,
      ((job i j).getD k (0, 0)).2 = ((job i j').getD k' (0, 0)).2 →
        ¬ (j = j' ∧ k + 1 = k') ∧ (s.getD j 0 + k = s.getD j' 0 + k' → j = j')

attribute [local fun_prop] PolyRaw.le in
private theorem polyValid : PolyRaw fun z : Instance × List ℕ => decide (Valid z.1 z.2) := by
  have imp (p q : Prop) [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  simp only [Valid, job, Bool.decide_and, List.decide_forall_mem, imp, ne_eq, decide_not]
  fun_prop

-- The last condition of `Valid i s`, for two tasks of `i` on the same processor.
private theorem valid_tasks {i : Instance} {s : List ℕ} (h : Valid i s) (t t' : Task i.1)
    (hp : taskProcessor i.1 t = taskProcessor i.1 t') :
    ¬ (t.1.val = t'.1 ∧ t.2.val + 1 = t'.2) ∧
      (s.getD t.1 0 + t.2 = s.getD t'.1 0 + t'.2 → t.1.val = t'.1) := by
  refine (h.2.2.2.2 t.1 ?_).2 t.2 ?_ t'.1 ?_ t'.2 ?_ ?_ <;> simp_all [taskProcessor]

-- An instance with an accepted list of start times is well formed and feasible.
private theorem sound (i : Instance) (s : List ℕ) (h : Valid i s) :
    WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsFeasible i := by
  have ht := valid_tasks h
  obtain ⟨hm, hd, hj, ha, hr⟩ := h
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    ((hj _ (List.get_mem _ _)).2 _ (List.get_mem _ _)).1
  have len (j : Fin i.1.2.1.length) : job i j = i.1.2.1.get j := by simp
  have arc (j l) (e : Arc i j l) : s.getD j 0 + (i.1.2.1.get j).length ≤ s.getD l 0 :=
    len j ▸ (ha _ e).2.1
  have lt (j l) (e : Arc i j l) : s.getD j 0 < s.getD l 0 :=
    (Nat.lt_add_of_pos_right (List.length_pos_iff.2 (hj _ (List.get_mem _ j)).1)).trans_le
      (arc j l e)
  refine ⟨⟨⟨by omega, fun l hl => (hj l hl).1, fun l hl t h => hm ▸ ((hj l hl).2 t h).2,
    fun l hl => ?_, hd⟩, hm, fun l hl t h => ((hj l hl).2 t h).1, fun a h => (ha a h).1,
    fun a h b g => ((ha a h).2.2 b g).1, fun a h b g => ((ha a h).2.2 b g).2, fun j hc => ?_⟩,
    fun t => s.getD t.1 0 + t.2, fun t u hp e => ?_, fun t u _ e => (unit u).symm ▸ e,
    fun j k l e => ?_, fun j k e => ?_, fun j l e k m hk hl => ?_⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hl
    exact List.isChain_iff_getElem.2 fun k hk hp =>
      (ht ⟨j, ⟨k, by omega⟩⟩ ⟨j, ⟨k + 1, hk⟩⟩ hp).1 ⟨rfl, rfl⟩
  · exact lt_irrefl _ (hc.trans_induction_on
      (motive := fun {j l} _ => s.getD j.val 0 < s.getD l.val 0) (lt _ _) fun _ _ => lt_trans)
  · obtain ⟨j, k⟩ := t
    obtain ⟨l, m⟩ := u
    obtain rfl : j = l := Fin.ext ((ht _ _ hp).2 e)
    exact congrArg (Sigma.mk j) (Fin.ext (Nat.add_left_cancel e))
  all_goals rw [unit]; dsimp only
  · omega
  · have := (hr j (List.mem_range.2 j.isLt)).1
    rw [len] at this
    omega
  · have := arc j l e
    omega

-- A well-formed feasible instance whose encoding has `X` bits has an accepted list of start times
-- whose encoding has at most `X (2 X + 1)` bits.
private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : TwoProcessorUnitNoWaitJobShopChainsFeasible i) : ∃ s, Valid i s ∧
      (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨⟨-, hn, hp, hc, hd⟩, hm, hu, hb, ht, hh, -⟩ := hw
  obtain ⟨σ, hi, -, hw, he, ha⟩ := hf
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    hu _ (List.get_mem _ _) _ (List.get_mem _ _)
  have pos (j : Fin i.1.2.1.length) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_iff.2 (hn _ (List.get_mem _ j))
  let s : List ℕ := List.ofFn fun j => σ ⟨j, 0, pos j⟩
  have hs (j : Fin i.1.2.1.length) : s.getD j 0 = σ ⟨j, 0, pos j⟩ := by simp [s]
  have time : ∀ t : Task i.1, s.getD t.1 0 + t.2 = σ t := by
    rintro ⟨j, k, hk⟩
    induction k with
    | zero => exact hs j
    | succ k ih =>
      rw [hw j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, unit, ← ih (by omega)]
      rfl
  have last (j : Fin i.1.2.1.length) : ∃ k : Fin (i.1.2.1.get j).length,
      k.1 + 1 = (i.1.2.1.get j).length ∧
        s.getD j 0 + (i.1.2.1.get j).length = σ ⟨j, k⟩ + taskLength i.1 ⟨j, k⟩ := by
    have h := Nat.sub_add_cancel (pos j)
    exact ⟨⟨_, Nat.sub_one_lt (pos j).ne'⟩, h, by rw [unit, ← time, Nat.add_assoc, h]⟩
  have due (j : Fin i.1.2.1.length) : s.getD j 0 + (i.1.2.1.get j).length ≤ i.1.2.2 := by
    obtain ⟨k, hk, e⟩ := last j
    exact e.trans_le (he j k hk)
  have len (j : Fin i.1.2.1.length) : job i j = i.1.2.1.get j := by simp
  refine ⟨s, ⟨hm, hd, fun l hl => ⟨hn l hl, fun t h => ⟨hu l hl t h, hm ▸ hp l hl t h⟩⟩,
    fun a h => ⟨hb a h, ?_, fun b g => ⟨ht a h b g, hh a h b g⟩⟩, fun j hj => ?_⟩, ?_⟩
  · obtain ⟨k, hk, e⟩ := last ⟨a.1, (hb a h).1⟩
    rw [len ⟨a.1, (hb a h).1⟩, e, hs ⟨a.2, (hb a h).2⟩]
    exact ha ⟨a.1, _⟩ ⟨a.2, _⟩ h k _ hk rfl
  · lift j to Fin i.1.2.1.length using List.mem_range.1 hj
    rw [len]
    refine ⟨due j, fun k hk l hl m hm' hp => ?_⟩
    lift l to Fin i.1.2.1.length using List.mem_range.1 hl
    rw [len] at hm' hp
    lift k to Fin (i.1.2.1.get j).length using List.mem_range.1 hk
    lift m to Fin (i.1.2.1.get l).length using List.mem_range.1 hm'
    replace hp : taskProcessor i.1 ⟨j, k⟩ = taskProcessor i.1 ⟨l, m⟩ := by
      simpa [taskProcessor] using hp
    refine ⟨fun ⟨e, f⟩ => ?_, fun e => ?_⟩
    · obtain rfl := Fin.ext e
      obtain ⟨_, hm⟩ := m
      subst f
      exact List.isChain_iff_getElem.1 (hc _ (List.get_mem _ j)) k hm hp
    · exact congrArg (fun t => t.1.val)
        (hi ⟨j, k⟩ ⟨l, m⟩ hp (by rw [← time, ← time]; exact e))
  · have hJ := (PolyRaw.length_encode_snd_le i.1).trans (PolyRaw.length_encode_fst_le i)
    refine (PolyRaw.length_encode_list_le s _ (List.forall_mem_ofFn_iff.2 fun j =>
      (PolyRaw.length_encode_nat_mono ?_).trans
        ((PolyRaw.length_encode_snd_le i.1.2).trans hJ))).trans (Nat.mul_le_mul_right _ ?_)
    · exact hs j ▸ (Nat.le_add_right _ _).trans (due j)
    · simpa [s] using (PolyRaw.length_le_encode_list i.1.2.1).trans
        ((PolyRaw.length_encode_fst_le i.1.2).trans hJ)

/-- **TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING WITH CHAINS belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitNoWaitJobShopChains_mem_NP :
    twoProcessorUnitNoWaitJobShopChainsDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_prod c c)
  have dl := polyDecodable_list (polyDecodable_prod d d)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list cl) c)) cl)
    (polyDecodable_prod (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list dl) d)) dl)
    (polyCanonical_list c) (polyDecodable_list d)
    (P := fun i => WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsFeasible i)
    (fun x => ?_) polyValid (fun i s h => sound i s (of_decide_eq_true h))
    (Polynomial.X * (2 * Polynomial.X + 1)) (fun i h => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [twoProcessorUnitNoWaitJobShopChainsDec, hx]
  · obtain ⟨s, hs, hl⟩ := complete h.1 h.2
    exact ⟨s, decide_eq_true hs, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains
