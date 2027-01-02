/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# NP membership for two-processor tree precedence scheduling

The certificate is the list of the start times of the tasks. The check `check` asks that the
instance is well formed (`shape`) and that the start times form a schedule of weighted completion
time at most `K` that obeys the precedence constraints (`timing`). It counts the running tasks only
at the start times: when some task runs at a time `u`, every task running at `u` still runs at the
latest start time among them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime

open SchedulingToMinimizeWeightedCompletionTime (taskLength running weightedCompletionTime)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
  (PolyDecodable polyDecodable_list polyDecodable_nat polyDecodable_prod)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private abbrev Inst := TwoProcessorTreePrecedenceCompletionTimeInstance
private abbrev Cert := List ℕ

/-! ### The check on decoded instances -/

-- The listed pairs `(a, b)` for which no `c` has both `(a, c)` and `(c, b)` listed.
private def covers (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.filter fun p => E.all fun q => !decide (q.1 = p.1) || !decide ((q.2, p.2) ∈ E)

-- The test that the instance is well formed.
private def shape (i : Inst) : Bool :=
  decide (i.1 = 2) && decide (0 < i.2.2.1) &&
    i.2.1.all (fun p => decide (0 < p.1) && decide (0 < p.2) &&
      i.2.1.all fun q => decide (p.2 = q.2)) &&
    i.2.2.2.all (fun p => decide (p.1 < i.2.1.length) && decide (p.2 < i.2.1.length)) &&
    i.2.2.2.all (fun p => !decide (p.1 = p.2) &&
      i.2.2.2.all fun q => !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ i.2.2.2)) &&
    ((covers i.2.2.2).all (fun p => (covers i.2.2.2).all fun q =>
        !decide (p.1 = q.1) || decide (p.2 = q.2)) ||
      (covers i.2.2.2).all (fun p => (covers i.2.2.2).all fun q =>
        !decide (p.2 = q.2) || decide (p.1 = q.1)))

-- The number of tasks running at time `u`, for start times `s` and tasks `(length, weight)`.
private def load (s : Cert) (l : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  ((s.zip l).map fun p => if p.1 ≤ u ∧ u < p.1 + p.2.1 then 1 else 0).sum

-- The test that the start times obey the capacity, the precedence constraints and the bound `K`.
private def timing (i : Inst) (s : Cert) : Bool :=
  s.all (fun u => decide (load s i.2.1 u ≤ i.1)) &&
    i.2.2.2.all (fun p =>
      decide (s.getD p.1 0 + (i.2.1.getD p.1 (0, 0)).1 ≤ s.getD p.2 0)) &&
    decide (((s.zip i.2.1).map fun p => (p.1 + p.2.1) * p.2.2).sum ≤ i.2.2.1)

-- The check of start times `s`: the instance is well formed, and `s` has one entry per task and
-- passes `timing`.
private def check (i : Inst) (s : Cert) : Bool :=
  shape i && decide (s.length = i.2.1.length) && timing i s

-- The zip of two raw polynomial-time maps to lists is raw polynomial-time.
@[local fun_prop]
private theorem polyZip {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → List β} {g : α → List γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => (f a).zip (g a) :=
  PolyRaw.comp (hf.pair hg) PolyRaw.zip

private theorem polyCheck : PolyRaw fun z : Inst × Cert => check z.1 z.2 := by
  simp only [check, shape, timing, covers, load]
  fun_prop

/-! ### Correctness of the check -/

variable {i : Inst}

-- When every listed pair names two tasks, `covers` lists the immediate predecessor pairs.
private theorem mem_covers (hr : ∀ p ∈ i.2.2.2, p.1 < i.2.1.length ∧ p.2 < i.2.1.length)
    (a b : Task i) : ((a : ℕ), (b : ℕ)) ∈ covers i.2.2.2 ↔ ImmediatePredecessor i a b := by
  simp only [covers, List.mem_filter, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  refine and_congr Iff.rfl ⟨fun h c hc => ?_, fun h q hq => ?_⟩
  · exact (h _ hc.1).elim (· rfl) (· hc.2)
  · by_contra! hn
    exact h ⟨q.2, (hr q hq).2⟩ ⟨show ((a : ℕ), q.2) ∈ _ from hn.1 ▸ hq, hn.2⟩

private theorem shape_iff : shape i = true ↔ WellFormed i := by
  simp only [shape, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or]
  constructor
  · rintro ⟨⟨⟨⟨⟨hm, hk⟩, hp⟩, hr⟩, ho⟩, ht⟩
    exact ⟨⟨hm.symm ▸ Nat.two_pos, fun p h => (hp p h).1, hk⟩, hm, fun p h => (hp p h).2, hr,
      { irrefl := fun a h => (ho _ h).1 rfl, trans := fun a b c h h' => (ho _ h).2 _ h' rfl },
      ht.imp (fun h t a b ha hb => Fin.ext
        (h _ ((mem_covers hr _ _).2 ha) _ ((mem_covers hr _ _).2 hb) rfl))
        fun h t a b ha hb => Fin.ext
          (h _ ((mem_covers hr _ _).2 ha) _ ((mem_covers hr _ _).2 hb) rfl)⟩
  · rintro ⟨⟨-, hp, hk⟩, hm, he, hr, ho, ht⟩
    have hc (p) (h : p ∈ covers i.2.2.2) : ∃ a b : Task i, (↑a, ↑b) = p ∧
        ImmediatePredecessor i a b :=
      have hb := hr p (List.mem_of_mem_filter h)
      ⟨⟨p.1, hb.1⟩, ⟨p.2, hb.2⟩, rfl, (mem_covers hr ⟨p.1, hb.1⟩ ⟨p.2, hb.2⟩).1 h⟩
    refine ⟨⟨⟨⟨⟨hm, hk⟩, fun p h => ⟨hp p h, he p h⟩⟩, hr⟩, ?_⟩, ht.imp (fun h p hp q hq e => ?_)
      fun h p hp q hq e => ?_⟩
    · rintro ⟨a, b⟩ h
      refine ⟨?_, ?_⟩
      · rintro (rfl : a = b)
        exact ho.irrefl ⟨a, (hr _ h).1⟩ h
      · rintro ⟨_, c⟩ h' (rfl : b = _)
        exact ho.trans ⟨a, (hr _ h).1⟩ ⟨b, (hr _ h).2⟩ ⟨c, (hr _ h').2⟩ h h'
    all_goals
      obtain ⟨a, b, rfl, ha⟩ := hc p hp
      obtain ⟨c, d, rfl, hb⟩ := hc q hq
      obtain rfl := Fin.ext e
      exact congrArg Fin.val (h _ _ _ ha hb)

-- For a schedule `σ`, the zip of the start times with the tasks lists both per task.
private theorem zip_ofFn (σ : Task i → ℕ) :
    (List.ofFn σ).zip i.2.1 = List.ofFn fun t => (σ t, i.2.1.get t) :=
  List.ext_getElem (by simp) (by simp)

private theorem load_ofFn (σ : Task i → ℕ) (u : ℕ) :
    load (List.ofFn σ) i.2.1 u = (running (toParent i) σ u).card := by
  rw [load, zip_ofFn, List.map_ofFn, List.sum_ofFn, running, Finset.card_filter]
  rfl

-- The tasks running at `u` all run at the latest start time among them.
private theorem capacity_iff (σ : Task i → ℕ) (m : ℕ) :
    (∀ t, (running (toParent i) σ (σ t)).card ≤ m) ↔ ∀ u, (running (toParent i) σ u).card ≤ m := by
  refine ⟨fun h u => ?_, fun h t => h _⟩
  rcases (running (toParent i) σ u).eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ σ hne
  refine (Finset.card_le_card fun k hk => ?_).trans (h j)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmax k hk,
    (Finset.mem_filter.1 hj).2.1.trans_lt (Finset.mem_filter.1 hk).2.2⟩

-- When every listed pair names two tasks, `timing` accepts the start times of `σ` exactly when `σ`
-- is a feasible schedule.
private theorem timing_iff (hr : ∀ p ∈ i.2.2.2, p.1 < i.2.1.length ∧ p.2 < i.2.1.length)
    (σ : Task i → ℕ) : timing i (List.ofFn σ) = true ↔
      (∀ u, (running (toParent i) σ u).card ≤ i.1) ∧
        (∀ a b, Prec i a b → σ a + taskLength (toParent i) a ≤ σ b) ∧
        weightedCompletionTime (toParent i) σ ≤ i.2.2.1 := by
  simp only [timing, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc,
    List.forall_mem_ofFn_iff, load_ofFn, capacity_iff, zip_ofFn, List.map_ofFn, List.sum_ofFn]
  refine and_congr Iff.rfl (and_congr ⟨fun h a b hab => ?_, fun h p hp => ?_⟩ Iff.rfl)
  · simpa [taskLength] using h _ hab
  · simpa [taskLength, hr p hp] using h ⟨p.1, (hr p hp).1⟩ ⟨p.2, (hr p hp).2⟩ hp

private theorem check_sound {s : Cert} (h : check i s = true) :
    WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hl⟩, ht⟩ := h
  have hw := shape_iff.1 hs
  have he : s = List.ofFn fun t : Task i => s.get (t.cast hl.symm) :=
    List.ext_getElem (by simpa using hl) (by simp)
  rw [he] at ht
  exact ⟨hw, _, (timing_iff hw.2.2.2.1 _).1 ht⟩

-- The certificate of a well-formed yes-instance: the start times of a feasible schedule.
private theorem check_complete (hw : WellFormed i)
    (hy : TwoProcessorTreePrecedenceCompletionTimeFeasible i) :
    ∃ s : Cert, check i s = true ∧
      (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨σ, hσ⟩ := hy
  refine ⟨List.ofFn σ, ?_, (list_nat_encode_length_le _ i.2.2.1.size fun a ha => ?_).trans ?_⟩
  · simp [check, shape_iff.2 hw, (timing_iff hw.2.2.2.1 σ).2 hσ]
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ha
    refine Nat.size_le_size (le_trans ?_ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)).trans hσ.2.2))
    exact (Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_right _ (hw.1.2.1 _ (List.get_mem _ t)).2)
  · have hn := PolyRaw.length_le_encode_list i.2.1
    have hi : (bitEncode i).length = 2 * i.1.size + 1 + (2 * (bitEncode i.2.1).length + 1 +
        (2 * i.2.2.1.size + 1 + (bitEncode i.2.2.2).length)) := by simp [PolyRaw.encode_prod]
    exact Nat.mul_le_mul (by simp; omega) (by omega)

/-- **TWO-PROCESSOR TREE-PRECEDENCE SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorTreePrecedenceCompletionTime_mem_NP :
    twoProcessorTreePrecedenceCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  have hp : PolyCanonical (List (ℕ × ℕ)) :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hp' : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hp
      (polyCanonical_prod polyCanonical_nat hp)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp'
      (polyDecodable_prod polyDecodable_nat hp')))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i) (fun x => ?_)
    polyCheck (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i h => by simpa using check_complete h.1 h.2
  unfold twoProcessorTreePrecedenceCompletionTimeDec
  cases bitDecode (α := Inst) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime
