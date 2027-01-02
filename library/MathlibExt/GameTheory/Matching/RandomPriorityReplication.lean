/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import MathlibExt.GameTheory.Matching.ProbabilisticSerial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Sequences

/-!
# Random priority and the probabilistic serial mechanism in large replications

Throughout: `Θ` is a finite nonempty set of agent types, each with a strict ranking of the finite
nonempty set `O` of object types. The `q`-fold replication has `q * m θ` agents of each type `θ` and
`q * s a` copies of each object type `a`, with positive integers `m θ`, `s a` and `q`. An agent that
gets no object gets `none`, which every agent ranks last and which never runs out.

## Main definitions

* `priorityState`, `randomPriority`: the agents come in an order and take the best type that is
  left; the share of an agent is the probability that it gets the type if all orders are equally
  likely.
* `Agents`, `withNone`, `economy`: the agents, the preferences with `none`, and the supplies of the
  replications.

## Main results

* `tendsto_iSup_abs_sub`: both mechanisms treat agents of the same type equally, and the maximum
  absolute difference between their shares, over all agents and object types, tends to `0` as `q`
  tends to infinity.

## References

* Y.-K. Che and F. Kojima, "Asymptotic Equivalence of Probabilistic Serial and Random Priority
  Mechanisms", Econometrica 78(5) (2010), 1625–1672 (not read; unverified).
-/

@[expose] public section

open Finset Filter Topology MathlibExt.Order MathlibExt.GameTheory.Matching.RandomAssignment
  MathlibExt.GameTheory.Matching.ProbabilisticSerial
open scoped NNReal

namespace MathlibExt.GameTheory.Matching.RandomPriorityReplication

/-! ### Times at which the object types run out -/

section Clearing

variable {Θ A : Type*} [Fintype Θ] [Fintype A]

open Classical in
-- The time `1` is used for a type that does not run out before the time `1`. If the type `b` is
-- available up to the time `T b`, for each `b`, this is the length of the time in which `a` is the
-- best available type for the preference `r`.
private noncomputable def share (r : StrictTotalOrder A) (T : A → ℝ≥0) (a : A) : ℝ≥0 :=
  T a - (univ.filter fun b => r.lt b a).sup T

-- The times `T` clear the market up to an error `η`: if there are `w θ` agents of each type `θ`,
-- the use of `a` is at most `s a + η` and, if `T a < 1`, at least `s a - η`.
private def IsClearing (pr : Θ → StrictTotalOrder A) (w : Θ → ℝ≥0) (s : A → ℝ≥0) (η : ℝ≥0)
    (T : A → ℝ≥0) : Prop :=
  (∀ a, T a ≤ 1) ∧ (∀ a, ∑ θ, w θ * share (pr θ) T a ≤ s a + η) ∧
    ∀ a, T a < 1 → s a ≤ ∑ θ, w θ * share (pr θ) T a + η

variable {pr : Θ → StrictTotalOrder A} {w : Θ → ℝ≥0} {s : A → ℝ≥0}

private theorem not_clearing_of_lt (hw : ∀ θ, 0 < w θ) (hs : ∀ a, 0 < s a) {T T' : A → ℝ≥0}
    (hT : IsClearing pr w s 0 T) (hT' : IsClearing pr w s 0 T') {a : A} (ha : T a < T' a)
    (hmin : ∀ b, T b ≠ T' b → T a ≤ min (T b) (T' b)) : False := by
  classical
  have h1 (b : A) (hb : T b < T a) : T' b = T b := by
    by_contra h
    exact hb.not_ge ((hmin b (Ne.symm h)).trans (min_le_left _ _))
  have hle (θ : Θ) : share (pr θ) T a ≤ share (pr θ) T' a ∧
      (0 < share (pr θ) T a → share (pr θ) T a < share (pr θ) T' a) := by
    by_cases h : (univ.filter fun b => (pr θ).lt b a).sup T < T a
    · have h2 : (univ.filter fun b => (pr θ).lt b a).sup T' =
          (univ.filter fun b => (pr θ).lt b a).sup T :=
        sup_congr rfl fun b hb => h1 b ((le_sup (f := T) hb).trans_lt h)
      have h3 : share (pr θ) T a < share (pr θ) T' a := by
        unfold share
        rw [h2]
        exact tsub_lt_tsub_right_of_le h.le ha
      exact ⟨h3.le, fun _ => h3⟩
    · have h2 : share (pr θ) T a = 0 := tsub_eq_zero_of_le (not_lt.1 h)
      rw [h2]
      exact ⟨zero_le, fun h3 => absurd h3 (lt_irrefl _)⟩
  have hsum : s a ≤ ∑ θ, w θ * share (pr θ) T a := by
    simpa using hT.2.2 a (ha.trans_le (hT'.1 a))
  have hsum' : ∑ θ, w θ * share (pr θ) T' a ≤ s a := by simpa using hT'.2.1 a
  obtain ⟨θ, -, hθ⟩ := exists_ne_zero_of_sum_ne_zero ((hs a).trans_le hsum).ne'
  have hθ' : 0 < share (pr θ) T a := pos_iff_ne_zero.2 (right_ne_zero_of_mul hθ)
  refine (hsum'.trans hsum).not_gt (sum_lt_sum (fun θ _ => ?_) ⟨θ, mem_univ θ, ?_⟩)
  · exact mul_le_mul_right (hle θ).1 _
  · exact mul_lt_mul_of_pos_left ((hle θ).2 hθ') (hw θ)

-- The clearing times are unique.
private theorem clearing_unique (hw : ∀ θ, 0 < w θ) (hs : ∀ a, 0 < s a) {T T' : A → ℝ≥0}
    (hT : IsClearing pr w s 0 T) (hT' : IsClearing pr w s 0 T') : T = T' := by
  classical
  by_contra hne
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hne
  obtain ⟨a, ha, hmin⟩ := (univ.filter fun a => T a ≠ T' a).exists_min_image
    (fun a => min (T a) (T' a)) ⟨b, by simpa using hb⟩
  have ha' : T a ≠ T' a := by simpa using ha
  have hmin' (b : A) (hb : T b ≠ T' b) : min (T a) (T' a) ≤ min (T b) (T' b) :=
    hmin b (by simpa using hb)
  rcases ha'.lt_or_gt with h | h
  · refine not_clearing_of_lt hw hs hT hT' h fun b hb => ?_
    simpa [min_eq_left h.le] using hmin' b hb
  · refine not_clearing_of_lt hw hs hT' hT h fun b hb => ?_
    have h1 := hmin' b (Ne.symm hb)
    rwa [min_eq_right h.le, min_comm] at h1

private theorem continuous_share (r : StrictTotalOrder A) (a : A) :
    Continuous fun T : A → ℝ≥0 => share r T a := by
  unfold share
  refine (continuous_apply a).sub ?_
  exact Continuous.finset_sup_apply fun b _ => continuous_apply b

-- Times that nearly clear the market give nearly the same shares as the clearing times.
private theorem exists_share_close (hw : ∀ θ, 0 < w θ) (hs : ∀ a, 0 < s a) {T : A → ℝ≥0}
    (hT : IsClearing pr w s 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ T', IsClearing pr w s η T' →
      ∀ θ a, |(share (pr θ) T' a : ℝ) - share (pr θ) T a| ≤ ε := by
  by_contra hcon
  push Not at hcon
  choose T' hT' hfar using fun n : ℕ => hcon (1 / (n + 1)) (by positivity)
  obtain ⟨L, hL, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : A → ℝ≥0)) (b := 1)).tendsto_subseq
    (x := T') fun n => ⟨fun _ => zero_le, fun a => (hT' n).1 a⟩
  have hshare (θ : Θ) (a : A) : Tendsto (fun n => share (pr θ) (T' (φ n)) a) atTop
      (𝓝 (share (pr θ) L a)) := ((continuous_share (pr θ) a).tendsto L).comp hlim
  have hsum (a : A) : Tendsto (fun n => ∑ θ, w θ * share (pr θ) (T' (φ n)) a) atTop
      (𝓝 (∑ θ, w θ * share (pr θ) L a)) :=
    tendsto_finsetSum _ fun θ _ => (hshare θ a).const_mul _
  have hη : Tendsto (fun n => (1 / ((φ n : ℕ) + 1) : ℝ≥0)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp hφ.tendsto_atTop
  have hLc : IsClearing pr w s 0 L := by
    refine ⟨hL.2, fun a => ?_, fun a ha => ?_⟩
    · exact le_of_tendsto_of_tendsto (hsum a) (hη.const_add _)
        (.of_forall fun n => (hT' (φ n)).2.1 a)
    · have h1 : ∀ᶠ n in atTop, T' (φ n) a < 1 :=
        (((continuous_apply a).tendsto L).comp hlim).eventually_lt_const ha
      exact le_of_tendsto_of_tendsto tendsto_const_nhds ((hsum a).add hη)
        (h1.mono fun n hn => (hT' (φ n)).2.2 a hn)
  have hclose : ∀ᶠ n in atTop, ∀ θ a, |(share (pr θ) (T' (φ n)) a : ℝ) - share (pr θ) T a| < ε := by
    rw [eventually_all]
    intro θ
    rw [eventually_all]
    intro a
    have h1 := (((NNReal.continuous_coe.tendsto _).comp (hshare θ a)).sub_const
      (share (pr θ) T a : ℝ)).abs
    rw [clearing_unique hw hs hT hLc, sub_self, abs_zero] at h1
    rw [clearing_unique hw hs hT hLc]
    exact h1.eventually_lt_const hε
  obtain ⟨n, hn⟩ := hclose.exists
  obtain ⟨θ, a, h⟩ := hfar (φ n)
  exact h.not_gt (hn θ a)

end Clearing

/-! ### The probabilistic serial mechanism -/

section Serial

variable {N A : Type*} [Fintype N] [Fintype A] {S : Supply N A} {pr : N → StrictTotalOrder A}

-- The state of the eating algorithm at the time `t`, in terms of the times at which the types run
-- out.
private def Inv (S : Supply N A) (pr : N → StrictTotalOrder A) (st : ℝ × (N → A → ℝ)) : Prop :=
  ∃ (t : ℝ≥0) (T : A → ℝ≥0), st.1 = t ∧ t ≤ 1 ∧ (∀ a, T a ≤ t) ∧
    (∀ a ∈ remaining S st.2, T a = t) ∧ (∀ i a, st.2 i a = share (pr i) T a) ∧
      ∀ a, ∑ i, st.2 i a ≤ S.quota a

private theorem mem_remaining {P : N → A → ℝ} {a : A} :
    a ∈ remaining S P ↔ ∑ i, P i a < S.quota a := by
  simp [remaining]

private theorem inv_eatingStep {st : ℝ × (N → A → ℝ)} (h : Inv S pr st) :
    Inv S pr (eatingStep S pr st) := by
  classical
  obtain ⟨t, T, ht, ht1, hTt, hTR, hP, hq⟩ := h
  set R := remaining S st.2 with hR
  set δ := stepLength S pr st.1 st.2 with hδ
  have hδ1 : δ ≤ 1 - st.1 := by
    rw [hδ, stepLength]
    exact min'_le _ _ (mem_insert_self _ _)
  have hgap (a : A) (ha : a ∈ R) (hn : 0 < eaters pr R a) :
      δ ≤ ((S.quota a : ℝ) - ∑ i, st.2 i a) / (eaters pr R a : ℝ) := by
    rw [hδ, stepLength]
    refine min'_le _ _ (mem_insert_of_mem ?_)
    rw [gaps]
    exact mem_image_of_mem _ (mem_filter.2 ⟨ha, hn⟩)
  have hδ0 : 0 ≤ δ := by
    rw [hδ, stepLength]
    refine le_min' _ _ _ fun y hy => ?_
    rcases mem_insert.1 hy with rfl | hy
    · rw [ht, sub_nonneg]
      exact_mod_cast ht1
    · rw [gaps] at hy
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
      exact div_nonneg (sub_nonneg.2 (hq a)) (Nat.cast_nonneg _)
  lift δ to ℝ≥0 using hδ0 with d hd
  have hstep1 : (eatingStep S pr st).1 = st.1 + d := by rw [eatingStep, hd]
  have hstep2 (i : N) (a : A) : (eatingStep S pr st).2 i a =
      st.2 i a + if IsFavorite (pr i) R a then (d : ℝ) else 0 := by
    simp only [eatingStep]
    rw [← hR, ← hδ]
  have hcol (a : A) : ∑ i, (eatingStep S pr st).2 i a = ∑ i, st.2 i a + eaters pr R a * d := by
    simp only [hstep2, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, eaters]
  refine ⟨t + d, fun a => if a ∈ R then t + d else T a, ?_, ?_, fun a => ?_, fun a ha => ?_,
    fun i a => ?_, fun a => ?_⟩
  · rw [hstep1, ht, NNReal.coe_add]
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  · dsimp only
    split_ifs
    · exact le_rfl
    · exact (hTt a).trans le_self_add
  · refine ite_eq_left ?_
    rw [mem_remaining, hcol] at ha
    rw [hR, mem_remaining]
    have : 0 ≤ (eaters pr R a : ℝ) * d := by positivity
    linarith
  · rw [hstep2, hP]
    unfold share
    set U := univ.filter fun b => (pr i).lt b a with hU
    dsimp only
    by_cases ha : a ∈ R
    · rw [ite_eq_left ha]
      by_cases hfav : IsFavorite (pr i) R a
      · -- All better types have run out.
        have h1 : U.sup (fun b => if b ∈ R then t + d else T b) = U.sup T := by
          refine sup_congr rfl fun b hb => ite_eq_right fun hbR => ?_
          have h2 : (pr i).lt b a := (mem_filter.1 hb).2
          have h3 : b ≠ a := fun h => (pr i).irrefl a (h ▸ h2)
          exact (pr i).irrefl a ((pr i).trans (hfav.2 b hbR h3) h2)
        have h4 : U.sup T ≤ t := Finset.sup_le fun b _ => hTt b
        rw [ite_eq_left hfav, h1, hTR a ha, ← NNReal.coe_add]
        congr 1
        exact tsub_add_eq_add_tsub h4
      · -- Some better type is available throughout this step.
        obtain ⟨b, hbR, hba⟩ : ∃ b ∈ R, (pr i).lt b a := by
          by_contra hcon
          push Not at hcon
          exact hfav ⟨ha, fun b hb hne => ((pr i).total hne).resolve_left (hcon b hb)⟩
        have hbU : b ∈ U := mem_filter.2 ⟨mem_univ b, hba⟩
        have h1 : T a ≤ U.sup T := by
          rw [hTR a ha, ← hTR b hbR]
          exact le_sup (f := T) hbU
        have h2 : t + d ≤ U.sup (fun b => if b ∈ R then t + d else T b) := by
          refine le_trans (le_of_eq ?_) (le_sup (f := fun b => if b ∈ R then t + d else T b) hbU)
          rw [ite_eq_left hbR]
        rw [ite_eq_right hfav, tsub_eq_zero_of_le h1, tsub_eq_zero_of_le h2, add_zero]
    · rw [ite_eq_right ha, ite_eq_right fun h => ha h.1, add_zero]
      congr 1
      by_cases h : ∃ b ∈ U, b ∈ R
      · obtain ⟨b, hbU, hbR⟩ := h
        have h1 : T a ≤ U.sup T :=
          (hTt a).trans (hTR b hbR ▸ le_sup (f := T) hbU)
        have h2 : T a ≤ U.sup (fun b => if b ∈ R then t + d else T b) := by
          refine le_trans ?_ (le_sup (f := fun b => if b ∈ R then t + d else T b) hbU)
          rw [ite_eq_left hbR]
          exact (hTt a).trans le_self_add
        rw [tsub_eq_zero_of_le h1, tsub_eq_zero_of_le h2]
      · push Not at h
        rw [sup_congr rfl fun b hb => ite_eq_right (h b hb)]
  · rw [hcol]
    rcases Nat.eq_zero_or_pos (eaters pr R a) with hn | hn
    · rw [hn, Nat.cast_zero, zero_mul, add_zero]
      exact hq a
    · have ha : a ∈ R := by
        have h1 := hn
        unfold eaters at h1
        obtain ⟨i, hi⟩ := card_pos.1 h1
        exact (mem_filter.1 hi).2.1
      have h1 := hgap a ha hn
      rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
      linarith

-- The probabilistic serial mechanism in terms of the times at which the types run out.
private theorem exists_probabilisticSerial_eq [Nonempty N] :
    ∃ T, IsClearing pr 1 (fun a => (S.quota a : ℝ≥0)) 0 T ∧
      ∀ i a, probabilisticSerial S pr i a = share (pr i) T a := by
  have hinv (k : ℕ) : Inv S pr (eatingState S pr k) := by
    induction k with
    | zero =>
      refine ⟨0, 0, rfl, zero_le_one, fun _ => le_rfl, fun _ _ => rfl, fun i a => ?_, fun a => ?_⟩
      · simp [eatingState, share]
      · simp [eatingState]
    | succ k ih =>
      rw [eatingState, Function.iterate_succ_apply']
      exact inv_eatingStep ih
  obtain ⟨t, T, ht, -, hTt, hTR, hP, hq⟩ := hinv (Fintype.card N)
  have ht1 : t = 1 := by
    have h1 := ((eatingState_card_and_isMechanism_probabilisticSerial S).1 pr ‹_›).1
    exact_mod_cast ht.symm.trans h1
  subst ht1
  have hsum (a : A) : ((∑ i, (1 : N → ℝ≥0) i * share (pr i) T a : ℝ≥0) : ℝ) =
      ∑ i, (eatingState S pr (Fintype.card N)).2 i a := by
    push_cast
    exact sum_congr rfl fun i _ => by rw [hP, Pi.one_apply, NNReal.coe_one, one_mul]
  refine ⟨T, ⟨hTt, fun a => ?_, fun a ha => ?_⟩, hP⟩
  · rw [add_zero, ← NNReal.coe_le_coe, hsum]
    exact hq a
  · rw [add_zero, ← NNReal.coe_le_coe, hsum]
    by_contra hcon
    exact ha.ne (hTR a (mem_remaining.2 (not_le.1 hcon)))

end Serial

/-! ### Random priority for a fixed order of the agents -/

section Priority

variable {N A : Type*} [Fintype N] [Fintype A]

open Classical in
-- For an order `e` of the agents, the amounts after the first `k` agents have come: each agent
-- takes one unit of the best type, for its preference, among the types that have not run out.
noncomputable def priorityState (S : Supply N A) (pr : N → StrictTotalOrder A)
    (e : Fin (Fintype.card N) ≃ N) : ℕ → N → A → ℝ
  | 0 => 0
  | k + 1 => fun i a => priorityState S pr e k i a +
      if (∃ h : k < Fintype.card N, e ⟨k, h⟩ = i) ∧
        IsFavorite (pr i) (remaining S (priorityState S pr e k)) a then 1 else 0

open Classical in
-- Random priority: the probability that the agent `i` gets the type `a` if all orders of the agents
-- are equally likely.
noncomputable def randomPriority (S : Supply N A) (pr : N → StrictTotalOrder A) (i : N) (a : A) :
    ℝ :=
  (∑ e : Fin (Fintype.card N) ≃ N, priorityState S pr e (Fintype.card N) i a) /
    (Fintype.card N).factorial

variable {S : Supply N A} {pr : N → StrictTotalOrder A} {e : Fin (Fintype.card N) ≃ N}

open Classical in
private theorem priorityState_succ (k : ℕ) (i : N) (a : A) :
    priorityState S pr e (k + 1) i a = priorityState S pr e k i a +
      if (∃ h : k < Fintype.card N, e ⟨k, h⟩ = i) ∧
        IsFavorite (pr i) (remaining S (priorityState S pr e k)) a then 1 else 0 := rfl

open Classical in
private theorem priorityState_eq (k : ℕ) (i : N) (a : A) :
    priorityState S pr e k i a = if (e.symm i : ℕ) < k ∧
      IsFavorite (pr i) (remaining S (priorityState S pr e (e.symm i))) a then 1 else 0 := by
  induction k with
  | zero => simp [priorityState]
  | succ k ih =>
    have h1 : (∃ h : k < Fintype.card N, e ⟨k, h⟩ = i) ↔ (e.symm i : ℕ) = k := by
      constructor
      · rintro ⟨h, rfl⟩
        simp
      · rintro rfl
        exact ⟨(e.symm i).2, by simp⟩
    rw [priorityState_succ, ih]
    simp only [h1]
    rcases lt_trichotomy (e.symm i : ℕ) k with h | h | h
    · simp [h, h.ne, h.trans k.lt_succ_self]
    · subst h
      simp
    · have h2 : ¬(e.symm i : ℕ) < k := h.not_gt
      have h3 : ¬(e.symm i : ℕ) < k + 1 := by lia
      simp [h2, h3, h.ne']

private theorem priorityState_mono {k l : ℕ} (h : k ≤ l) (i : N) (a : A) :
    priorityState S pr e k i a ≤ priorityState S pr e l i a := by
  classical
  rw [priorityState_eq, priorityState_eq]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1.trans_le h, h1.2⟩ h2
  · exact zero_le_one
  · exact le_rfl

private theorem sum_priorityState_le (k : ℕ) (a : A) :
    ∑ i, priorityState S pr e k i a ≤ S.quota a := by
  classical
  induction k with
  | zero => simp [priorityState]
  | succ k ih =>
    by_cases ha : a ∈ remaining S (priorityState S pr e k)
    · rw [mem_remaining] at ha
      obtain ⟨c, hc⟩ : ∃ c : ℕ, ∑ i, priorityState S pr e k i a = c := by
        simp only [priorityState_eq, sum_boole]
        exact ⟨_, rfl⟩
      have h1 : ∑ i, priorityState S pr e (k + 1) i a ≤ c + 1 := by
        simp only [priorityState_succ, sum_add_distrib, hc]
        refine add_le_add_right ?_ _
        rw [sum_boole]
        have h2 : #(univ.filter fun i => (∃ h : k < Fintype.card N, e ⟨k, h⟩ = i) ∧
            IsFavorite (pr i) (remaining S (priorityState S pr e k)) a) ≤ 1 := by
          refine card_le_one.2 fun i hi j hj => ?_
          obtain ⟨h3, h4⟩ := (mem_filter.1 hi).2.1
          obtain ⟨h5, h6⟩ := (mem_filter.1 hj).2.1
          rw [← h4, ← h6]
        exact_mod_cast h2
      rw [hc] at ha
      have h3 : c + 1 ≤ S.quota a := by exact_mod_cast ha
      exact h1.trans (by exact_mod_cast h3)
    · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ih
      rw [priorityState_succ, ite_eq_right fun h => ha h.2.1, add_zero]

-- For a fixed order, `K a` is the number of arrivals up to exhaustion of `a`, or the total number
-- of agents if it is never exhausted. An agent chooses the best type still available at its turn.
private theorem exists_steps (S : Supply N A) (pr : N → StrictTotalOrder A)
    (e : Fin (Fintype.card N) ≃ N) : ∃ K : A → ℕ, (∀ a, K a ≤ Fintype.card N) ∧
      (∀ i a, priorityState S pr e (Fintype.card N) i a = 1 ∧ (e.symm i : ℕ) < K a ∧
        (∀ b, (pr i).lt b a → K b ≤ e.symm i) ∨
        priorityState S pr e (Fintype.card N) i a = 0 ∧ ¬((e.symm i : ℕ) < K a ∧
          ∀ b, (pr i).lt b a → K b ≤ e.symm i)) ∧
      ∀ a, K a < Fintype.card N →
        (S.quota a : ℝ) ≤ ∑ i, priorityState S pr e (Fintype.card N) i a := by
  classical
  let R : ℕ → Finset A := fun k => remaining S (priorityState S pr e k)
  have hR {k l : ℕ} (h : k ≤ l) {a : A} (ha : a ∈ R l) : a ∈ R k := by
    rw [mem_remaining] at ha ⊢
    exact (sum_le_sum fun i _ => priorityState_mono h i a).trans_lt ha
  have hK (a : A) : ∃ K ≤ Fintype.card N, ∀ k < Fintype.card N, a ∈ R k ↔ k < K := by
    by_cases h : ∃ k, k < Fintype.card N ∧ a ∉ R k
    · refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun k hk => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
      · by_contra h2
        exact (Nat.find_spec h).2 (hR (not_lt.1 h2) h1)
      · by_contra h2
        exact Nat.find_min h h1 ⟨hk, h2⟩
    · push Not at h
      exact ⟨Fintype.card N, le_rfl, fun k hk => ⟨fun _ => hk, fun _ => h k hk⟩⟩
  choose K hKn hKR using hK
  refine ⟨K, hKn, fun i a => ?_, fun a ha => ?_⟩
  · have hi : (e.symm i : ℕ) < Fintype.card N := (e.symm i).2
    have h1 : IsFavorite (pr i) (R (e.symm i)) a ↔ (e.symm i : ℕ) < K a ∧
        ∀ b, (pr i).lt b a → K b ≤ e.symm i := by
      unfold IsFavorite
      rw [hKR a _ hi]
      refine and_congr_right fun _ => ⟨fun h b hb => ?_, fun h b hb hne => ?_⟩
      · by_contra h2
        have h3 : b ≠ a := fun h4 => (pr i).irrefl a (h4 ▸ hb)
        exact (pr i).irrefl a ((pr i).trans (h b ((hKR b _ hi).2 (not_le.1 h2)) h3) hb)
      · refine ((pr i).total hne).resolve_left fun h2 => ?_
        exact ((hKR b _ hi).1 hb).not_ge (h b h2)
    rw [priorityState_eq]
    by_cases h2 : IsFavorite (pr i) (R (e.symm i)) a
    · left
      exact ⟨ite_eq_left ⟨hi, h2⟩, h1.1 h2⟩
    · right
      exact ⟨ite_eq_right fun h3 => h2 h3.2, fun h3 => h2 (h1.2 h3)⟩
  · have h1 : a ∉ R (K a) := fun h => lt_irrefl _ ((hKR a _ ha).1 h)
    rw [mem_remaining, not_lt] at h1
    exact h1.trans (sum_le_sum fun i _ => priorityState_mono ha.le i a)

-- Relabelling agents while preserving preferences relabels the fixed-order allocation; averaging
-- over all orders gives equal shares for equal preferences.
private theorem priorityState_trans (f : N ≃ N) (hf : ∀ i, pr (f i) = pr i) (k : ℕ) (i : N)
    (a : A) :
    priorityState S pr (e.trans f) k (f i) a = priorityState S pr e k i a := by
  classical
  induction k generalizing i a with
  | zero => rfl
  | succ k ih =>
    have h1 : remaining S (priorityState S pr (e.trans f) k) =
        remaining S (priorityState S pr e k) := by
      ext b
      rw [mem_remaining, mem_remaining, ← Equiv.sum_comp f]
      simp only [ih]
    rw [priorityState_succ, priorityState_succ, ih, h1, hf]
    simp only [Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq]

open Classical in
private theorem sum_trans {M : Type*} [AddCommMonoid M] (f : N ≃ N)
    (F : (Fin (Fintype.card N) ≃ N) → M) :
    ∑ e : Fin (Fintype.card N) ≃ N, F (e.trans f) = ∑ e, F e :=
  Fintype.sum_bijective (fun e : Fin (Fintype.card N) ≃ N => e.trans f)
    ⟨fun e e' h => by
      ext x
      exact f.injective (Equiv.congr_fun h x), fun e => ⟨e.trans f.symm, by ext x; simp⟩⟩ _ _
    fun _ => rfl

private theorem randomPriority_eq_of_eq {i j : N} (h : pr i = pr j) (a : A) :
    randomPriority S pr i a = randomPriority S pr j a := by
  classical
  have hf (x : N) : pr (Equiv.swap i j x) = pr x := by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  unfold randomPriority
  rw [← sum_trans (Equiv.swap i j) fun e => priorityState S pr e (Fintype.card N) j a]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [← priorityState_trans (e := e) (Equiv.swap i j) hf _ i a, Equiv.swap_apply_left]

end Priority

/-! ### The first agents of a random order -/

section Sampling

variable {N : Type*} [Fintype N]

open Classical in
-- The number of agents of the set `H` among the first `k` agents of the order `e`.
private noncomputable def early (H : Finset N) (e : Fin (Fintype.card N) ≃ N) (k : ℕ) : ℝ :=
  ∑ i ∈ H, if (e.symm i : ℕ) < k then 1 else 0

private theorem sum_early_univ (e : Fin (Fintype.card N) ≃ N) {k : ℕ} (hk : k ≤ Fintype.card N) :
    early univ e k = k := by
  classical
  unfold early
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then (1 : ℝ) else 0), ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one]
  congr 1
  have h : (range (Fintype.card N)).filter (fun j => j < k) = range k := by
    ext j
    simp only [mem_filter, mem_range]
    lia
  rw [h, card_range]

open Classical in
-- The mean square deviation of the number of early agents in `H` from its mean is at most the
-- number of agents.
private theorem sum_sq_early_sub_le (H : Finset N) {k : ℕ} (hk : k ≤ Fintype.card N) :
    ∑ e : Fin (Fintype.card N) ≃ N, (early H e k - #H * k / Fintype.card N) ^ 2 ≤
      (Fintype.card N).factorial * Fintype.card N := by
  set n := Fintype.card N with hn
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have hN : IsEmpty N := Fintype.card_eq_zero_iff.1 (hn.symm.trans h0)
    have hH : H = ∅ := eq_empty_of_isEmpty H
    simp [hH, early]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h0
  let y : (Fin n ≃ N) → N → ℝ := fun e i => if (e.symm i : ℕ) < k then 1 else 0
  have hy (e) : ∑ i, y e i = k := sum_early_univ e hk
  have hyy (e) (i) : y e i * y e i = y e i := by
    simp only [y]
    split_ifs <;> simp
  have hcard : (Fintype.card (Fin n ≃ N) : ℝ) = n.factorial := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq rfl).symm, Fintype.card_fin]
  -- The probability that an agent is early.
  have h1 (i j : N) : ∑ e, y e i = ∑ e, y e j := by
    rw [← sum_trans (Equiv.swap i j) fun e => y e j]
    refine sum_congr rfl fun e _ => ?_
    have h2 : (e.trans (Equiv.swap i j)).symm j = e.symm i := by simp
    simp only [y, h2]
  have hA (i : N) : ∑ e, y e i = n.factorial * k / n := by
    rw [eq_div_iff hn0.ne']
    have h2 : ∑ j, ∑ e, y e j = n.factorial * k := by
      rw [sum_comm]
      simp only [hy, sum_const, card_univ, nsmul_eq_mul, hcard]
    rw [← h2, sum_congr rfl fun j _ => h1 j i, sum_const, card_univ, nsmul_eq_mul, mul_comm]
  -- The probability that two agents are early.
  have h2 (i j i' j' : N) (h : i ≠ j) (h' : i' ≠ j') :
      ∑ e, y e i * y e j = ∑ e, y e i' * y e j' := by
    let f : N ≃ N := (Equiv.swap i i').trans (Equiv.swap (Equiv.swap i i' j) j')
    have hfi : f i = i' := by
      simp only [f, Equiv.trans_apply, Equiv.swap_apply_left]
      refine Equiv.swap_apply_of_ne_of_ne (fun h3 => h ?_) h'
      have h4 := congrArg (Equiv.swap i i') h3
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at h4
    have hfj : f j = j' := by simp [f]
    rw [← sum_trans f fun e => y e i' * y e j']
    refine sum_congr rfl fun e _ => ?_
    simp only [y, ← hfi, ← hfj, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  have hB (i j : N) (h : i ≠ j) :
      (∑ e, y e i * y e j) * (n * (n - 1)) = n.factorial * (k * (k - 1)) := by
    have h3 : ∑ i', ∑ j' ∈ univ.erase i', ∑ e, y e i' * y e j' =
        (∑ e, y e i * y e j) * (n * (n - 1)) := by
      rw [sum_congr rfl fun i' _ => sum_congr rfl fun j' hj' =>
        h2 i' j' i j (ne_of_mem_erase hj').symm h]
      simp only [sum_const, card_univ, card_erase_of_mem (mem_univ _), nsmul_eq_mul]
      rw [← hn, Nat.cast_sub h0, Nat.cast_one]
      ring
    have h4 (e) : ∑ i', ∑ j' ∈ univ.erase i', y e i' * y e j' = k * (k - 1) := by
      have h5 (i') : ∑ j' ∈ univ.erase i', y e i' * y e j' = y e i' * k - y e i' := by
        rw [← mul_sum, sum_erase_eq_sub (mem_univ i'), hy, mul_sub, hyy]
      simp only [h5, sum_sub_distrib, ← sum_mul, hy]
      ring
    rw [← h3]
    have h6 : ∑ i', ∑ j' ∈ univ.erase i', ∑ e, y e i' * y e j' =
        ∑ e, ∑ i', ∑ j' ∈ univ.erase i', y e i' * y e j' := by
      rw [sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [sum_comm]
    rw [h6]
    simp only [h4, sum_const, card_univ, nsmul_eq_mul, hcard]
  set μ : ℝ := #H * k / n with hμ
  have hHn : (#H : ℝ) ≤ n := by exact_mod_cast card_le_univ H
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hS1 : ∑ e, early H e k = n.factorial * μ := by
    change ∑ e, ∑ i ∈ H, y e i = _
    rw [sum_comm, sum_congr rfl fun i _ => hA i, sum_const, nsmul_eq_mul, hμ]
    ring
  have hS2 : ∑ e, early H e k ^ 2 ≤ n.factorial * μ + n.factorial * μ ^ 2 := by
    have h3 (e) : early H e k ^ 2 =
        ∑ i ∈ H, y e i + ∑ i ∈ H, ∑ j ∈ H.erase i, y e i * y e j := by
      change (∑ i ∈ H, y e i) ^ 2 = _
      rw [sq, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← add_sum_erase H _ hi, hyy]
    simp only [h3, sum_add_distrib]
    refine add_le_add (le_of_eq hS1) ?_
    rw [sum_comm]
    have h4 : ∀ i ∈ H, ∑ e, ∑ j ∈ H.erase i, y e i * y e j ≤ n.factorial * μ ^ 2 / #H := by
      intro i hi
      have hH : 0 < #H := card_pos.2 ⟨i, hi⟩
      have hH' : (0 : ℝ) < #H := by exact_mod_cast hH
      rw [sum_comm, le_div_iff₀ hH']
      rcases (H.erase i).eq_empty_or_nonempty with h5 | ⟨j, hj⟩
      · rw [h5, sum_empty, zero_mul]
        positivity
      have hij := (ne_of_mem_erase hj).symm
      rw [sum_congr rfl fun j' hj' => h2 i j' i j (ne_of_mem_erase hj').symm hij, sum_const,
        card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub hH, Nat.cast_one]
      have h6 := hB i j hij
      have h7 : (1 : ℝ) < n := by
        have : 1 < n := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
        exact_mod_cast this
      have h8 : ∑ e, y e i * y e j = n.factorial * (k * (k - 1)) / (n * (n - 1)) := by
        rw [eq_div_iff (by nlinarith), h6]
      rw [h8, hμ]
      have h9 : (#H - 1 : ℝ) * (k * (k - 1)) * n ≤ #H * k ^ 2 * (n - 1) := by
        have h10 : (#H - 1 : ℝ) * n ≤ #H * (n - 1) := by linarith
        have h11 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h12 : (1 : ℝ) ≤ #H := by exact_mod_cast hH
        nlinarith [mul_nonneg h11 (sub_nonneg.2 h10), mul_nonneg (mul_nonneg h11 h11)
          (sub_nonneg.2 h10), mul_nonneg (mul_nonneg h11 hn0.le) (sub_nonneg.2 h12)]
      have h13 : (0 : ℝ) < n * (n - 1) := by nlinarith
      rw [← sub_nonneg]
      have h14 : (n.factorial : ℝ) * (#H * k / n) ^ 2 -
          (#H - 1) * (n.factorial * (k * (k - 1)) / (n * (n - 1))) * #H =
            n.factorial * #H * (#H * k ^ 2 * (n - 1) - (#H - 1) * (k * (k - 1)) * n) /
              (n ^ 2 * (n - 1)) := by
        have h15 : (n - 1 : ℝ) ≠ 0 := by linarith
        field_simp
      rw [h14]
      refine div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h9)) ?_
      exact mul_nonneg (by positivity) (by linarith)
    refine (sum_le_sum h4).trans ?_
    rw [sum_const, nsmul_eq_mul]
    rcases H.eq_empty_or_nonempty with h5 | h5
    · simp only [h5, card_empty, Nat.cast_zero, zero_mul]
      positivity
    · have hH' : (0 : ℝ) < #H := by exact_mod_cast card_pos.2 h5
      rw [mul_div_cancel₀ _ hH'.ne']
  have hexp : ∑ e, (early H e k - μ) ^ 2 =
      ∑ e, early H e k ^ 2 - 2 * μ * ∑ e, early H e k + n.factorial * μ ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum]
    congr 2
    exact sum_congr rfl fun e _ => by ring
  have hμn : μ ≤ n := by
    rw [hμ, div_le_iff₀ hn0]
    exact mul_le_mul hHn hkn (Nat.cast_nonneg _) hn0.le
  rw [hexp, hS1]
  have := mul_le_mul_of_nonneg_left hμn hfact.le
  linarith

private theorem early_mono (H : Finset N) (e : Fin (Fintype.card N) ≃ N) {k l : ℕ} (h : k ≤ l) :
    early H e k ≤ early H e l := by
  classical
  refine sum_le_sum fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_le h) h2
  · exact zero_le_one
  · exact le_rfl

open Classical in
-- A bound for the number of orders for which, for some of the sets `H θ` and some `k`, the number
-- of agents of `H θ` among the first `k` differs from its mean by more than `δ + n / J + 1`, where
-- `n` is the number of agents.
private theorem card_bad_mul_le {Θ : Type*} [Fintype Θ] (H : Θ → Finset N) {J : ℕ} (hJ : 0 < J)
    {δ : ℝ} (hδ : 0 < δ) :
    (#(univ.filter fun e : Fin (Fintype.card N) ≃ N => ∃ θ, ∃ k ≤ Fintype.card N,
      δ + (Fintype.card N / J + 1) < |early (H θ) e k - #(H θ) * k / Fintype.card N|) : ℝ) *
        δ ^ 2 ≤ Fintype.card Θ * (J + 2) * ((Fintype.card N).factorial * Fintype.card N) := by
  set n := Fintype.card N with hn
  let d := n / J + 1
  let g : ℕ → ℕ := fun j => min (j * d) n
  let B : Θ × Fin (J + 2) → Finset (Fin n ≃ N) := fun x =>
    univ.filter fun e => δ < |early (H x.1) e (g x.2) - #(H x.1) * (g x.2 : ℕ) / n|
  have hB (x) : (#(B x) : ℝ) * δ ^ 2 ≤ n.factorial * n := by
    refine le_trans ?_ (sum_sq_early_sub_le (H x.1) (min_le_right (x.2 * d) n))
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun e he => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ (B x)) fun e _ _ => sq_nonneg _)
    have h1 := (mem_filter.1 he).2
    rw [← sq_abs (early _ _ _ - _)]
    exact pow_le_pow_left₀ hδ.le h1.le 2
  have hsub : (univ.filter fun e : Fin n ≃ N => ∃ θ, ∃ k ≤ n,
      δ + (n / J + 1) < |early (H θ) e k - #(H θ) * k / n|) ⊆ univ.biUnion B := by
    intro e he
    obtain ⟨θ, k, hk, hlt⟩ := (mem_filter.1 he).2
    by_contra hcon
    have hgrid (j : ℕ) (hj : j < J + 2) :
        |early (H θ) e (g j) - #(H θ) * (g j : ℕ) / n| ≤ δ := by
      by_contra h1
      exact hcon (mem_biUnion.2 ⟨(θ, ⟨j, hj⟩), mem_univ _, mem_filter.2 ⟨mem_univ _, not_le.1 h1⟩⟩)
    have hd : 0 < d := Nat.succ_pos _
    have hdn : n < J * d := by
      have := Nat.lt_mul_div_succ n hJ
      exact this
    have hj : k / d < J + 1 := by
      have : k / d ≤ J := by
        rw [Nat.div_le_iff_le_mul_add_pred hd]
        nlinarith
      lia
    have hg1 : g (k / d) ≤ k := (min_le_left _ _).trans (Nat.div_mul_le_self k d)
    have hg1' : k - d ≤ g (k / d) := by
      refine le_min ?_ ((Nat.sub_le k d).trans hk)
      have h1 := Nat.lt_div_mul_add (a := k) hd
      lia
    have hg2 : k ≤ g (k / d + 1) := by
      refine le_min ?_ hk
      have h1 := Nat.lt_div_mul_add (a := k) hd
      rw [Nat.add_mul]
      lia
    have hg2' : g (k / d + 1) ≤ k + d := by
      refine (min_le_left _ _).trans ?_
      have h1 := Nat.div_mul_le_self k d
      rw [Nat.add_mul]
      lia
    have hHn : (#(H θ) : ℝ) / n ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)
    have hH0 : (0 : ℝ) ≤ #(H θ) / n := by positivity
    have hdr : (d : ℝ) ≤ n / J + 1 := by
      simp only [d]
      push_cast
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := J)
      linarith
    have hμ (a b : ℕ) (hab : a ≤ b + d) :
        (#(H θ) : ℝ) * a / n - #(H θ) * b / n ≤ n / J + 1 := by
      have h1 : (#(H θ) : ℝ) * a / n - #(H θ) * b / n = #(H θ) / n * (a - b) := by ring
      have h2 : (a : ℝ) - b ≤ d := by
        have : (a : ℝ) ≤ b + d := by exact_mod_cast hab
        linarith
      rw [h1]
      refine le_trans ?_ hdr
      have h3 := mul_le_mul_of_nonneg_left h2 hH0
      have h4 := mul_le_mul_of_nonneg_right hHn (Nat.cast_nonneg (α := ℝ) d)
      linarith
    refine hlt.not_ge (abs_le.2 ⟨?_, ?_⟩)
    · have h1 := (abs_le.1 (hgrid (k / d) (by lia))).1
      have h2 := early_mono (H θ) e hg1
      have h3 := hμ k (g (k / d)) (by lia)
      linarith
    · have h1 := (abs_le.1 (hgrid (k / d + 1) (by lia))).2
      have h2 := early_mono (H θ) e hg2
      have h3 := hμ (g (k / d + 1)) k hg2'
      linarith
  have hcard : (#(univ.filter fun e : Fin n ≃ N => ∃ θ, ∃ k ≤ n,
      δ + (n / J + 1) < |early (H θ) e k - #(H θ) * k / n|) : ℝ) ≤ ∑ x, (#(B x) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg δ)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun x _ => hB x).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Sampling

/-! ### Replications -/

section Replication

variable {Θ A : Type*} [Fintype Θ] [Fintype A]

-- The agents of the `q`-fold replication: `q * m θ` agents of each type `θ`.
abbrev Agents (m : Θ → ℕ+) (q : ℕ+) : Type _ := Σ θ, Fin (q * m θ : ℕ)

private theorem card_agents (m : Θ → ℕ+) (q : ℕ+) :
    Fintype.card (Agents m q) = q * ∑ θ, (m θ : ℕ) := by
  rw [Fintype.card_sigma, mul_sum]
  simp

private def replicate (m : Θ → ℕ+) (s : A → ℕ+) (h : ∑ θ, (m θ : ℕ) ≤ ∑ a, (s a : ℕ)) (q : ℕ+) :
    Supply (Agents m q) A where
  quota a := q * s a
  quota_pos a := Nat.mul_pos q.pos (s a).pos
  card_le_sum := by
    rw [card_agents, ← mul_sum]
    exact Nat.mul_le_mul_left _ h

variable {m : Θ → ℕ+} {s : A → ℕ+} {h : ∑ θ, (m θ : ℕ) ≤ ∑ a, (s a : ℕ)}
  {pr : Θ → StrictTotalOrder A} {q : ℕ+}

-- The probabilistic serial mechanism of each replication comes from the same clearing times.
private theorem exists_serial [Nonempty Θ] (q : ℕ+) :
    ∃ T, IsClearing pr (fun θ => (m θ : ℝ≥0)) (fun a => (s a : ℝ≥0)) 0 T ∧
      ∀ i a, probabilisticSerial (replicate m s h q) (fun i => pr i.1) i a =
        share (pr i.1) T a := by
  have : Nonempty (Agents m q) :=
    ‹Nonempty Θ›.elim fun θ => ⟨⟨θ, ⟨0, Nat.mul_pos q.pos (m θ).pos⟩⟩⟩
  obtain ⟨T, hT, hP⟩ := exists_probabilisticSerial_eq (S := replicate m s h q)
    (pr := fun i : Agents m q => pr i.1)
  have hq : (0 : ℝ≥0) < (q : ℕ) := by exact_mod_cast q.pos
  have hsum (a : A) : ∑ i : Agents m q, (1 : Agents m q → ℝ≥0) i * share (pr i.1) T a =
      (q : ℕ) * ∑ θ, (m θ : ℝ≥0) * share (pr θ) T a := by
    rw [Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun θ _ => ?_
    simp only [Pi.one_apply, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨T, ⟨hT.1, fun a => ?_, fun a ha => ?_⟩, hP⟩
  · have h1 := hT.2.1 a
    rw [hsum, add_zero] at h1
    rw [add_zero]
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hq
    simp [replicate]
  · have h1 := hT.2.2 a ha
    rw [hsum, add_zero] at h1
    rw [add_zero]
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1) hq
    simp [replicate]

open Classical in
private noncomputable def fiber (m : Θ → ℕ+) (q : ℕ+) (θ : Θ) : Finset (Agents m q) :=
  univ.filter fun i => i.1 = θ

private theorem card_fiber (θ : Θ) : #(fiber m q θ) = q * m θ := by
  classical
  have h1 : fiber m q θ = univ.map ⟨fun x : Fin (q * m θ : ℕ) => (⟨θ, x⟩ : Agents m q),
      fun x y hxy => by simpa using hxy⟩ := by
    ext ⟨θ', x⟩
    simp only [fiber, mem_filter, mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro rfl
      exact ⟨x, rfl⟩
    · rintro ⟨y, hy⟩
      exact (congrArg Sigma.fst hy).symm
  rw [h1, card_map, card_univ, Fintype.card_fin]

-- If the numbers of early agents of each type are close to their means, the cutoffs, divided by the
-- number of agents, nearly clear the market, and the average allocation within each agent type is
-- close to the shares at these cutoffs.
private theorem exists_near_clearing [Nonempty Θ] {κ : ℝ} {η : ℝ≥0}
    (hη : 2 * Fintype.card Θ * κ ≤ η)
    (e : Fin (Fintype.card (Agents m q)) ≃ Agents m q)
    (he : ∀ θ, ∀ k ≤ Fintype.card (Agents m q), |early (fiber m q θ) e k -
      #(fiber m q θ) * k / Fintype.card (Agents m q)| ≤ κ * q) :
    ∃ T, IsClearing pr (fun θ => (m θ : ℝ≥0)) (fun a => (s a : ℝ≥0)) η T ∧ ∀ θ a,
      |∑ i ∈ fiber m q θ, priorityState (replicate m s h q) (fun i => pr i.1) e
        (Fintype.card (Agents m q)) i a - q * m θ * share (pr θ) T a| ≤ 2 * κ * q := by
  classical
  set S := replicate m s h q with hS
  obtain ⟨K, hKn, hKP, hKS⟩ := exists_steps S (fun i : Agents m q => pr i.1) e
  let T : A → ℝ≥0 := fun a => K a / Fintype.card (Agents m q)
  have hq : (0 : ℝ) < q := by exact_mod_cast q.pos
  have hclose (θ : Θ) (a : A) : |∑ i ∈ fiber m q θ, priorityState S (fun i => pr i.1) e
      (Fintype.card (Agents m q)) i a - q * m θ * share (pr θ) T a| ≤ 2 * κ * q := by
    set U := (univ.filter fun b => (pr θ).lt b a).sup K with hU
    have hUn : U ≤ Fintype.card (Agents m q) := Finset.sup_le fun b _ => hKn b
    have hsup : (univ.filter fun b => (pr θ).lt b a).sup T =
        (U : ℝ≥0) / Fintype.card (Agents m q) := by
      rw [hU]
      refine (apply_sup_eq_sup_comp_of_linearOrder
        (fun k : ℕ => (k : ℝ≥0) / Fintype.card (Agents m q)) (fun k l hkl => ?_) ?_).symm
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hkl) zero_le
      · simp
    have hstate (i : Agents m q) (hi : i ∈ fiber m q θ) :
        priorityState S (fun i => pr i.1) e (Fintype.card (Agents m q)) i a =
          if U ≤ e.symm i ∧ (e.symm i : ℕ) < K a then 1 else 0 := by
      have hi' : i.1 = θ := (mem_filter.1 hi).2
      have h1 : (∀ b, (pr i.1).lt b a → K b ≤ e.symm i) ↔ U ≤ e.symm i := by
        rw [hU, Finset.sup_le_iff, hi']
        simp
      rcases hKP i a with ⟨h2, h3, h4⟩ | ⟨h2, h3⟩
      · rw [h2, ite_eq_left ⟨h1.1 h4, h3⟩]
      · rw [h2, ite_eq_right fun h4 => h3 ⟨h4.2, h1.2 h4.1⟩]
    rw [sum_congr rfl hstate]
    have hshare : share (pr θ) T a =
        (K a : ℝ≥0) / Fintype.card (Agents m q) - U / Fintype.card (Agents m q) := by
      rw [share, hsup]
    have hcard : (#(fiber m q θ) : ℝ) = q * m θ := by
      rw [card_fiber]
      push_cast
      rfl
    rcases le_total U (K a) with hUK | hUK
    · have h1 : ∑ i ∈ fiber m q θ, (if U ≤ e.symm i ∧ (e.symm i : ℕ) < K a then (1 : ℝ) else 0) =
          early (fiber m q θ) e (K a) - early (fiber m q θ) e U := by
        unfold early
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases h2 : (e.symm i : ℕ) < U
        · rw [ite_eq_right fun h3 => h3.1.not_gt h2, ite_eq_left (h2.trans_le hUK), ite_eq_left h2,
            sub_self]
        · by_cases h3 : (e.symm i : ℕ) < K a
          · rw [ite_eq_left ⟨not_lt.1 h2, h3⟩, ite_eq_left h3, ite_eq_right h2, sub_zero]
          · rw [ite_eq_right fun h4 => h3 h4.2, ite_eq_right h3, ite_eq_right h2, sub_zero]
      have h2 : ((share (pr θ) T a : ℝ≥0) : ℝ) =
          K a / Fintype.card (Agents m q) - U / Fintype.card (Agents m q) := by
        rw [hshare, NNReal.coe_sub (div_le_div_of_nonneg_right (by exact_mod_cast hUK) zero_le)]
        push_cast
        rfl
      have h3 := he θ (K a) (hKn a)
      have h4 := he θ U hUn
      rw [hcard] at h3 h4
      rw [h1, h2]
      rw [abs_le] at h3 h4 ⊢
      have h5 : (q * m θ * (K a / Fintype.card (Agents m q) - U / Fintype.card (Agents m q)) : ℝ) =
          q * m θ * K a / Fintype.card (Agents m q) - q * m θ * U / Fintype.card (Agents m q) := by
        ring
      rw [h5]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · have h1 : ∑ i ∈ fiber m q θ, (if U ≤ e.symm i ∧ (e.symm i : ℕ) < K a then (1 : ℝ) else 0) =
          0 := sum_eq_zero fun i _ => ite_eq_right fun h2 => (h2.1.trans_lt h2.2).not_ge hUK
      have h2 : share (pr θ) T a = 0 := by
        rw [hshare]
        exact tsub_eq_zero_of_le (div_le_div_of_nonneg_right (by exact_mod_cast hUK) zero_le)
      have h3 := (abs_nonneg _).trans (he θ 0 (Nat.zero_le _))
      rw [h1, h2, NNReal.coe_zero, mul_zero, sub_zero, abs_zero]
      linarith
  have hsum (a : A) : ∑ i, priorityState S (fun i => pr i.1) e (Fintype.card (Agents m q)) i a =
      ∑ θ, ∑ i ∈ fiber m q θ, priorityState S (fun i => pr i.1) e
        (Fintype.card (Agents m q)) i a :=
    (sum_fiberwise (s := univ) (g := fun i : Agents m q => i.1) _).symm
  have hdiff (a : A) : |∑ i, priorityState S (fun i => pr i.1) e (Fintype.card (Agents m q)) i a -
      q * ∑ θ, (m θ : ℝ) * share (pr θ) T a| ≤ q * η := by
    rw [hsum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun θ _ => ?_).trans
      (b := ∑ _θ : Θ, 2 * κ * q) ?_)
    · rw [← mul_assoc]
      exact hclose θ a
    · rw [sum_const, card_univ, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left hη hq.le
      linarith
  have hquota (a : A) : (S.quota a : ℝ) = q * s a := by simp [hS, replicate]
  refine ⟨T, ⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩, hclose⟩
  · exact div_le_one_of_le₀ (by exact_mod_cast hKn a) zero_le
  · rw [← NNReal.coe_le_coe]
    push_cast
    have h1 := (abs_le.1 (hdiff a)).1
    have h2 := sum_priorityState_le (S := S) (pr := fun i : Agents m q => pr i.1) (e := e)
      (Fintype.card (Agents m q)) a
    rw [hquota] at h2
    refine le_of_mul_le_mul_left ?_ hq
    linarith
  · have hKa : K a < Fintype.card (Agents m q) := by
      by_contra hcon
      have h1 : K a = Fintype.card (Agents m q) := le_antisymm (hKn a) (not_lt.1 hcon)
      have h2 : (Fintype.card (Agents m q) : ℝ≥0) ≠ 0 := by
        have h3 : 0 < Fintype.card (Agents m q) := by
          rw [card_agents]
          exact Nat.mul_pos q.pos (sum_pos (fun θ _ => (m θ).pos) univ_nonempty)
        exact_mod_cast h3.ne'
      refine ha.ne ?_
      simp only [T, h1]
      exact div_self h2
    rw [← NNReal.coe_le_coe]
    push_cast
    have h1 := (abs_le.1 (hdiff a)).2
    have h2 := hKS a hKa
    rw [hquota] at h2
    refine le_of_mul_le_mul_left ?_ hq
    linarith

open Classical in
-- The shares of an agent in random priority, as an average over the agents of its type.
private theorem randomPriority_eq (i : Agents m q) (a : A) :
    randomPriority (replicate m s h q) (fun i => pr i.1) i a =
      (∑ e, (∑ j ∈ fiber m q i.1, priorityState (replicate m s h q) (fun i => pr i.1) e
        (Fintype.card (Agents m q)) j a) / (q * m i.1)) /
          (Fintype.card (Agents m q)).factorial := by
  classical
  have h1 : (0 : ℝ) < q * m i.1 := by
    have := (m i.1).pos
    have := q.pos
    positivity
  have h2 : ∑ j ∈ fiber m q i.1, randomPriority (replicate m s h q) (fun i => pr i.1) j a =
      q * m i.1 * randomPriority (replicate m s h q) (fun i => pr i.1) i a := by
    have h3 : ∀ j ∈ fiber m q i.1, randomPriority (replicate m s h q) (fun i => pr i.1) j a =
        randomPriority (replicate m s h q) (fun i => pr i.1) i a := fun j hj =>
      randomPriority_eq_of_eq (pr := fun i : Agents m q => pr i.1)
        (congrArg pr (show j.1 = i.1 from (mem_filter.1 hj).2)) a
    rw [sum_congr rfl h3, sum_const, card_fiber, nsmul_eq_mul]
    push_cast
    rfl
  rw [← sum_div, sum_comm]
  simp only [randomPriority] at h2 ⊢
  rw [← sum_div] at h2
  rw [div_right_comm, eq_div_iff h1.ne', mul_comm]
  convert h2.symm

-- For large replications the shares in random priority are close to those at the clearing times.
private theorem exists_forall_close [Nonempty Θ] (pr : Θ → StrictTotalOrder A) {T : A → ℝ≥0}
    (hT : IsClearing pr (fun θ => (m θ : ℝ≥0)) (fun a => (s a : ℝ≥0)) 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q : ℕ+, Q ≤ q → ∀ (i : Agents m q) a,
      |randomPriority (replicate m s h q) (fun i => pr i.1) i a - share (pr i.1) T a| ≤ ε := by
  classical
  obtain ⟨η, hη, hclose⟩ := exists_share_close (fun θ => by exact_mod_cast (m θ).pos)
    (fun a => by exact_mod_cast (s a).pos) hT (show 0 < ε / 4 by positivity)
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  set c : ℝ := (Fintype.card Θ : ℝ) with hc
  have hc0 : 0 < c := by
    rw [hc]
    exact_mod_cast Fintype.card_pos
  set κ : ℝ := min (η / (2 * c)) (ε / 8) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ1 : 2 * c * κ ≤ η := by
    have h1 := min_le_left ((η : ℝ) / (2 * c)) (ε / 8)
    rw [← hκ, le_div_iff₀ (by positivity)] at h1
    linarith
  have hκ2 : κ ≤ ε / 8 := min_le_right _ _
  set M : ℝ := ((∑ θ, (m θ : ℕ) : ℕ) : ℝ) with hM
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 * M / κ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hJ0 : 0 < J := by
    have h1 : (0 : ℝ) < J := (by positivity : (0 : ℝ) ≤ 4 * M / κ).trans_lt hJ
    exact_mod_cast h1
  have hJ0' : (0 : ℝ) < J := by exact_mod_cast hJ0
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max (4 / κ) (16 * c * (J + 2) * M / (κ ^ 2 * ε)))
  refine ⟨Q, fun q hq i a => ?_⟩
  have hq' : max (4 / κ) (16 * c * (J + 2) * M / (κ ^ 2 * ε)) < ((q : ℕ) : ℝ) :=
    hQ.trans_le (by exact_mod_cast hq)
  have hq0 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.pos
  have hq1 : 1 ≤ κ * (q : ℕ) / 4 := by
    have h1 := (le_max_left _ _).trans_lt hq'
    rw [div_lt_iff₀ hκ0] at h1
    linarith
  have hq2 : 16 * c * (J + 2) * M ≤ κ ^ 2 * ε * (q : ℕ) := by
    have h1 := (le_max_right _ _).trans_lt hq'
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hn : ((Fintype.card (Agents m q) : ℕ) : ℝ) = (q : ℕ) * M := by
    rw [card_agents, hM, Nat.cast_mul]
  -- The orders for which some number of early agents is far from its mean.
  set bad : Finset (Fin (Fintype.card (Agents m q)) ≃ Agents m q) := univ.filter fun e =>
    ∃ θ, ∃ k ≤ Fintype.card (Agents m q), κ * (q : ℕ) / 2 + (Fintype.card (Agents m q) / J + 1) <
      |early (fiber m q θ) e k - #(fiber m q θ) * k / Fintype.card (Agents m q)| with hbad
  have hfact : (0 : ℝ) < (Fintype.card (Agents m q)).factorial := by
    exact_mod_cast Nat.factorial_pos _
  have hbadcard : (#bad : ℝ) ≤ (Fintype.card (Agents m q)).factorial * (ε / 4) := by
    have h1 : (#bad : ℝ) * (κ * (q : ℕ) / 2) ^ 2 ≤ c * (J + 2) *
        ((Fintype.card (Agents m q)).factorial * ((q : ℕ) * M)) := by
      rw [← hn, hbad]
      convert card_bad_mul_le (fun θ => fiber m q θ) hJ0 (show 0 < κ * (q : ℕ) / 2 by positivity)
    have h2 : 0 < (κ * (q : ℕ) / 2) ^ 2 := by positivity
    refine le_of_mul_le_mul_right (h1.trans ?_) h2
    have h3 := mul_le_mul_of_nonneg_left hq2
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Agents m q)).factorial * (q : ℕ) / 16)
    linarith
  set f : (Fin (Fintype.card (Agents m q)) ≃ Agents m q) → ℝ := fun e =>
    (∑ j ∈ fiber m q i.1, priorityState (replicate m s h q) (fun i => pr i.1) e
      (Fintype.card (Agents m q)) j a) / (q * m i.1) with hf
  have hqm : (0 : ℝ) < (q : ℕ) * (m i.1 : ℕ) := by
    have := (m i.1).pos
    positivity
  have hm1 : (1 : ℝ) ≤ (m i.1 : ℕ) := by exact_mod_cast (m i.1).pos
  have hgood (e) (he : e ∉ bad) : |f e - share (pr i.1) T a| ≤ ε / 2 := by
    have h1 : ∀ θ, ∀ k ≤ Fintype.card (Agents m q), |early (fiber m q θ) e k -
        #(fiber m q θ) * k / Fintype.card (Agents m q)| ≤ κ * (q : ℕ) := by
      intro θ k hk
      by_contra hcon
      refine he (mem_filter.2 ⟨mem_univ e, θ, k, hk, lt_of_le_of_lt ?_ (not_le.1 hcon)⟩)
      rw [hn]
      have h2 : (q : ℕ) * M / J ≤ κ * (q : ℕ) / 4 := by
        rw [div_le_iff₀ hJ0']
        rw [div_lt_iff₀ hκ0] at hJ
        have := mul_le_mul_of_nonneg_left hJ.le hq0.le
        linarith
      linarith
    obtain ⟨T', hT', h2⟩ := exists_near_clearing (h := h) (pr := pr) (s := s) hκ1 e h1
    have h3 := hclose T' hT' i.1 a
    have h4 := h2 i.1 a
    have h5 : |f e - share (pr i.1) T' a| ≤ ε / 4 := by
      have h6 : f e - share (pr i.1) T' a = (∑ j ∈ fiber m q i.1, priorityState (replicate m s h q)
          (fun i => pr i.1) e (Fintype.card (Agents m q)) j a -
            (q : ℕ) * (m i.1 : ℕ) * share (pr i.1) T' a) / ((q : ℕ) * (m i.1 : ℕ)) := by
        rw [hf, sub_div, mul_div_cancel_left₀ _ hqm.ne']
      rw [h6, abs_div, abs_of_pos hqm, div_le_iff₀ hqm]
      refine h4.trans ?_
      have h7 := mul_le_mul_of_nonneg_right hκ2 hq0.le
      have h8 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ ε / 4 * (q : ℕ))
      linarith
    have h6 := abs_sub_le (f e) (share (pr i.1) T' a) (share (pr i.1) T a)
    linarith
  have hall (e) : |f e - share (pr i.1) T a| ≤ 1 := by
    have h1 : 0 ≤ f e := div_nonneg (sum_nonneg fun j _ => by
      rw [priorityState_eq]
      split_ifs <;> norm_num) hqm.le
    have h2 : f e ≤ 1 := by
      refine div_le_one_of_le₀ ?_ hqm.le
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun j _ => ?_).trans_eq ?_
      · rw [priorityState_eq]
        split_ifs <;> norm_num
      · rw [sum_const, card_fiber, nsmul_eq_mul, mul_one]
        push_cast
        rfl
    have h3 : (share (pr i.1) T a : ℝ) ≤ 1 := by
      exact_mod_cast tsub_le_self.trans (hT.1 a)
    have h4 : (0 : ℝ) ≤ share (pr i.1) T a := NNReal.coe_nonneg _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcard : (Fintype.card (Fin (Fintype.card (Agents m q)) ≃ Agents m q) : ℝ) =
      (Fintype.card (Agents m q)).factorial := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq rfl).symm, Fintype.card_fin]
  have havg : randomPriority (replicate m s h q) (fun i => pr i.1) i a - share (pr i.1) T a =
      (∑ e, (f e - share (pr i.1) T a)) / (Fintype.card (Agents m q)).factorial := by
    rw [randomPriority_eq, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, sub_div,
      mul_div_cancel_left₀ _ hfact.ne']
  rw [havg, abs_div, abs_of_pos hfact, div_le_iff₀ hfact]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 (e) : |f e - share (pr i.1) T a| ≤ ε / 2 + if e ∈ bad then 1 else 0 := by
    split_ifs with he
    · have := hall e
      linarith
    · rw [add_zero]
      exact hgood e he
  refine (sum_le_sum fun e _ => h1 e).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, sum_boole, filter_univ_mem]
  have := mul_pos hfact hε
  linarith

end Replication

/-! ### Economies in which objects may run out -/

section Economy

variable {Θ O : Type*} [Fintype Θ] [Fintype O]

-- The preference `r` with one more type `none`, no object, that is worse than every other type.
def withNone (r : StrictTotalOrder O) : StrictTotalOrder (Option O) where
  lt
    | some a, some b => r.lt a b
    | some _, none => True
    | none, _ => False
  irrefl
    | some a => r.irrefl a
    | none => id
  trans {x y z} := by
    rcases x with - | x <;> rcases y with - | y <;> rcases z with - | z <;>
      simp only [false_imp_iff, imp_true_iff]
    exact r.trans
  total {x y} := by
    rcases x with - | x <;> rcases y with - | y <;>
      simp only [ne_eq, not_true_eq_false, false_imp_iff, reduceCtorEq, not_false_eq_true, or_true,
        true_or, imp_true_iff, Option.some.injEq]
    exact r.total

-- The supplies of one replication: `s a` copies of the object type `a`, and as many copies of
-- `none` as there are agents.
private def supplies [Nonempty Θ] (m : Θ → ℕ+) (s : O → ℕ+) : Option O → ℕ+
  | some a => s a
  | none => ⟨∑ θ, (m θ : ℕ), sum_pos (fun θ _ => (m θ).pos) univ_nonempty⟩

-- The economy with `q * m θ` agents of each type `θ` and `q * s a` copies of each object type `a`.
-- An agent that gets `none` gets no object; there is a copy of `none` for every agent.
def economy [Nonempty Θ] (m : Θ → ℕ+) (s : O → ℕ+) (q : ℕ+) : Supply (Agents m q) (Option O) where
  quota
    | some a => q * s a
    | none => q * ∑ θ, (m θ : ℕ)
  quota_pos
    | some a => Nat.mul_pos q.pos (s a).pos
    | none => Nat.mul_pos q.pos (sum_pos (fun θ _ => (m θ).pos) univ_nonempty)
  card_le_sum := by
    rw [card_agents, Fintype.sum_option]
    exact Nat.le_add_right _ _

/-- **Random priority and probabilistic serial in large replications.** Let $O$ be a finite nonempty
set of object types and $\Theta$ a finite nonempty set of agent types, each with a strict ranking of
$O$, and let $m_\theta$ and $s_a$ be positive integers. For every integer $q \ge 1$ the economy
$E_q$ has $q\,m_\theta$ agents of each type $\theta$ and $q\,s_a$ copies of each object type $a$.
In random priority the agents come in a uniformly random order, and each takes a copy of its
favorite type that is still available, or nothing if no object is left. In the probabilistic serial
mechanism all agents eat at unit speed from time $0$ to time $1$, each from its favorite type that
is not used up, or nothing if all objects are used up.

1. In both mechanisms two agents of the same type $\theta$ get the same share of each object type
   $a$, $RP^q_{\theta a}$ and $PS^q_{\theta a}$.
2. $\displaystyle \lim_{q \to \infty} \max_{\theta \in \Theta,\, a \in O}
   |RP^q_{\theta a} - PS^q_{\theta a}| = 0$.

Source: Y.-K. Che and F. Kojima, "Asymptotic Equivalence of Probabilistic Serial and Random Priority
Mechanisms", Econometrica 78(5) (2010), 1625–1672 (not read; unverified). -/
theorem tendsto_iSup_abs_sub [Nonempty Θ] [Nonempty O]
    (pr : Θ → StrictTotalOrder O) (m : Θ → ℕ+) (s : O → ℕ+) :
    (∀ (q : ℕ+) (i j : Agents m q) (a : O), i.1 = j.1 →
      randomPriority (economy m s q) (fun i => withNone (pr i.1)) i (some a) =
        randomPriority (economy m s q) (fun i => withNone (pr i.1)) j (some a) ∧
      probabilisticSerial (economy m s q) (fun i => withNone (pr i.1)) i (some a) =
        probabilisticSerial (economy m s q) (fun i => withNone (pr i.1)) j (some a)) ∧
    Tendsto (fun q : ℕ+ => ⨆ x : Agents m q × O,
      |randomPriority (economy m s q) (fun i => withNone (pr i.1)) x.1 (some x.2) -
        probabilisticSerial (economy m s q) (fun i => withNone (pr i.1)) x.1 (some x.2)|)
      atTop (𝓝 0) := by
  have hle : ∑ θ, (m θ : ℕ) ≤ ∑ a, (supplies m s a : ℕ) := by
    rw [Fintype.sum_option]
    exact Nat.le_add_right _ _
  have heq (q : ℕ+) : economy m s q = replicate m (supplies m s) hle q := by
    unfold economy replicate
    congr 1
    funext a
    cases a <;> rfl
  obtain ⟨T, hT, hP⟩ := exists_serial (m := m) (s := supplies m s) (h := hle)
    (pr := fun θ => withNone (pr θ)) 1
  have hPq (q : ℕ+) (i : Agents m q) (a : Option O) : probabilisticSerial (economy m s q)
      (fun i => withNone (pr i.1)) i a = share (withNone (pr i.1)) T a := by
    obtain ⟨T', hT', hP'⟩ := exists_serial (m := m) (s := supplies m s) (h := hle)
      (pr := fun θ => withNone (pr θ)) q
    rw [heq, hP', clearing_unique (fun θ => by exact_mod_cast (m θ).pos)
      (fun a => by exact_mod_cast (supplies m s a).pos) hT hT']
  refine ⟨fun q i j a hij => ⟨randomPriority_eq_of_eq (by rw [hij]) _, by rw [hPq, hPq, hij]⟩, ?_⟩
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun q =>
    hε.trans_le (Real.iSup_nonneg fun _ => abs_nonneg _), fun ε hε => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_forall_close (h := hle) (fun θ => withNone (pr θ)) hT (half_pos hε)
  filter_upwards [eventually_ge_atTop (⟨Q + 1, Nat.succ_pos Q⟩ : ℕ+)] with q hq
  have hq' : Q ≤ q := (Nat.le_succ Q).trans hq
  have : Nonempty (Agents m q) :=
    ‹Nonempty Θ›.elim fun θ => ⟨⟨θ, ⟨0, Nat.mul_pos q.pos (m θ).pos⟩⟩⟩
  refine (ciSup_le fun x => ?_).trans_lt (half_lt_self hε)
  rw [hPq, heq]
  exact hQ q hq' x.1 _

end Economy

end MathlibExt.GameTheory.Matching.RandomPriorityReplication
