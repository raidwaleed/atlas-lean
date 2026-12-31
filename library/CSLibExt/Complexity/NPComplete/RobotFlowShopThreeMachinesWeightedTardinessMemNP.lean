/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three-machine robot flow shop with total weighted tardiness belongs to NP

A certificate lists the five start times of each job: three operations and two transports. The
check on decoded values tests the order of the steps of each job, compares every two jobs and adds
up the weighted tardiness; it never iterates over time units. Deleting globally idle time units
turns a schedule within the budget into one within the budget whose start times are at most
`∑_i (3 + t_i1 + t_i2)`, so a yes-instance has an accepted certificate whose encoding has length
polynomial in that of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness

open MetaMathlibExt.BitstringEncoding Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances and start times -/

private abbrev Instance := RobotFlowShopThreeMachinesWeightedTardinessInstance
private abbrev Spec := ℕ × ℕ × ℕ × ℕ
-- One job's starts: on `M_1`, first transport, on `M_2`, second transport, on `M_3`.
private abbrev Starts := ℕ × ℕ × ℕ × ℕ × ℕ

-- The steps of a job with data `s` and starts `r` follow each other.
private abbrev Fits (s : Spec) (r : Starts) : Prop :=
  r.1 + 1 ≤ r.2.1 ∧ r.2.1 + s.1 ≤ r.2.2.1 ∧ r.2.2.1 + 1 ≤ r.2.2.2.1 ∧
    r.2.2.2.1 + s.2.1 ≤ r.2.2.2.2

-- The sets of time units `[u, u + d)` and `[v, v + l)` are disjoint (`apart_iff`).
private abbrev Apart (u d v l : ℕ) : Prop := d = 0 ∨ l = 0 ∨ u + d ≤ v ∨ v + l ≤ u

-- Two jobs have different starts on each machine, their first transports are disjoint, and so are
-- their second transports.
private abbrev Separate (s s' : Spec) (r r' : Starts) : Prop :=
  r.1 ≠ r'.1 ∧ r.2.2.1 ≠ r'.2.2.1 ∧ r.2.2.2.2 ≠ r'.2.2.2.2 ∧
    Apart r.2.1 s.1 r'.2.1 s'.1 ∧ Apart r.2.2.2.1 s.2.1 r'.2.2.2.1 s'.2.1

-- A certificate lists the starts of the jobs in order; a missing entry is read as all zeros. The
-- first transport of a job is compared with the second transport of every job, itself included.
private def check (z : Instance × List Starts) : Bool :=
  ((List.range z.1.1.length).all fun j => decide (Fits (z.1.1.getD j 0) (z.2.getD j 0))) &&
  ((List.range z.1.1.length).all fun j => (List.range z.1.1.length).all fun k =>
    decide ((j = k ∨ Separate (z.1.1.getD j 0) (z.1.1.getD k 0) (z.2.getD j 0) (z.2.getD k 0)) ∧
      Apart (z.2.getD j 0).2.1 (z.1.1.getD j 0).1
        (z.2.getD k 0).2.2.2.1 (z.1.1.getD k 0).2.1)) &&
  decide (((List.range z.1.1.length).map fun j =>
    (z.1.1.getD j 0).2.2.2 * ((z.2.getD j 0).2.2.2.2 + 1 - (z.1.1.getD j 0).2.2.1)).sum ≤ z.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [Separate, Apart, Bool.decide_and, Bool.decide_or, decide_not, ne_eq]
  fun_prop

private theorem apart_iff {u d v l : ℕ} :
    Apart u d v l ↔ Disjoint (Ico u (u + d)) (Ico v (v + l)) := by
  simp only [Apart, disjoint_left, mem_Ico]
  constructor
  · intro h x hx hy
    omega
  · intro h
    by_contra! hn
    exact h (a := max u v) (by omega) (by omega)

-- The check accepts a certificate exactly when the starts read off it form a schedule whose total
-- weighted tardiness is at most the budget `i.2`.
private theorem check_iff {i : Instance} {w : List Starts} :
    check (i, w) = true ↔
      IsRobotSchedule i (fun j => (w.getD j 0).1) (fun j => (w.getD j 0).2.1)
        (fun j => (w.getD j 0).2.2.1) (fun j => (w.getD j 0).2.2.2.1)
        (fun j => (w.getD j 0).2.2.2.2) ∧
      ∑ j, (i.1.get j).2.2.2 * ((w.getD j 0).2.2.2.2 + 1 - (i.1.get j).2.2.1) ≤ i.2 := by
  have hs (j : Job i) : i.1.getD j 0 = i.1.get j := List.getD_eq_getElem _ _ j.2
  have hsum : ((List.range i.1.length).map fun j =>
      (i.1.getD j 0).2.2.2 * ((w.getD j 0).2.2.2.2 + 1 - (i.1.getD j 0).2.2.1)).sum =
        ∑ j : Job i, (i.1.get j).2.2.2 * ((w.getD j 0).2.2.2.2 + 1 - (i.1.get j).2.2.1) :=
    (Finset.sum_range _).trans (sum_congr rfl fun j _ => by rw [hs j])
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, hsum]
  refine and_congr_left fun _ => ⟨fun ⟨ho, hp⟩ => ?_, fun ⟨ho, ha, hc, hf, hb, he, hbe⟩ => ?_⟩
  · have sep (j k : Job i) (hn : j ≠ k) := (hp j j.2 k k.2).1.resolve_left (Fin.val_ne_of_ne hn)
    simp only [hs] at sep
    refine ⟨fun j => hs j ▸ ho j j.2, fun j k h => by_contra fun hn => (sep j k hn).1 h,
      fun j k h => by_contra fun hn => (sep j k hn).2.1 h,
      fun j k h => by_contra fun hn => (sep j k hn).2.2.1 h,
      fun j k hn => apart_iff.mp (sep j k hn).2.2.2.1,
      fun j k hn => apart_iff.mp (sep j k hn).2.2.2.2, fun j k => apart_iff.mp ?_⟩
    simpa only [hs] using (hp j j.2 k k.2).2
  · refine ⟨fun j hj => hs ⟨j, hj⟩ ▸ ho ⟨j, hj⟩, fun j hj k hk => ?_⟩
    rw [hs ⟨j, hj⟩, hs ⟨k, hk⟩]
    refine ⟨or_iff_not_imp_left.mpr fun hn => ?_, apart_iff.mpr (hbe ⟨j, hj⟩ ⟨k, hk⟩)⟩
    have hn : (⟨j, hj⟩ : Job i) ≠ ⟨k, hk⟩ := fun h => hn (congrArg Fin.val h)
    exact ⟨fun h => hn (ha h), fun h => hn (hc h), fun h => hn (hf h),
      apart_iff.mpr (hb ⟨j, hj⟩ ⟨k, hk⟩ hn), apart_iff.mpr (he ⟨j, hj⟩ ⟨k, hk⟩ hn)⟩

/-! ### Deleting idle time -/

private def clock (S : Finset ℕ) (t : ℕ) := (S ∩ range t).card

private theorem clock_gap {S : Finset ℕ} {u d v : ℕ} (hs : Ico u (u + d) ⊆ S)
    (h : u + d ≤ v) : clock S u + d ≤ clock S v := by
  have hd : Disjoint (S ∩ range u) (Ico u (u + d)) := by
    simp only [disjoint_left, mem_inter, mem_range, mem_Ico]
    omega
  have hsub : (S ∩ range u) ∪ Ico u (u + d) ⊆ S ∩ range v := by
    intro t ht
    simp only [mem_union, mem_inter, mem_range, mem_Ico] at ht ⊢
    rcases ht with ⟨ht, hl⟩ | ht
    · exact ⟨ht, by omega⟩
    · exact ⟨hs (mem_Ico.mpr ht), by omega⟩
  simpa [clock, card_union_of_disjoint hd] using card_le_card hsub

private theorem clock_inj {S : Finset ℕ} {A : Type} {a : A → ℕ} (ha : Function.Injective a)
    (hs : ∀ j, Ico (a j) (a j + 1) ⊆ S) : Function.Injective (fun j => clock S (a j)) := by
  intro j k he
  apply ha
  change clock S (a j) = clock S (a k) at he
  rcases lt_trichotomy (a j) (a k) with h | h | h
  · have := clock_gap (hs j) h
    omega
  · exact h
  · have := clock_gap (hs k) h
    omega

private theorem clock_disjoint {S : Finset ℕ} {u d v l : ℕ}
    (hu : Ico u (u + d) ⊆ S) (hv : Ico v (v + l) ⊆ S)
    (h : Disjoint (Ico u (u + d)) (Ico v (v + l))) :
    Disjoint (Ico (clock S u) (clock S u + d)) (Ico (clock S v) (clock S v + l)) := by
  apply apart_iff.mp
  rcases apart_iff.mpr h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl (clock_gap hu h)))
  · exact .inr (.inr (.inr (clock_gap hv h)))

-- A bound on the number of time units that are not idle.
private def horizon (i : Instance) : ℕ := (i.1.map fun s => 3 + s.1 + s.2.1).sum

private theorem compress {i : Instance}
    (h : RobotFlowShopThreeMachinesWeightedTardinessFeasible i) :
    ∃ a b c e f, IsRobotSchedule i a b c e f ∧
      (∑ j, (i.1.get j).2.2.2 * (f j + 1 - (i.1.get j).2.2.1)) ≤ i.2 ∧
      ∀ j, f j ≤ horizon i := by
  obtain ⟨a, b, c, e, f, ⟨ho, ha, hc, hf, hb, he, hbe⟩, hk⟩ := h
  let B j := Ico (b j) (b j + (i.1.get j).1)
  let E j := Ico (e j) (e j + (i.1.get j).2.1)
  let busy j := insert (a j) (insert (c j) (insert (f j) (B j ∪ E j)))
  let S := univ.biUnion busy
  have sub (j : Job i) : busy j ⊆ S := fun _ ht => mem_biUnion.mpr ⟨j, mem_univ _, ht⟩
  have ha' (j) : Ico (a j) (a j + 1) ⊆ S := by
    apply Subset.trans _ (sub j)
    simp [Nat.Ico_succ_singleton, busy]
  have hc' (j) : Ico (c j) (c j + 1) ⊆ S := by
    apply Subset.trans _ (sub j)
    simp [Nat.Ico_succ_singleton, busy]
  have hf' (j) : Ico (f j) (f j + 1) ⊆ S := by
    apply Subset.trans _ (sub j)
    simp [Nat.Ico_succ_singleton, busy]
  have hb' (j) : B j ⊆ S := fun _ ht => sub j (by simp [busy, ht])
  have he' (j) : E j ⊆ S := fun _ ht => sub j (by simp [busy, ht])
  refine ⟨clock S ∘ a, clock S ∘ b, clock S ∘ c, clock S ∘ e, clock S ∘ f,
    ⟨fun j => ?_, clock_inj ha ha', clock_inj hc hc', clock_inj hf hf',
      fun j k hn => clock_disjoint (hb' j) (hb' k) (hb j k hn),
      fun j k hn => clock_disjoint (he' j) (he' k) (he j k hn),
      fun j k => clock_disjoint (hb' j) (he' k) (hbe j k)⟩, ?_, ?_⟩
  · obtain ⟨x, y, z, w⟩ := ho j
    exact ⟨clock_gap (ha' j) x, clock_gap (hb' j) y, clock_gap (hc' j) z, clock_gap (he' j) w⟩
  · apply le_trans _ hk
    refine sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ?_ _)
    exact Nat.succ_le_succ ((card_le_card inter_subset_right).trans (card_range _).le)
  · intro j
    refine le_trans (b := S.card) (card_le_card inter_subset_left) ?_
    refine (card_biUnion_le.trans (sum_le_sum fun k _ => ?_)).trans_eq
      (Fin.sum_univ_fun_getElem i.1 fun s => 3 + s.1 + s.2.1)
    change _ ≤ 3 + (i.1.get k).1 + (i.1.get k).2.1
    have h₁ := card_insert_le (a k) (insert (c k) (insert (f k) (B k ∪ E k)))
    have h₂ := card_insert_le (c k) (insert (f k) (B k ∪ E k))
    have h₃ := card_insert_le (f k) (B k ∪ E k)
    have h₄ := card_union_le (B k) (E k)
    have h₅ : (B k).card = (i.1.get k).1 := by simp [B]
    have h₆ : (E k).card = (i.1.get k).2.1 := by simp [E]
    unfold busy
    omega

/-! ### Membership in NP -/

/-- **ROBOT FLOW SHOP, TOTAL WEIGHTED TARDINESS `F3;R1|p_ij=1;t_ik|Σw_iT_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesWeightedTardiness_mem_NP :
    robotFlowShopThreeMachinesWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  obtain ⟨q, hq⟩ := PolyRaw.length_bound (f := horizon) (by unfold horizon; fun_prop)
  refine mem_NP_of_polyRaw (P := RobotFlowShopThreeMachinesWeightedTardinessFeasible)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cp))) cn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dp))) dn)
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cp))))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dp))))
    (fun x => ?_) polyCheck (fun i w h => ⟨_, _, _, _, _, check_iff.mp h⟩)
    (Polynomial.X * (18 * q + 9)) fun i h => ?_
  · cases hx : bitDecode (α := Instance) x <;>
      simp [robotFlowShopThreeMachinesWeightedTardinessDec, hx]
  · obtain ⟨a, b, c, e, f, hs, hk, hf⟩ := compress h
    let r (j : Job i) : Starts := (a j, b j, c j, e j, f j)
    have hr (j : Job i) : (List.ofFn r).getD j 0 = r j := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    refine ⟨List.ofFn r, check_iff.mpr ?_, ?_⟩
    · simp only [hr]
      exact ⟨hs, hk⟩
    refine (PolyRaw.length_encode_list_le _ (9 * q.eval (bitEncode i).length + 4)
      fun s hs' => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs'
      have small (d : ℕ) (hd : d ≤ f j) : (bitEncode d).length ≤ q.eval (bitEncode i).length :=
        (PolyRaw.length_encode_nat_mono (hd.trans (hf j))).trans (hq i)
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hs.1 j
      have := small (a j) (by omega)
      have := small (b j) (by omega)
      have := small (c j) (by omega)
      have := small (e j) (by omega)
      have := small (f j) le_rfl
      simp only [r, PolyRaw.length_encode_prod (β := ℕ)]
      omega
    · have hl := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
      simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      exact Nat.mul_le_mul hl (by omega)

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedTardiness
