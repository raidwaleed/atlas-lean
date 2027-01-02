/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.StorageCapacity
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Returning volumes in a spill-capped reservoir

A period may return the starting balance even if some demand went unmet.

## i. Overview

All volumes use the same unit. Inflow `Q` enters before demand `D` is withdrawn, and
only then is any excess over capacity `C` spilled. There is no evaporation, seepage or
lower cutoff. The signed deficits in `deficitList D Q` are demand minus inflow.

## ii. Key results

- `CappedStorage.period_map_and_fixed_points` classifies endpoint returns.
- `CappedStorage.returning_starts_iff_two_cycles` also tests every intermediate balance.

## iii. Table of contents

- A. Balances and repeated records
- B. The period map
- C. Feasible returns

## iv. References

- `PhyslibExt.EarthScience.StorageCapacity` for the full-start identity and feasibility.
- [P. C. Yannopoulos and A. C. Demetracopoulos, *A Novel Methodology for Multiple-Year
  Regulation of Reservoir Active Storage Capacity*, Water 10 (2018), article 1254
  (§2, equation (5) and Tables 1–3)][yannopoulos2018regulation] (not read; unverified),
  for repeated-record sizing only.
  The fixed-point and return criteria are derived here.
-/

@[expose] public section

open EarthScience

namespace CappedStorage

variable {n : ℕ} (C : ℝ) (Q D : Fin n → ℝ)

/-! ## A. Balances and repeated records -/

/-- Balance from `s` after the first `t` steps of the record, or all `n` steps if `t > n`.
Each step withdraws the demand after inflow, then caps at `C` without erasing shortfalls. -/
noncomputable def balance (s : ℝ) (t : ℕ) : ℝ :=
  ((deficitList D Q).take t).foldl (fun v d => min C (v - d)) s

/-- A returning start ends at its initial volume and stays in `[0,C]` at every recorded
instant, including time zero and time `n`. -/
def returns (s : ℝ) : Prop :=
  balance C Q D s n = s ∧ ∀ t ≤ n, balance C Q D s t ∈ Set.Icc 0 C

/-- The two consecutive records have the same list of signed deficits twice. -/
private lemma deficits_twice :
    deficitList (Fin.append D D) (Fin.append Q Q) = deficitList D Q ++ deficitList D Q := by
  unfold deficitList
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]

/-- During the second copy the balance starts from the actual endpoint of the first copy. -/
private lemma balance_join (s : ℝ) (t : ℕ) :
    balance C (Fin.append Q Q) (Fin.append D D) s (n + t) =
      balance C Q D (balance C Q D s n) t := by
  have len : (deficitList D Q).length = n := List.length_ofFn
  have hj := List.take_length_add_append (l₁ := deficitList D Q) (l₂ := deficitList D Q) t
  rw [len] at hj
  unfold balance
  rw [deficits_twice, hj, List.foldl_append, List.take_of_length_le len.le]

/-! ## B. The period map -/

/-- In a recorded step, the cap applies after inflow and withdrawal. -/
private lemma balance_succ (s : ℝ) (t : ℕ) (ht : t < n) :
    balance C Q D s (t + 1) = min C (balance C Q D s t + Q ⟨t, ht⟩ - D ⟨t, ht⟩) := by
  have h : t < (deficitList D Q).length := by simpa [deficitList] using ht
  unfold balance
  rw [← List.take_concat_get' _ _ h, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have get : (deficitList D Q)[t] = D ⟨t, ht⟩ - Q ⟨t, ht⟩ := List.getElem_ofFn h
  rw [get, sub_sub_eq_add_sub]

/-- From any balance at or below the cap, a prefix ends at the smaller of the uncapped
balance and the full-start balance. -/
private lemma balance_eq_min {s : ℝ} (hs : s ≤ C) (t : ℕ) (ht : t ≤ n) :
    balance C Q D s t = min (s - suffixDeficitSum D Q 0 t) (C - requiredStorageAt D Q t) := by
  rw [← storage_eq_capacity_sub_requiredStorageAt D Q C (balance C Q D C) rfl
    (balance_succ C Q D C) t ht]
  simp only [suffixDeficitSum, List.drop_zero, Nat.sub_zero, balance]
  induction t with
  | zero => simp [min_eq_left hs]
  | succ t ih =>
    have h : t < (deficitList D Q).length := by simpa [deficitList] using ht
    rw [List.sum_take_succ _ _ h, ← List.take_concat_get' _ _ h]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (Nat.le_of_succ_le ht), ← min_sub_sub_right, sub_add_eq_sub_sub, min_left_comm]

/-- For any finite record, including an empty one, and real capacity, inflows and demands,
the last balance from `s ≤ C` is the smaller of `s` minus net demand `A` and the full-start
endpoint `U`. It is at most `C`. The fixed points on `s ≤ C` are absent for `A > 0`,
just `U` for `A < 0`, and the whole ray `s ≤ U` for `A = 0`. -/
lemma period_map_and_fixed_points_real :
    let A := suffixDeficitSum D Q 0 n
    let U := C - requiredStorageAt D Q n
    let F := fun s => balance C Q D s n
    let fixed := {s | s ≤ C ∧ F s = s}
    (∀ s ≤ C, F s ≤ C ∧ F s = min (s - A) U) ∧
      (0 < A → fixed = ∅) ∧ (A < 0 → fixed = {U}) ∧ (A = 0 → fixed = Set.Iic U) := by
  dsimp only
  have hU := sub_le_self C (requiredStorageAt_nonneg D Q n)
  have hF := fun s (hs : s ≤ C) => balance_eq_min C Q D hs n le_rfl
  refine ⟨fun s hs => ⟨?_, hF s hs⟩, ?_, ?_, ?_⟩
  · rw [hF s hs]
    exact (min_le_right _ _).trans hU
  · intro hA
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro s ⟨hs, he⟩
    rw [hF s hs] at he
    exact hA.not_ge ((le_sub_self_iff s).mp (he.ge.trans (min_le_left _ _)))
  · intro hA
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, he⟩
      rw [hF s hs, min_eq_iff] at he
      exact he.elim (fun h => (hA.ne (sub_eq_self.mp h.1)).elim) (fun h => h.1.symm)
    · rintro rfl
      exact ⟨hU, (hF _ hU).trans (min_eq_right ((le_sub_self_iff _).mpr hA.le))⟩
  · intro hA
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · rintro ⟨hs, he⟩
      rw [hF s hs, hA, sub_zero, min_eq_left_iff] at he
      exact he
    · intro hs
      exact ⟨hs.trans hU, by rw [hF s (hs.trans hU), hA, sub_zero, min_eq_left hs]⟩

/-- A physical record can have a fixed starting volume but an intermediate shortfall.
Another physical record has a negative endpoint even from a full start. -/
private lemma shortfall_examples :
    (∃ (c : ℝ) (q d : Fin 2 → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, 0 ≤ d i) ∧
      ∃ s ∈ Set.Icc 0 c, balance c q d s 2 = s ∧ balance c q d s 1 < 0) ∧
    (∃ (c : ℝ) (q d : Fin 1 → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, 0 ≤ d i) ∧
      c - requiredStorageAt d q 1 < 0) := by
  constructor
  · refine ⟨1, ![0, 1], ![1, 0], zero_le_one, by simp [Fin.forall_fin_two],
      by simp [Fin.forall_fin_two], 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    norm_num [balance, deficitList, List.ofFn_succ]
  · refine ⟨1, fun _ => 0, fun _ => 2, zero_le_one, fun _ => le_rfl, by norm_num, ?_⟩
    rw [requiredStorageAt_succ _ _ (Nat.zero_lt_succ 0), requiredStorageAt_zero]
    norm_num

/-- **Period map for capped storage.** For a nonempty period with nonnegative capacity `C`,
inflows `Q` and demands `D`, the endpoint from any real `s ≤ C` is `min (s - A) U ≤ C`,
where `A` is net demand and `U` is capacity minus the terminal storage deficit. The fixed
points are empty for positive net demand, the singleton `{U}` for surplus, and `(-∞, U]`
for equal totals. A fixed volume can have an intermediate shortfall, and the full-start
endpoint can be negative. The length and sign hypotheses specify the physical setting;
the endpoint calculation does not need them. -/
lemma period_map_and_fixed_points (_hn : 0 < n) (_hC : 0 ≤ C)
    (_hQ : ∀ i, 0 ≤ Q i) (_hD : ∀ i, 0 ≤ D i) :
    let A := suffixDeficitSum D Q 0 n
    let U := C - requiredStorageAt D Q n
    let F := fun s => balance C Q D s n
    let fixed := {s | s ≤ C ∧ F s = s}
    ((∀ s ≤ C, F s ≤ C ∧ F s = min (s - A) U) ∧
      (0 < A → fixed = ∅) ∧ (A < 0 → fixed = {U}) ∧ (A = 0 → fixed = Set.Iic U)) ∧
    (∃ (c : ℝ) (q d : Fin 2 → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, 0 ≤ d i) ∧
      ∃ s ∈ Set.Icc 0 c, balance c q d s 2 = s ∧ balance c q d s 1 < 0) ∧
    (∃ (c : ℝ) (q d : Fin 1 → ℝ), 0 ≤ c ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, 0 ≤ d i) ∧
      c - requiredStorageAt d q 1 < 0) :=
  ⟨period_map_and_fixed_points_real C Q D, shortfall_examples⟩

/-! ## C. Feasible returns -/

/-- **Returning starts for real records.** Write `A` for net demand, `L` for its largest
prefix value (including zero), `U` for the endpoint from full storage and `W` for the
worst deficit in two consecutive records without resetting at the join. A start returning
with every balance in `[0,C]` exists exactly when `W ≤ C` and `A ≤ 0`. Then `U` returns
and its path is capacity minus the second record's deficits. With sufficient capacity,
strict surplus gives only `U`, and equal totals give `[L,U]`. No sign or nonemptiness
assumptions are needed. -/
lemma returning_starts_iff_two_cycles_real :
    let A := suffixDeficitSum D Q 0 n
    let U := C - requiredStorageAt D Q n
    let W := worstRequiredStorage (Fin.append D D) (Fin.append Q Q)
    let L := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (suffixDeficitSum D Q 0)
    ((∃ s, returns C Q D s) ↔ W ≤ C ∧ A ≤ 0) ∧
      (W ≤ C → A ≤ 0 → balance C Q D C n = U ∧
        (∀ t ≤ n, balance C Q D U t = C - requiredStorageAt (Fin.append D D) (Fin.append Q Q)
          (n + t) ∧ balance C Q D U t ∈ Set.Icc 0 C) ∧ balance C Q D U n = U) ∧
      (W ≤ C → A < 0 → {s | returns C Q D s} = {U}) ∧
      (W ≤ C → A = 0 → L ≤ U ∧ {s | returns C Q D s} = Set.Icc L U) := by
  intro A U W L
  let Q₂ := Fin.append Q Q
  let D₂ := Fin.append D D
  have hU : U ≤ C := sub_le_self C (requiredStorageAt_nonneg D Q n)
  have full : balance C Q D C n = U := storage_eq_capacity_sub_requiredStorageAt D Q C
    (balance C Q D C) rfl (balance_succ C Q D C) n le_rfl
  have second (t : ℕ) (ht : t ≤ n) : balance C Q D U t = C - requiredStorageAt D₂ Q₂ (n + t) := by
    have h := storage_eq_capacity_sub_requiredStorageAt D₂ Q₂ C (balance C Q₂ D₂ C) rfl
      (balance_succ C Q₂ D₂ C) (n + t) (Nat.add_le_add_left ht n)
    rw [balance_join, full] at h
    exact h
  have ret (hw : W ≤ C) (ha : A ≤ 0) : returns C Q D U := by
    refine ⟨(balance_eq_min C Q D hU n le_rfl).trans (min_eq_right ((le_sub_self_iff U).mpr ha)),
      fun t ht => ?_⟩
    rw [second t ht]
    exact ⟨sub_nonneg.mpr (((requiredStorageAt_le_worst_and_exists_eq D₂ Q₂).1 _).trans hw),
      sub_le_self C (requiredStorageAt_nonneg D₂ Q₂ _)⟩
  have bounds (s : ℝ) (hs : returns C Q D s) : L ≤ s ∧ s ≤ U := by
    have hc : s ≤ C := (hs.2 0 (Nat.zero_le n)).2
    refine ⟨(Finset.sup'_le_iff _ _).mpr ?_, ?_⟩
    · intro t ht
      have ht' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      exact sub_nonneg.mp ((hs.2 t ht').1.trans
        ((balance_eq_min C Q D hc t ht').le.trans (min_le_left _ _)))
    · exact hs.1.ge.trans ((balance_eq_min C Q D hc n le_rfl).le.trans (min_le_right _ _))
  refine ⟨⟨?_, fun h => ⟨U, ret h.1 h.2⟩⟩, ?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    have hc : s ≤ C := (hs.2 0 (Nat.zero_le n)).2
    refine ⟨(storage_feasible_iff D₂ Q₂ C (balance C Q₂ D₂ C) rfl
      (balance_succ C Q₂ D₂ C)).mp ?_, (le_sub_self_iff s).mp ?_⟩
    · intro t ht
      have mono : Monotone fun v => balance C Q₂ D₂ v t :=
        List.foldl_monotone (f := fun x d : ℝ => min C (x - d))
          (fun d _ _ h => min_le_min_left C (sub_le_sub_right h d)) _
      refine le_trans ?_ (mono hc)
      change 0 ≤ balance C (Fin.append Q Q) (Fin.append D D) s t
      rcases le_total t n with h | h
      · have hlen : t ≤ (deficitList D Q).length := by simpa [deficitList] using h
        rw [balance, deficits_twice, List.take_append_of_le_length hlen]
        exact (hs.2 t h).1
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [balance_join, hs.1]
        exact (hs.2 k (Nat.le_of_add_le_add_left ht)).1
    · exact hs.1.ge.trans ((balance_eq_min C Q D hc n le_rfl).le.trans (min_le_left _ _))
  · intro hw ha
    exact ⟨full, fun t ht => ⟨second t ht, (ret hw ha).2 t ht⟩, (ret hw ha).1⟩
  · intro hw ha
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨ret hw ha.le, ?_⟩
    intro s hs
    have he := (period_map_and_fixed_points_real C Q D).2.2.1 ha
    exact (Set.eq_singleton_iff_unique_mem.mp he).2 s ⟨(hs.2 0 (Nat.zero_le n)).2, hs.1⟩
  · intro hw ha
    have hu := ret hw ha.le
    refine ⟨(bounds U hu).1, ?_⟩
    ext s
    refine ⟨bounds s, fun hs => ?_⟩
    have hc := hs.2.trans hU
    refine ⟨?_, fun t ht => ?_⟩
    · change suffixDeficitSum D Q 0 n = 0 at ha
      rw [balance_eq_min C Q D hc n le_rfl, ha, sub_zero, min_eq_left hs.2]
    · have hl := (Finset.sup'_le_iff _ _).mp hs.1 t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have hfull := (hu.2 t ht).1.trans ((balance_eq_min C Q D hU t ht).le.trans (min_le_right _ _))
      rw [balance_eq_min C Q D hc t ht]
      exact ⟨le_min (sub_nonneg.mpr hl) hfull,
        (min_le_right _ _).trans (sub_le_self C (requiredStorageAt_nonneg D Q t))⟩

/-- **Returning starts in two consecutive storage records.** For a nonempty period of
nonnegative inflows and demands at nonnegative capacity `C`, a returning start exists
exactly when the two-copy capacity `W` is covered and net demand `A` is
nonpositive. Under these conditions the full-start endpoint `U` returns, following
capacity minus the continuing deficit at times `n` through `2n`. With `W ≤ C`, all
returning starts form `{U}` for strict surplus or `[L,U]` for equal totals, with `L` the
maximum prefix net demand including zero. The endpoints may coincide. The length and sign
hypotheses describe the physical setting and are not needed for the algebraic criterion. -/
lemma returning_starts_iff_two_cycles (_hn : 0 < n) (_hC : 0 ≤ C)
    (_hQ : ∀ i, 0 ≤ Q i) (_hD : ∀ i, 0 ≤ D i) :
    let A := suffixDeficitSum D Q 0 n
    let U := C - requiredStorageAt D Q n
    let W := worstRequiredStorage (Fin.append D D) (Fin.append Q Q)
    let L := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (suffixDeficitSum D Q 0)
    ((∃ s, returns C Q D s) ↔ W ≤ C ∧ A ≤ 0) ∧
      (W ≤ C → A ≤ 0 → balance C Q D C n = U ∧
        (∀ t ≤ n, balance C Q D U t = C - requiredStorageAt (Fin.append D D) (Fin.append Q Q)
          (n + t) ∧ balance C Q D U t ∈ Set.Icc 0 C) ∧ balance C Q D U n = U) ∧
      (W ≤ C → A < 0 → {s | returns C Q D s} = {U}) ∧
      (W ≤ C → A = 0 → L ≤ U ∧ {s | returns C Q D s} = Set.Icc L U) :=
  returning_starts_iff_two_cycles_real C Q D

end CappedStorage
