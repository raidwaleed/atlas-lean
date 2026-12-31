/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Combinatorics.Enumerative.PatternContainment
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

private theorem exists_between {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : σ i < σ j) (hgap : (σ i : ℕ) + 1 ≠ σ j) :
    ∃ k : Fin n, (σ k : ℕ) = σ i + 1 ∧ σ k < σ j := by
  have hlt : (σ i : ℕ) + 1 < σ j := lt_of_le_of_ne hij hgap
  obtain ⟨k, hk⟩ := σ.surjective ⟨(σ i : ℕ) + 1, hlt.trans (σ j).isLt⟩
  exact ⟨k, congrArg Fin.val hk, by rw [hk]; exact hlt⟩

private theorem exists_132 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hking : ∀ i j : Fin n, (j : ℕ) = i + 1 →
      (σ i : ℕ) + 1 ≠ σ j ∧ (σ j : ℕ) + 1 ≠ σ i) :
    ∃ i j k : Fin n, i < j ∧ j < k ∧ σ i < σ k ∧ σ k < σ j := by
  by_contra! h
  -- Without a 132 pattern the entries strictly decrease.
  have anti (j : Fin n) : ∀ i < j, σ j < σ i := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro i hij
      -- By induction it suffices to compare `j` with its predecessor `p`.
      obtain ⟨p, hp⟩ : ∃ p : Fin n, (j : ℕ) = p + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      suffices hjp : σ j < σ p by
        rcases (show i ≤ p by omega).eq_or_lt with rfl | hip
        · exact hjp
        · exact hjp.trans (ih p (by omega) i hip)
      by_contra! hle
      obtain ⟨k, hk, hkj⟩ := exists_between σ
        (hle.lt_of_ne (σ.injective.ne (by omega))) (hking p j hp).1
      -- The value `σ p + 1` cannot occur after `j`, so it occurs before `p`.
      have hkp : k < p := by
        have hne : k ≠ p := by rintro rfl; omega
        have hne' : k ≠ j := hkj.ne ∘ congrArg σ
        have hjk : ¬ j < k := fun hjk => (h p j k (by omega) hjk (by omega)).not_gt hkj
        omega
      -- The entry after it is `σ p`, against `hking`, or lies between `σ p` and `σ p + 1`.
      obtain ⟨q, hq⟩ : ∃ q : Fin n, (q : ℕ) = k + 1 := ⟨⟨k + 1, by omega⟩, rfl⟩
      have hqk := ih q (by omega) k (by omega)
      rcases (show q ≤ p by omega).eq_or_lt with rfl | hqp
      · exact (hking k q hq).2 hk.symm
      · have := ih p (by omega) q hqp
        omega
  -- The value just above the second entry then cannot occur at any position.
  obtain ⟨k, hk, hk0⟩ := exists_between σ (anti ⟨1, hn⟩ ⟨0, by omega⟩ (by simp)) (hking _ _ rfl).2
  rcases lt_trichotomy k ⟨1, hn⟩ with hk1 | rfl | hk1
  · exact hk0.ne (congrArg σ (Fin.ext (Nat.lt_one_iff.mp hk1)))
  · omega
  · have := anti k _ hk1
    omega

private theorem hasPattern_pair {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n}
    (hij : i < j) (π : Fin 2 → Fin 2)
    (h₁ : σ i < σ j ↔ π 0 < π 1) (h₂ : σ j < σ i ↔ π 1 < π 0) : HasPattern σ π := by
  refine ⟨![i, j], ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact hij
      | exact False.elim (by revert hab; decide)
  · intro a b
    fin_cases a <;> fin_cases b <;> first
      | exact h₁
      | exact h₂
      | exact iff_of_false (lt_irrefl _) (lt_irrefl _)

private theorem hasPattern_132 {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j k : Fin n}
    (hij : i < j) (hjk : j < k) (hik : σ i < σ k) (hkj : σ k < σ j) :
    HasPattern σ ![0, 2, 1] := by
  refine ⟨![i, j, k], ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact hij
      | exact hjk
      | exact hij.trans hjk
      | exact False.elim (by revert hab; decide)
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [hik, hkj, hik.trans hkj,
      hik.not_gt, hkj.not_gt, (hik.trans hkj).not_gt]

/-- Reversing two consecutive positions makes their reversals consecutive in the opposite order. -/
public theorem rev_adjacent {n : ℕ} {i j : Fin n} (h : (j : ℕ) = i + 1) :
    (i.rev : ℕ) = (j.rev : ℕ) + 1 := by
  simp only [Fin.val_rev]
  have := j.isLt
  omega

/-- Reversing positions preserves the king condition that no adjacent entries differ by one. -/
public theorem king_reverse {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hking : ∀ i j : Fin n, (j : ℕ) = i + 1 →
      (σ i : ℕ) + 1 ≠ σ j ∧ (σ j : ℕ) + 1 ≠ σ i) :
    ∀ i j : Fin n, (j : ℕ) = i + 1 →
      ((Fin.revPerm.trans σ) i : ℕ) + 1 ≠ (Fin.revPerm.trans σ) j ∧
      ((Fin.revPerm.trans σ) j : ℕ) + 1 ≠ (Fin.revPerm.trans σ) i :=
  fun i j h => (hking j.rev i.rev (rev_adjacent h)).symm

private theorem king_complement {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hking : ∀ i j : Fin n, (j : ℕ) = i + 1 →
      (σ i : ℕ) + 1 ≠ σ j ∧ (σ j : ℕ) + 1 ≠ σ i) :
    ∀ i j : Fin n, (j : ℕ) = i + 1 →
      ((σ.trans Fin.revPerm) i : ℕ) + 1 ≠ (σ.trans Fin.revPerm) j ∧
      ((σ.trans Fin.revPerm) j : ℕ) + 1 ≠ (σ.trans Fin.revPerm) i := by
  intro i j h
  obtain ⟨h₁, h₂⟩ := hking i j h
  refine ⟨fun e => h₂ ?_, fun e => h₁ ?_⟩
  · simpa using (rev_adjacent e.symm).symm
  · simpa using (rev_adjacent e.symm).symm

private theorem hasPattern_of_reverse {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Fin k → Fin k}
    (h : HasPattern (Fin.revPerm.trans σ) π) : HasPattern σ (π ∘ Fin.rev) := by
  obtain ⟨e, he, hπ⟩ := h
  exact ⟨fun i => (e i.rev).rev,
    fun i j hij => Fin.rev_lt_rev.mpr (he _ _ (Fin.rev_lt_rev.mpr hij)),
    fun i j => hπ i.rev j.rev⟩

private theorem hasPattern_of_complement {n k : ℕ} {σ : Equiv.Perm (Fin n)} {π : Fin k → Fin k}
    (h : HasPattern (σ.trans Fin.revPerm) π) : HasPattern σ (Fin.rev ∘ π) := by
  obtain ⟨e, he, hπ⟩ := h
  refine ⟨e, he, fun i j => ?_⟩
  exact Fin.rev_lt_rev.symm.trans ((hπ j i).trans Fin.rev_lt_rev.symm)

/-- **King permutations of length at least $2$ contain $12$, $21$, $132$, $213$, $231$ and $312$.**
For every $n \ge 2$, every permutation $\sigma$ of $\{0, 1, \dots, n - 1\}$ in which adjacent
entries never differ by exactly $1$, that is, $|\sigma(i + 1) - \sigma(i)| \ne 1$ whenever
$i + 1 < n$, contains each of the classical patterns $12$, $21$, $132$, $213$, $231$ and $312$.

Theorem 1 also lists nine partially ordered patterns that no such permutation avoids; they are
not part of this statement.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Theorem 1 (`integers-2026-A59-thm-1`). -/
public theorem king_permutation_hasPattern_classical (n : ℕ) (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n))
    (hking : ∀ i j : Fin n, (j : ℕ) = i + 1 →
      (σ i : ℕ) + 1 ≠ σ j ∧ (σ j : ℕ) + 1 ≠ σ i) :
    HasPattern σ ![0, 1] ∧ HasPattern σ ![1, 0] ∧ HasPattern σ ![0, 2, 1] ∧
      HasPattern σ ![1, 0, 2] ∧ HasPattern σ ![1, 2, 0] ∧ HasPattern σ ![2, 0, 1] := by
  have h132 (τ : Equiv.Perm (Fin n)) (hτ : ∀ i j : Fin n, (j : ℕ) = i + 1 →
      (τ i : ℕ) + 1 ≠ τ j ∧ (τ j : ℕ) + 1 ≠ τ i) : HasPattern τ ![0, 2, 1] := by
    obtain ⟨i, j, k, hij, hjk, hik, hkj⟩ := exists_132 hn τ hτ
    exact hasPattern_132 hij hjk hik hkj
  obtain ⟨i, j, k, hij, hjk, hik, hkj⟩ := exists_132 hn σ hking
  refine ⟨hasPattern_pair (hij.trans hjk) ![0, 1]
      (iff_of_true hik (by decide)) (iff_of_false hik.not_gt (by decide)),
    hasPattern_pair hjk ![1, 0]
      (iff_of_false hkj.not_gt (by decide)) (iff_of_true hkj (by decide)),
    hasPattern_132 hij hjk hik hkj, ?_, ?_, ?_⟩
  · have hp : (Fin.rev ∘ (![0, 2, 1] : Fin 3 → Fin 3)) ∘ Fin.rev = ![1, 0, 2] := by
      funext a; fin_cases a <;> decide
    rw [← hp]
    exact hasPattern_of_reverse
      (hasPattern_of_complement (h132 _ (king_complement (king_reverse hking))))
  · have hp : (![0, 2, 1] : Fin 3 → Fin 3) ∘ Fin.rev = ![1, 2, 0] := by
      funext a; fin_cases a <;> decide
    rw [← hp]
    exact hasPattern_of_reverse (h132 _ (king_reverse hking))
  · have hp : Fin.rev ∘ (![0, 2, 1] : Fin 3 → Fin 3) = ![2, 0, 1] := by
      funext a; fin_cases a <;> decide
    rw [← hp]
    exact hasPattern_of_complement (h132 _ (king_complement hking))

end MetaMathlibExt
