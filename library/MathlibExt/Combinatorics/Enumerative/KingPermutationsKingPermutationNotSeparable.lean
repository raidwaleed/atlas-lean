/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Combinatorics.Enumerative.PatternContainment
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# King permutations contain a nonseparable pattern

Every king permutation of length at least two contains `2413` or `3142`.
The proof finds an adjacent consecutive pair in an injective finite sequence whose values
form an interval and which avoids both patterns, by deleting a maximum and inducting on
a smaller interval block.

## References

* Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
  INTEGERS 26 (2026), Article A59, Theorem 2.
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

private def AvoidFour {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d →
    (f c < f a → f a < f d → f d < f b → False) ∧
    (f b < f d → f d < f a → f a < f c → False)

private def IntervalImage {n : ℕ} (f : Fin n → ℕ) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ k : ℕ, f a ≤ k → k ≤ f b → ∃ r ∈ s, f r = k

private theorem adjacent_bond {n : ℕ} (f : Fin n → ℕ) (hinj : Function.Injective f)
    (avoid : AvoidFour f) (s : Finset (Fin n)) (hs : s.Nontrivial)
    (closed : IntervalImage f s) :
    ∃ p ∈ s, ∃ q ∈ s, p < q ∧
      (∀ r ∈ s, p < r → r < q → False) ∧ (f p + 1 = f q ∨ f q + 1 = f p) := by
  induction s using Finset.strongInductionOn with | _ s ih => ?_
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs.nonempty
  have max_lt {r : Fin n} (hr : r ∈ s) (hne : r ≠ m) : f r < f m :=
    lt_of_le_of_ne (hmax r hr) (fun h => hne (hinj h))
  have tclosed : IntervalImage f (s.erase m) := by
    intro a ha b hb k hak hkb
    obtain ⟨r, hr, hfr⟩ := closed a (Finset.mem_of_mem_erase ha) b
      (Finset.mem_of_mem_erase hb) k hak hkb
    exact ⟨r, by grind, hfr⟩
  obtain ⟨p, hp⟩ | ht := (hs.erase_nonempty (a := m)).exists_eq_singleton_or_nontrivial
  · obtain rfl : s = {m, p} := by rw [← hp, Finset.insert_erase hm]
    have hpm : p ≠ m := Finset.ne_of_mem_erase (hp ▸ Finset.mem_singleton_self p)
    obtain ⟨r, hr, hfr⟩ := closed p (by simp) m hm (f p + 1) (by omega) (max_lt (by simp) hpm)
    have hrm : f p + 1 = f m := by grind
    rcases lt_or_gt_of_ne hpm with h | h
    · exact ⟨p, by simp, m, hm, h, by grind, .inl hrm⟩
    · exact ⟨m, hm, p, by simp, h, by grind, .inr hrm⟩
  · obtain ⟨p, hp, q, hq, hpq, hadj, hbond⟩ := ih _ (Finset.erase_ssubset hm) ht tclosed
    obtain ⟨hpm, hps⟩ := Finset.mem_erase.mp hp
    obtain ⟨hqm, hqs⟩ := Finset.mem_erase.mp hq
    by_cases hpmq : p < m ∧ m < q
    · have hfp := max_lt hps hpm
      have hfq := max_lt hqs hqm
      -- The positions with value at least that of both `p` and `q` form a smaller block.
      let u := s.filter (fun r => f p ≤ f r ∧ f q ≤ f r)
      have uclosed : IntervalImage f u := by
        intro a ha b hb k hak hkb
        obtain ⟨r, hr, hfr⟩ := closed a (Finset.mem_of_mem_filter a ha) b
          (Finset.mem_of_mem_filter b hb) k hak hkb
        exact ⟨r, by grind, hfr⟩
      have hmu : m ∈ u := Finset.mem_filter.mpr ⟨hm, hfp.le, hfq.le⟩
      have hun : u.Nontrivial := by
        rcases hbond with h | h
        · exact ⟨m, hmu, q, Finset.mem_filter.mpr ⟨hqs, by omega, le_rfl⟩, hqm.symm⟩
        · exact ⟨m, hmu, p, Finset.mem_filter.mpr ⟨hps, le_rfl, by omega⟩, hpm.symm⟩
      obtain ⟨a, ha, b, hb, hab, habadj, habbond⟩ := ih u (by grind) hun uclosed
      obtain ⟨has, hpa, hqa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbs, hpb, hqb⟩ := Finset.mem_filter.mp hb
      refine ⟨a, has, b, hbs, hab, fun r hr har hrb => habadj r ?_ har hrb, habbond⟩
      clear ih closed tclosed uclosed hun hmu habadj habbond
      rcases hbond with h | h
      · have := avoid a p m q
        have := avoid p m r b
        grind
      · have := avoid p m q b
        have := avoid a r m q
        grind
    · exact ⟨p, hps, q, hqs, hpq, by grind, hbond⟩

/-- **No king permutation of length at least $2$ is separable.** For every $n \ge 2$, every
permutation $\sigma$ of $\{0, 1, \dots, n - 1\}$ in which adjacent entries never differ by exactly
$1$, that is, $|\sigma(i + 1) - \sigma(i)| \ne 1$ whenever $i + 1 < n$, contains the classical
pattern $2413$ or the classical pattern $3142$. Since the separable permutations are those
avoiding both $2413$ and $3142$, no such permutation is separable.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Theorem 2 (`integers-2026-A59-thm-2`). -/
public theorem king_permutation_not_separable (n : ℕ) (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n))
    (hking : ∀ i j : Fin n, (j : ℕ) = i + 1 →
      (σ i : ℕ) + 1 ≠ σ j ∧ (σ j : ℕ) + 1 ≠ σ i) :
    HasPattern σ ![1, 3, 0, 2] ∨ HasPattern σ ![2, 0, 3, 1]
    := by
  by_contra h
  have avoid : AvoidFour (fun i => (σ i : ℕ)) := by
    intro a b c d hab hbc hcd
    constructor
    · intro hca had hdb
      dsimp only at hca had hdb
      apply h
      left
      rw [hasPattern_iff_exists_orderEmbedding]
      refine ⟨OrderEmbedding.ofStrictMono ![a, b, c, d] ?_, ?_⟩
      · apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i <;> simpa
      · intro i j
        change σ (![a, b, c, d] i) < σ (![a, b, c, d] j) ↔
          (![1, 3, 0, 2] : Fin 4 → Fin 4) i < (![1, 3, 0, 2] : Fin 4 → Fin 4) j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.lt_def] <;> omega
    · intro hbd hda hac
      dsimp only at hbd hda hac
      apply h
      right
      rw [hasPattern_iff_exists_orderEmbedding]
      refine ⟨OrderEmbedding.ofStrictMono ![a, b, c, d] ?_, ?_⟩
      · apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i <;> simpa
      · intro i j
        change σ (![a, b, c, d] i) < σ (![a, b, c, d] j) ↔
          (![2, 0, 3, 1] : Fin 4 → Fin 4) i < (![2, 0, 3, 1] : Fin 4 → Fin 4) j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.lt_def] <;> omega
  have hs : (Finset.univ : Finset (Fin n)).Nontrivial := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    simp
  have closed : IntervalImage (fun i => (σ i : ℕ)) Finset.univ := by
    intro a ha b hb k hak hkb
    obtain ⟨r, hr⟩ := σ.surjective ⟨k, lt_of_le_of_lt hkb (σ b).isLt⟩
    exact ⟨r, Finset.mem_univ _, congrArg Fin.val hr⟩
  obtain ⟨i, _, j, _, hij, hadj, hbond⟩ := adjacent_bond (fun i => (σ i : ℕ))
    (fun a b e => σ.injective (Fin.ext e)) avoid Finset.univ hs closed
  have hstep : (j : ℕ) = i + 1 := by
    by_contra hstep
    let k : Fin n := ⟨(i : ℕ) + 1, by omega⟩
    exact hadj k (Finset.mem_univ _) (Nat.lt_succ_self _) (by
      change (i : ℕ) + 1 < (j : ℕ)
      omega)
  exact hbond.elim (hking i j hstep).1 (hking i j hstep).2

end

end MetaMathlibExt
