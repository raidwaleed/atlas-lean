/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.RadicalTower
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.Nat.Factors
import Mathlib.Order.RelSeries
import Mathlib.Tactic.Choose

/-!
# Refining a radical tower to prime exponents

`RadicalRefinement.prime_refinement` replaces one adjunction by a tower of powers of its
chosen generator, and refines a finite tower without changing its terminal field.
-/

open IntermediateField

namespace RadicalRefinement

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- A prime-exponent adjunction with the new generator chosen from `s`. -/
private def primeStep (s : Set L) : SetRel (IntermediateField F L) (IntermediateField F L) :=
  {pair | ∃ u : L, ∃ p : ℕ, p.Prime ∧ u ∈ s ∧ u ^ p ∈ pair.1 ∧
    pair.2 = pair.1 ⊔ adjoin F {u}}

/-- Recover the generators and exponents from the adjacent fields of a chain. -/
private lemma tower_of_prime_series {s : Set L} (S : RelSeries (primeStep (F := F) s))
    (hS : S.head = ⊥) :
    ∃ T : RadicalTower F L, T.K (Fin.last T.m) = S.last ∧ T.m = S.length ∧
      ∀ i, (T.n i).Prime ∧ T.u i ∈ s := by
  have step (i : Fin S.length) : ∃ u : L, ∃ p : ℕ, p.Prime ∧ u ∈ s ∧ u ^ p ∈ S i.castSucc ∧
      S i.succ = S i.castSucc ⊔ adjoin F {u} := S.step i
  choose u p hp hu hpow hadj using step
  let T : RadicalTower F L := {
    m := S.length
    K := S
    u := u
    n := p
    K_zero := hS
    u_mem := fun i => by
      rw [hadj i]
      exact adjoin_simple_le_iff.mp le_sup_right
    n_pos := fun i => (hp i).pos
    K_succ := fun i => by rw [hadj i, ← Set.union_singleton, adjoin_union, adjoin_self]
    pow_mem := hpow }
  exact ⟨T, rfl, rfl, fun i => ⟨hp i, hu i⟩⟩

/-- Append the adjunction of `u`, using one step for each prime in `ps`. -/
private lemma extend_prime_series {s : Set L} (S : RelSeries (primeStep (F := F) s))
    (u : L) (hu : ∀ j : ℕ, 0 < j → u ^ j ∈ s) (ps : List ℕ)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hpow : u ^ ps.prod ∈ S.last) :
    ∃ T : RelSeries (primeStep (F := F) s), T.head = S.head ∧
      T.last = S.last ⊔ adjoin F {u} ∧ T.length = S.length + ps.length := by
  induction ps generalizing S with
  | nil =>
    have h : u ∈ S.last := by simpa using hpow
    exact ⟨S, rfl, (sup_eq_left.mpr (adjoin_simple_le_iff.mpr h)).symm, rfl⟩
  | cons p ps ih =>
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hpos := List.prod_pos (fun q hq => (hps q hq).pos)
    -- The p-th power of the first new generator is the original power of u.
    let K := S.last ⊔ adjoin F {u ^ ps.prod}
    have hstep : (S.last, K) ∈ primeStep s := by
      refine ⟨u ^ ps.prod, p, hp p List.mem_cons_self, hu _ hpos, ?_, rfl⟩
      rw [← pow_mul, Nat.mul_comm]
      exact hpow
    have hmem : u ^ ps.prod ∈ (S.snoc K hstep).last := by
      rw [RelSeries.last_snoc]
      exact adjoin_simple_le_iff.mp le_sup_right
    obtain ⟨T, hhead, hlast, hlen⟩ := ih (S.snoc K hstep) hps hmem
    have hle : adjoin F {u ^ ps.prod} ≤ adjoin F {u} :=
      adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self F u) _)
    refine ⟨T, hhead.trans (RelSeries.head_snoc _ _ _), ?_, ?_⟩
    · rw [hlast, RelSeries.last_snoc]
      unfold K
      rw [sup_assoc, sup_eq_right.mpr hle]
    · rw [hlen, List.length_cons]
      change S.length + 1 + ps.length = S.length + (ps.length + 1)
      omega

/-- **A radical tower can be refined to prime exponents.** In an extension $L/F$, let $K$ be
an intermediate field and $u\in L$ satisfy $u^n\in K$ for a positive integer $n$. There is a
radical tower over $K$ ending at $K(u)$ whose generators are positive powers of $u$ and whose
exponents are prime. For $n=1$ it has no steps.

Every finite radical tower over $F$ inside $L$ admits a tower with the same terminal field,
prime exponents, and generators that are positive powers of the original generators. The
exponents need not be the degrees of the corresponding extensions. -/
public theorem prime_refinement :
    (∀ (K : IntermediateField F L) (u : L) (n : ℕ), 0 < n → u ^ n ∈ K →
      ∃ S : RadicalTower K L, S.K (Fin.last S.m) = adjoin K {u} ∧ (n = 1 → S.m = 0) ∧
        ∀ i, (S.n i).Prime ∧ ∃ j : ℕ, 0 < j ∧ S.u i = u ^ j) ∧
    ∀ T : RadicalTower F L, ∃ S : RadicalTower F L,
      S.K (Fin.last S.m) = T.K (Fin.last T.m) ∧
        ∀ i, (S.n i).Prime ∧ ∃ k : Fin T.m, ∃ j : ℕ, 0 < j ∧ S.u i = T.u k ^ j := by
  constructor
  · intro K u n hn hu
    let s := {x : L | ∃ j : ℕ, 0 < j ∧ x = u ^ j}
    let A := RelSeries.singleton (primeStep (F := K) s) ⊥
    have hpow : u ^ n.primeFactorsList.prod ∈ A.last := by
      rw [Nat.prod_primeFactorsList hn.ne']
      exact mem_bot.mpr ⟨⟨u ^ n, hu⟩, rfl⟩
    obtain ⟨B, hhead, hlast, hlen⟩ := extend_prime_series A u (fun j hj => ⟨j, hj, rfl⟩)
      n.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) hpow
    obtain ⟨S, hS, hm, hs⟩ := tower_of_prime_series B hhead
    refine ⟨S, ?_, ?_, hs⟩
    · rw [hS, hlast, show A.last = ⊥ from rfl, bot_sup_eq]
    · rintro rfl
      rw [hm, hlen, Nat.primeFactorsList_one]
      rfl
  · intro T
    let s := {x : L | ∃ k : Fin T.m, ∃ j : ℕ, 0 < j ∧ x = T.u k ^ j}
    have reach (i : Fin (T.m + 1)) : ∃ A : RelSeries (primeStep (F := F) s),
        A.head = ⊥ ∧ A.last = T.K i := by
      induction i using Fin.induction with
      | zero => exact ⟨RelSeries.singleton _ ⊥, rfl, T.K_zero.symm⟩
      | succ i ih =>
        obtain ⟨A, hA, hlast⟩ := ih
        have hpow : T.u i ^ (T.n i).primeFactorsList.prod ∈ A.last := by
          rw [Nat.prod_primeFactorsList (T.n_pos i).ne', hlast]
          exact T.pow_mem i
        obtain ⟨B, hB, hend, -⟩ := extend_prime_series A (T.u i) (fun j hj => ⟨i, j, hj, rfl⟩)
          (T.n i).primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) hpow
        exact ⟨B, hB.trans hA, by
          rw [hend, hlast, T.K_succ, ← Set.union_singleton, adjoin_union, adjoin_self]⟩
    obtain ⟨A, hA, hend⟩ := reach (Fin.last T.m)
    obtain ⟨S, hS, -, hs⟩ := tower_of_prime_series A hA
    exact ⟨S, hS.trans hend, hs⟩

end RadicalRefinement
