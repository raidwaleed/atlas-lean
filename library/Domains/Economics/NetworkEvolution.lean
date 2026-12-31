/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SymmDiff
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.TreeWeight
import Domains.Biology.Dynamics.SystemsBiology
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Improving paths and stochastic stability of networks

Throughout: a network is a set of links between the members of a finite set `N`, and `u i g` is the
payoff of `i` in the network `g`. A change adds or deletes one link.

## Main definitions

* `Link`, `change`: the links, and the network after the change of one link.
* `IsImproving`, `Step`: the changes that the ends of the link make.
* `IsPairwiseStable`, `IsClosedCycle`: the pairwise stable networks and the closed cycles.
* `transition`, `IsStationary`: the random process in which the change of a random link is made if
  it is improving, with the opposite decision with probability `ε`, and its stationary
  distributions.
* `IsChangeTree`, `resistance`: trees of changes, and the number of their changes that are not
  improving.

## Main results

* `exists_path_and_stochasticStability`: improving changes lead from each network to a pairwise
  stable network or to a network of a closed cycle. If all links have positive probabilities and
  `0 < ε < 1`, the process has exactly one stationary distribution. It converges as `ε` tends to
  `0`, and the limit is positive exactly at the roots of the trees with the least resistance. These
  roots are pairwise stable or lie in closed cycles.

## References

* M. O. Jackson and A. Watts, "The evolution of social and economic networks", Journal of Economic
  Theory 106(2) (2002), 265–295 (not read; unverified).
-/

@[expose] public section

namespace Domains.Economics.NetworkEvolution

open Finset Relation Filter Topology Matrix
open MathlibExt.Biology.Dynamics.SystemsBiology

variable {N : Type*}

-- A link is an unordered pair of two different members of `N`.
abbrev Link (N : Type*) := {e : Sym2 N // ¬ e.IsDiag}

variable [DecidableEq N]

-- The network `g` after the change of the link `e`: `e` is deleted if it is in `g` and added if
-- not.
def change (g : Finset (Link N)) (e : Link N) : Finset (Link N) := symmDiff g {e}

-- The change of the link `e` of the network `g` is improving: a deletion if one of the two ends of
-- `e` strictly gains, an addition if no end loses and one of them strictly gains.
def IsImproving (u : N → Finset (Link N) → ℝ) (g : Finset (Link N)) (e : Link N) : Prop :=
  (∃ i ∈ e.1, u i g < u i (change g e)) ∧ (e ∉ g → ∀ i ∈ e.1, u i g ≤ u i (change g e))

-- An improving change leads from `g` to `h`.
def Step (u : N → Finset (Link N) → ℝ) (g h : Finset (Link N)) : Prop :=
  ∃ e, h = change g e ∧ IsImproving u g e

-- No end of a link of `g` gains by its deletion, and if one end `i` of a link that is not in `g`
-- gains by its addition, the other end `j` loses.
def IsPairwiseStable (u : N → Finset (Link N) → ℝ) (g : Finset (Link N)) : Prop :=
  (∀ e ∈ g, ∀ i ∈ e.1, u i (change g e) ≤ u i g) ∧
    ∀ e ∉ g, ∀ i j, e.1 = s(i, j) → u i g < u i (change g e) → u j (change g e) < u j g

-- The set `C` has at least two networks, improving changes lead from each of its networks to each
-- other one, and they do not lead out of `C`.
def IsClosedCycle (u : N → Finset (Link N) → ℝ) (C : Finset (Finset (Link N))) : Prop :=
  2 ≤ #C ∧ (∀ g ∈ C, ∀ h ∈ C, ReflTransGen (Step u) g h) ∧
    ∀ g ∈ C, ∀ h, ReflTransGen (Step u) g h → h ∈ C

variable [Fintype N]

open Classical in
-- The probability that the process moves from the network `g` to `h`: the link `e` is drawn with
-- the probability `q e`, and its change is made with probability `1 - ε` if it is improving and
-- with probability `ε` if not.
noncomputable def transition (u : N → Finset (Link N) → ℝ) (q : Link N → ℝ) (ε : ℝ)
    (g h : Finset (Link N)) : ℝ :=
  ∑ e, q e * ((if IsImproving u g e then 1 - ε else ε) * (if h = change g e then 1 else 0) +
    (if IsImproving u g e then ε else 1 - ε) * (if h = g then 1 else 0))

-- The numbers `μ` are probabilities with the sum `1` that the transition probabilities `P`
-- preserve.
def IsStationary {S : Type*} [Fintype S] (P : S → S → ℝ) (μ : S → ℝ) : Prop :=
  (∀ g, 0 ≤ μ g) ∧ ∑ g, μ g = 1 ∧ ∀ h, ∑ g, μ g * P g h = μ h

-- A tree with the root `r`: each network `g ≠ r` has one change, to `t g`, and these changes lead
-- from each network to `r`.
def IsChangeTree (r : Finset (Link N)) (t : Finset (Link N) → Finset (Link N)) : Prop :=
  IsInTree r t ∧ ∀ g ≠ r, ∃ e, t g = change g e

open Classical in
-- The number of the networks `g ≠ r` whose change to `t g` in a tree with the root `r` is not
-- improving.
noncomputable def resistance (u : N → Finset (Link N) → ℝ) (r : Finset (Link N))
    (t : Finset (Link N) → Finset (Link N)) : ℕ :=
  #((univ.erase r).filter fun g => ¬ Step u g (t g))

/-! ### Trees with the least resistance in a finite chain -/

section Chain

variable {S : Type*} [Fintype S] [DecidableEq S] {a : S → S → ℝ} {step : S → S → Prop}

-- A tree with the root `r` whose edges have positive weights `a`.
private def IsValid (a : S → S → ℝ) (r : S) (t : S → S) : Prop :=
  IsInTree r t ∧ ∀ i ≠ r, 0 < a i (t i)

open Classical in
private noncomputable def res (step : S → S → Prop) (r : S) (t : S → S) : ℕ :=
  #((univ.erase r).filter fun i => ¬ step i (t i))

private def IsLeast (a : S → S → ℝ) (step : S → S → Prop) (r : S) (t : S → S) : Prop :=
  IsValid a r t ∧ ∀ r' t', IsValid a r' t' → res step r t ≤ res step r' t'

omit [Fintype S] in
-- In a tree `t` with the root `r` add the edge from `r` to `y`, and let `x ≠ r` lie on the path
-- from `y` to `r`. Without the edge from `x` this is a tree with the root `x`.
private theorem isInTree_move {r x y : S} {t : S → S} (ht : IsInTree r t) (hx : x ≠ r) {m : ℕ}
    (hm : t^[m] y = x) : IsInTree x (Function.update (Function.update t r y) x x) := by
  set T := Function.update (Function.update t r y) x x with hT
  have hTx : T x = x := Function.update_self ..
  have hTr : T r = y := by rw [hT, Function.update_of_ne hx.symm, Function.update_self]
  have hTi {i : S} (h1 : i ≠ x) (h2 : i ≠ r) : T i = t i := by
    rw [hT, Function.update_of_ne h1, Function.update_of_ne h2]
  have h1 (m : ℕ) : ∀ j, t^[m] j = x → ∃ k, T^[k] j = x := by
    induction m with
    | zero => exact fun j hj => ⟨0, hj⟩
    | succ m ih =>
      intro j hj
      by_cases hjx : j = x
      · exact ⟨0, hjx⟩
      by_cases hjr : j = r
      · rw [hjr, Function.iterate_fixed ht.1] at hj
        exact absurd hj.symm hx
      · rw [Function.iterate_succ_apply] at hj
        obtain ⟨k, hk⟩ := ih _ hj
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hTi hjx hjr, hk]⟩
  have h2 : ∃ k, T^[k] r = x := by
    obtain ⟨k, hk⟩ := h1 m y hm
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hTr, hk]⟩
  have h3 (n : ℕ) : ∀ i, t^[n] i = r → ∃ k, T^[k] i = x := by
    induction n with
    | zero => exact fun i hi => (show i = r from hi) ▸ h2
    | succ n ih =>
      intro i hi
      by_cases hix : i = x
      · exact ⟨0, hix⟩
      by_cases hir : i = r
      · exact hir ▸ h2
      · rw [Function.iterate_succ_apply] at hi
        obtain ⟨k, hk⟩ := ih _ hi
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hTi hix hir, hk]⟩
  exact ⟨hTx, fun i => (ht.2 i).elim fun n hn => h3 n i hn⟩

-- If `t` has the least resistance and a step leads from its root `r` to `y`, then each `x ≠ r` on
-- the path from `y` to `r` has a step as its edge and is the root of a tree with the least
-- resistance.
private theorem IsLeast.move (hstep : ∀ i j, step i j → 0 < a i j) {r x y : S} {t : S → S}
    (ht : IsLeast a step r t) (hry : step r y) (hx : x ≠ r) {m : ℕ} (hm : t^[m] y = x) :
    step x (t x) ∧ ∃ t', IsLeast a step x t' := by
  classical
  set T := Function.update (Function.update t r y) x x with hT
  have hTr : T r = y := by rw [hT, Function.update_of_ne hx.symm, Function.update_self]
  have hTi {i : S} (h1 : i ≠ x) (h2 : i ≠ r) : T i = t i := by
    rw [hT, Function.update_of_ne h1, Function.update_of_ne h2]
  have hvalid : IsValid a x T := by
    refine ⟨isInTree_move ht.1.1 hx hm, fun i hi => ?_⟩
    by_cases hir : i = r
    · rw [hir, hTr]
      exact hstep _ _ hry
    · rw [hTi hi hir]
      exact ht.1.2 i hir
  have hres : res step x T = #(((univ.erase r).filter fun i => ¬ step i (t i)).erase x) := by
    unfold res
    congr 1
    ext i
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    by_cases hir : i = r
    · subst hir
      simp [hTr, hry]
    by_cases hix : i = x
    · simp [hix]
    · simp [hir, hix, hTi hix hir]
  have hle := ht.2 x T hvalid
  rw [hres] at hle
  have hxF : x ∉ (univ.erase r).filter fun i => ¬ step i (t i) := fun h => by
    have := card_erase_lt_of_mem h
    unfold res at hle
    exact absurd hle (by convert this.not_ge)
  refine ⟨?_, T, hvalid, fun r' t' h' => ?_⟩
  · by_contra h
    exact hxF (mem_filter.2 ⟨mem_erase.2 ⟨hx, mem_univ x⟩, h⟩)
  · rw [hres, erase_eq_of_notMem hxF]
    exact ht.2 r' t' h'

-- If the root `r` of a tree with the least resistance leads to `h` by steps, then `h` leads back to
-- `r`.
private theorem IsLeast.path_back (hstep : ∀ i j, step i j → 0 < a i j)
    (hirr : ∀ i, ¬ step i i) {r h : S} {t : S → S} (ht : IsLeast a step r t)
    (hrh : ReflTransGen step r h) : ReflTransGen step h r := by
  have hone {r y : S} {t : S → S} (ht : IsLeast a step r t) (hry : step r y) :
      ReflTransGen step y r := by
    have h1 (n : ℕ) : ∀ j, (∃ m, t^[m] y = j) → t^[n] j = r → ReflTransGen step j r := by
      induction n with
      | zero => exact fun j _ hj => hj ▸ .refl
      | succ n ih =>
        rintro j ⟨m, hm⟩ hj
        by_cases hjr : j = r
        · exact hjr ▸ .refl
        · refine .head (ht.move hstep hry hjr hm).1 (ih _ ⟨m + 1, ?_⟩ hj)
          rw [Function.iterate_succ_apply', hm]
    exact (ht.1.1.2 y).elim fun n hn => h1 n y ⟨0, rfl⟩ hn
  suffices h : ReflTransGen step h r ∧ ∃ t', IsLeast a step h t' from h.1
  induction hrh with
  | refl => exact ⟨.refl, t, ht⟩
  | @tail b c _ hbc ih =>
    obtain ⟨h1, t', ht'⟩ := ih
    have hcb : c ≠ b := by
      rintro rfl
      exact hirr _ hbc
    exact ⟨(hone ht' hbc).trans h1, (ht'.move hstep hbc hcb (m := 0) rfl).2⟩

omit [Fintype S] [DecidableEq S] in
private theorem ne_of_isInTree {r i : S} {t : S → S} (ht : IsInTree r t) (hi : i ≠ r) :
    t i ≠ i := fun h => by
  obtain ⟨k, hk⟩ := ht.2 i
  rw [Function.iterate_fixed h] at hk
  exact hi hk

variable {Q : ℝ → Matrix S S ℝ}

open Classical in
-- The number of the steps among the edges of a tree.
private noncomputable def steps (step : S → S → Prop) (r : S) (t : S → S) : ℕ :=
  #((univ.erase r).filter fun i => step i (t i))

open Classical in
-- The sum over the trees with the root `r` of the products of the weights `a` of their edges, times
-- `1 - ε` for each step and `ε` for each of the other edges beyond the first `M`.
private noncomputable def scaled (a : S → S → ℝ) (step : S → S → Prop) (M : ℕ) (ε : ℝ) (r : S) :
    ℝ :=
  ∑ t ∈ univ.filter (IsInTree r), (∏ i ∈ univ.erase r, a i (t i)) *
    ((1 - ε) ^ steps step r t * ε ^ (res step r t - M))

private theorem treeWeight_eq (ha : ∀ i j, 0 ≤ a i j) {ε : ℝ}
    (hQ : ∀ i j, i ≠ j → Q ε i j = a i j * open Classical in if step i j then 1 - ε else ε) {M : ℕ}
    (hM : ∀ r t, IsValid a r t → M ≤ res step r t) (r : S) :
    treeWeight (Q ε) r = ε ^ M * scaled a step M ε r := by
  classical
  rw [treeWeight, scaled, mul_sum]
  refine sum_congr (by congr) fun t ht => ?_
  have ht' : IsInTree r t := by simpa using ht
  have h1 : ∏ i ∈ univ.erase r, Q ε i (t i) = (∏ i ∈ univ.erase r, a i (t i)) *
      ((1 - ε) ^ steps step r t * ε ^ res step r t) := by
    rw [prod_congr rfl fun i hi => hQ i (t i) (ne_of_isInTree ht' (ne_of_mem_erase hi)).symm,
      prod_mul_distrib, prod_ite, prod_const, prod_const]
    congr
  rw [h1]
  by_cases h2 : ∏ i ∈ univ.erase r, a i (t i) = 0
  · rw [h2, zero_mul, zero_mul, mul_zero]
  · have h3 : IsValid a r t := ⟨ht', fun i hi => (ha i _).lt_of_ne'
      (prod_ne_zero_iff.1 h2 i (mem_erase.2 ⟨hi, mem_univ i⟩))⟩
    rw [← Nat.sub_add_cancel (hM r t h3), pow_add, Nat.add_sub_cancel]
    ring

-- Let the rates be `a i j (1 - ε)` for steps and `a i j ε` for the other pairs `i ≠ j`. Then the
-- stationary distribution is unique and converges as `ε` tends to `0`, and its limit is positive
-- exactly at the roots of the trees with the least resistance.
private theorem exists_limit [Nonempty S] (ha : ∀ i j, 0 ≤ a i j)
    (hQ : ∀ ε, ∀ i j, i ≠ j → Q ε i j = a i j * open Classical in if step i j then 1 - ε else ε)
    (hrow : ∀ ε i, ∑ j, Q ε i j = 0)
    (hconn : ∀ i j, ReflTransGen (fun x y => x ≠ y ∧ 0 < a x y) i j) :
    ∃ μ : ℝ → S → ℝ, (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ν : S → ℝ,
        ((∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1 ∧ ν ᵥ* Q ε = 0) ↔ ν = μ ε) ∧
      ∃ μ₀ : S → ℝ, (∀ i, Tendsto (fun ε => μ ε i) (𝓝[>] 0) (𝓝 (μ₀ i))) ∧
        (∀ i, 0 ≤ μ₀ i) ∧ ∑ i, μ₀ i = 1 ∧ ∀ i, 0 < μ₀ i ↔ ∃ t, IsLeast a step i t := by
  classical
  have hfac {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (i j : S) :
      0 < if step i j then 1 - ε else ε := by
    split_ifs
    · exact sub_pos.2 hε.2
    · exact hε.1
  have hrate {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : ProbabilityTheory.IsRateMatrix (Q ε) :=
    ⟨fun i j hij => by
      rw [hQ ε i j hij]
      exact mul_nonneg (ha i j) (by convert (hfac hε i j).le), hrow ε⟩
  have hirr {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : IsIrreducible (Q ε) := fun i j =>
    ReflTransGen.mono (r := fun x y => x ≠ y ∧ 0 < a x y) (fun x y hxy => ⟨hxy.1, by
      rw [hQ ε x y hxy.1]
      exact mul_pos hxy.2 (by convert hfac hε x y)⟩) i j (hconn i j)
  have hw {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (i : S) : 0 < treeWeight (Q ε) i :=
    treeWeight_pos (hrate hε) (hirr hε) i
  -- Trees with positive weights exist, and some of them have the least resistance.
  have hvalid : ∃ p : S × (S → S), IsValid a p.1 p.2 := by
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨r⟩ := ‹Nonempty S›
    have h1 := (hw hhalf r).ne'
    rw [treeWeight] at h1
    obtain ⟨t, ht, ht0⟩ := exists_ne_zero_of_sum_ne_zero h1
    have ht' : IsInTree r t := by simpa using ht
    refine ⟨(r, t), ht', fun i hi => (ha i _).lt_of_ne' fun h0 => ?_⟩
    refine prod_ne_zero_iff.1 ht0 i (mem_erase.2 ⟨hi, mem_univ i⟩) ?_
    rw [hQ _ i _ (ne_of_isInTree ht' hi).symm, h0, zero_mul]
  obtain ⟨p, hp⟩ := hvalid
  obtain ⟨⟨r₀, t₀⟩, hrt, hmin⟩ := exists_min_image
    (univ.filter fun p : S × (S → S) => IsValid a p.1 p.2) (fun p => res step p.1 p.2)
    ⟨p, by simpa using hp⟩
  have h₀ : IsValid a r₀ t₀ := by simpa using hrt
  have hM (r : S) (t : S → S) (h : IsValid a r t) : res step r₀ t₀ ≤ res step r t :=
    hmin (r, t) (by simpa using h)
  let M := res step r₀ t₀
  let v := scaled a step M
  have hwv (ε : ℝ) (i : S) : treeWeight (Q ε) i = ε ^ M * v ε i := treeWeight_eq ha (hQ ε) hM i
  have hvcont (i : S) : Continuous fun ε => v ε i := by
    simp only [v, scaled]
    fun_prop
  have hprod (i : S) (t : S → S) : 0 ≤ ∏ j ∈ univ.erase i, a j (t j) :=
    prod_nonneg fun j _ => ha j _
  have hv0 (i : S) : 0 ≤ v 0 i := sum_nonneg fun t _ => mul_nonneg (hprod i t) (by positivity)
  have hv0pos (i : S) : 0 < v 0 i ↔ ∃ t, IsLeast a step i t := by
    constructor
    · intro h
      obtain ⟨t, ht, ht0⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
      have ht' : IsInTree i t := by simpa using ht
      have h1 := left_ne_zero_of_mul ht0
      have h2 := right_ne_zero_of_mul (right_ne_zero_of_mul ht0)
      have h3 : IsValid a i t := ⟨ht', fun j hj => (ha j _).lt_of_ne'
        (prod_ne_zero_iff.1 h1 j (mem_erase.2 ⟨hj, mem_univ j⟩))⟩
      have h4 : res step i t - M = 0 := by
        by_contra h5
        exact h2 (zero_pow h5)
      exact ⟨t, h3, fun r' t' h' => (Nat.sub_eq_zero_iff_le.1 h4).trans (hM r' t' h')⟩
    · rintro ⟨t, ht, hle⟩
      refine sum_pos' (fun t _ => mul_nonneg (hprod i t) (by positivity))
        ⟨t, by simpa using ht.1, ?_⟩
      have h4 : res step i t - M = 0 := Nat.sub_eq_zero_iff_le.2 (hle r₀ t₀ h₀)
      rw [h4, pow_zero, sub_zero, one_pow, mul_one, mul_one]
      exact prod_pos fun j hj => ht.2 j (ne_of_mem_erase hj)
  have hsum0 : 0 < ∑ i, v 0 i :=
    sum_pos' (fun i _ => hv0 i) ⟨r₀, mem_univ r₀, (hv0pos r₀).2 ⟨t₀, h₀, hM⟩⟩
  refine ⟨fun ε i => v ε i / ∑ j, v ε j, fun ε hε ν => ?_, fun i => v 0 i / ∑ j, v 0 j,
    fun i => ?_, fun i => div_nonneg (hv0 i) hsum0.le, ?_, fun i => ?_⟩
  · have hεM : 0 < ε ^ M := pow_pos hε.1 M
    have hvpos (i : S) : 0 < v ε i := by
      have h1 := hw hε i
      rw [hwv] at h1
      exact pos_of_mul_pos_right h1 hεM.le
    have hspos : 0 < ∑ j, v ε j := sum_pos (fun j _ => hvpos j) univ_nonempty
    have hwfun : treeWeight (Q ε) = ε ^ M • v ε := funext fun i => hwv ε i
    constructor
    · rintro ⟨-, h1, h2⟩
      obtain ⟨b, rfl⟩ := eq_smul_treeWeight_of_vecMul_eq_zero (hrate hε) (hirr hε) h2
      simp only [Pi.smul_apply, smul_eq_mul, hwv, ← mul_assoc, ← mul_sum] at h1
      funext i
      rw [Pi.smul_apply, smul_eq_mul, hwv, ← mul_assoc, eq_div_iff hspos.ne', mul_right_comm, h1,
        one_mul]
    · rintro rfl
      refine ⟨fun i => (div_pos (hvpos i) hspos).le, ?_, ?_⟩
      · rw [← sum_div]
        exact div_self hspos.ne'
      · have h1 : (fun i => v ε i / ∑ j, v ε j) =
            ((ε ^ M)⁻¹ * (∑ j, v ε j)⁻¹) • treeWeight (Q ε) := by
          funext i
          rw [Pi.smul_apply, smul_eq_mul, hwv]
          field_simp
        change (fun i => v ε i / ∑ j, v ε j) ᵥ* Q ε = 0
        rw [h1, Matrix.smul_vecMul, treeWeight_vecMul_eq_zero (hrow ε), smul_zero]
  · have h1 : ContinuousAt (fun ε => v ε i / ∑ j, v ε j) 0 :=
      (hvcont i).continuousAt.div (continuous_finsetSum _ fun j _ => hvcont j).continuousAt
        hsum0.ne'
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  · rw [← sum_div]
    exact div_self hsum0.ne'
  · rw [← hv0pos i]
    exact ⟨fun h => pos_of_mul_pos_left h (inv_nonneg.2 hsum0.le), fun h => div_pos h hsum0⟩

end Chain

/-! ### Changes of networks -/

variable {u : N → Finset (Link N) → ℝ} {g h : Finset (Link N)}

omit [Fintype N] in
private theorem change_injective (g : Finset (Link N)) : Function.Injective (change g) :=
  fun _ _ h => singleton_injective (symmDiff_right_injective g h)

omit [Fintype N] in
private theorem change_ne (g : Finset (Link N)) (e : Link N) : change g e ≠ g := fun h =>
  singleton_ne_empty e (symmDiff_eq_left.1 h)

omit [Fintype N] in
private theorem step_change_iff {e : Link N} : Step u g (change g e) ↔ IsImproving u g e :=
  ⟨fun ⟨_, h1, h2⟩ => change_injective g h1 ▸ h2, fun h => ⟨e, rfl, h⟩⟩

omit [Fintype N] in
private theorem not_step_self (g : Finset (Link N)) : ¬ Step u g g := fun ⟨e, h, _⟩ =>
  change_ne g e h.symm

omit [Fintype N] in
-- A network is pairwise stable exactly if no change is improving.
private theorem isPairwiseStable_iff : IsPairwiseStable u g ↔ ∀ e, ¬ IsImproving u g e := by
  constructor
  · rintro ⟨h1, h2⟩ e ⟨⟨i, hi, hlt⟩, h3⟩
    by_cases he : e ∈ g
    · exact (h1 e he i hi).not_gt hlt
    · obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.1 hi
      exact (h2 e he i j hj hlt).not_ge (h3 he j (hj ▸ Sym2.mem_mk_right i j))
  · refine fun h =>
      ⟨fun e he i hi => not_lt.1 fun hlt => h e ⟨⟨i, hi, hlt⟩, fun h1 => absurd he h1⟩,
      fun e he i j hij hlt => not_le.1 fun hle => h e ⟨⟨i, hij ▸ Sym2.mem_mk_left i j, hlt⟩, ?_⟩⟩
    intro _ k hk
    rw [hij, Sym2.mem_iff] at hk
    rcases hk with rfl | rfl
    · exact hlt.le
    · exact hle

omit [Fintype N] in
-- If improving changes lead back to `g` from all networks to which they lead from `g`, then `g` is
-- pairwise stable or lies in a closed cycle.
private theorem stable_or_cycle [Finite N]
    (hg : ∀ h, ReflTransGen (Step u) g h → ReflTransGen (Step u) h g) :
    IsPairwiseStable u g ∨ ∃ C, IsClosedCycle u C ∧ g ∈ C := by
  classical
  have := Fintype.ofFinite N
  by_cases h1 : ∃ e, IsImproving u g e
  · obtain ⟨e, he⟩ := h1
    right
    let C : Finset (Finset (Link N)) := univ.filter (ReflTransGen (Step u) g)
    have hC {h : Finset (Link N)} : h ∈ C ↔ ReflTransGen (Step u) g h := by simp [C]
    refine ⟨C, ⟨?_, fun x hx y hy => (hg x (hC.1 hx)).trans (hC.1 hy),
      fun x hx y hxy => hC.2 ((hC.1 hx).trans hxy)⟩, hC.2 .refl⟩
    exact Nat.succ_le_iff.2 (one_lt_card.2 ⟨g, hC.2 .refl, change g e,
      hC.2 (.single (step_change_iff.2 he)), (change_ne g e).symm⟩)
  · push Not at h1
    exact Or.inl (isPairwiseStable_iff.2 h1)

omit [Fintype N] in
-- Improving changes lead from each network to one from which they always lead back.
private theorem exists_recurrent [Finite N] (g : Finset (Link N)) : ∃ h, ReflTransGen (Step u) g h ∧
    ∀ k, ReflTransGen (Step u) h k → ReflTransGen (Step u) k h := by
  classical
  have := Fintype.ofFinite N
  let R : Finset (Link N) → Finset (Finset (Link N)) := fun h =>
    univ.filter (ReflTransGen (Step u) h)
  have hR {h k : Finset (Link N)} : k ∈ R h ↔ ReflTransGen (Step u) h k := by simp [R]
  obtain ⟨h, hh, hmin⟩ := exists_min_image (R g) (fun h => #(R h)) ⟨g, hR.2 .refl⟩
  refine ⟨h, hR.1 hh, fun k hk => ?_⟩
  have h1 : R k ⊆ R h := fun x hx => hR.2 (hk.trans (hR.1 hx))
  have h2 := eq_of_subset_of_card_le h1 (hmin k (hR.2 ((hR.1 hh).trans hk)))
  exact hR.1 (h2 ▸ hR.2 .refl)

/-- **Improving paths and stochastic stability of networks.** Let $N$ be a finite set. A network is
a set of links, that is, of pairs of different members of $N$, and $u_i(g)$ is the payoff of $i$ in
the network $g$. The deletion of a link $ij$ of $g$ is improving if $i$ or $j$ strictly gains, and
the addition of a link $ij$ is improving if neither of them loses and one of them strictly gains. An
improving path is a finite sequence of improving changes of one link. A network $g$ is pairwise
stable if neither $i$ nor $j$ gains by the deletion of a link $ij$ of $g$, and if, for each link
$ij$ that is not in $g$, $j$ loses by its addition whenever $i$ strictly gains. A closed cycle is a
set of at least two networks such that an improving path leads from each of them to each other one
and no improving path leaves the set.

1. From each network an improving path leads to a pairwise stable network or to a network of a
   closed cycle.
2. Consider the process that in each period draws a link with positive probabilities $q$ and changes
   it if this is improving, except that with probability $\varepsilon \in (0, 1)$ it decides the
   other way round. It has exactly one stationary distribution $\mu_\varepsilon$, and
   $\mu_\varepsilon$ converges to a probability distribution $\mu^*$ as $\varepsilon \to 0$.
3. In a tree with the root $r$ each network $g \ne r$ has one change of a link, and these changes
   lead from each network to $r$. The resistance of the tree is the number of its changes that are
   not improving. Then $\mu^*(g) > 0$ if and only if $g$ is the root of a tree whose resistance is
   the least among the trees with all roots, and each such $g$ is pairwise stable or lies in a
   closed cycle.

Source: M. O. Jackson and A. Watts, "The evolution of social and economic networks", Journal of
Economic Theory 106(2) (2002), 265–295 (not read; unverified). -/
theorem exists_path_and_stochasticStability (u : N → Finset (Link N) → ℝ) :
    (∀ g, ∃ h, ReflTransGen (Step u) g h ∧
      (IsPairwiseStable u h ∨ ∃ C, IsClosedCycle u C ∧ h ∈ C)) ∧
    ∀ q : Link N → ℝ, (∀ e, 0 < q e) → ∑ e, q e = 1 →
      ∃ μ : ℝ → Finset (Link N) → ℝ,
        (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ν, IsStationary (transition u q ε) ν ↔ ν = μ ε) ∧
        ∃ μ₀ : Finset (Link N) → ℝ, (∀ g, Tendsto (fun ε => μ ε g) (𝓝[>] 0) (𝓝 (μ₀ g))) ∧
          (∀ g, 0 ≤ μ₀ g) ∧ ∑ g, μ₀ g = 1 ∧
          (∀ g, 0 < μ₀ g ↔ ∃ t, IsChangeTree g t ∧
            ∀ r s, IsChangeTree r s → resistance u g t ≤ resistance u r s) ∧
          ∀ g, 0 < μ₀ g → IsPairwiseStable u g ∨ ∃ C, IsClosedCycle u C ∧ g ∈ C := by
  classical
  refine ⟨fun g => ?_, fun q hq hq1 => ?_⟩
  · obtain ⟨h, h1, h2⟩ := exists_recurrent (u := u) g
    exact ⟨h, h1, stable_or_cycle h2⟩
  let a : Finset (Link N) → Finset (Link N) → ℝ := fun g h =>
    ∑ e, q e * if h = change g e then 1 else 0
  have ha (g h : Finset (Link N)) : 0 ≤ a g h :=
    sum_nonneg fun e _ => mul_nonneg (hq e).le (by split_ifs <;> simp)
  have hapos {g h : Finset (Link N)} : 0 < a g h ↔ ∃ e, h = change g e := by
    constructor
    · intro h1
      obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero h1.ne'
      by_contra h2
      push Not at h2
      exact he (by rw [ite_eq_right (h2 e), mul_zero])
    · rintro ⟨e, he⟩
      refine sum_pos' (fun e _ => mul_nonneg (hq e).le (by split_ifs <;> simp)) ⟨e, mem_univ e, ?_⟩
      rw [ite_eq_left he, mul_one]
      exact hq e
  let Q : ℝ → Matrix (Finset (Link N)) (Finset (Link N)) ℝ := fun ε g h =>
    transition u q ε g h - if h = g then 1 else 0
  have hQ (ε : ℝ) (g h : Finset (Link N)) (hgh : g ≠ h) :
      Q ε g h = a g h * if Step u g h then 1 - ε else ε := by
    simp only [Q, transition, a, ite_eq_right hgh.symm, sub_zero, mul_zero, add_zero, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : h = change g e
    · subst he
      simp only [step_change_iff, ite_true]
      ring
    · simp [he]
  have hrow (ε : ℝ) (g : Finset (Link N)) : ∑ h, Q ε g h = 0 := by
    simp only [Q, transition, sum_sub_distrib]
    rw [sum_comm, sum_ite_eq' univ g, ite_eq_left (mem_univ g), sub_eq_zero]
    refine (sum_congr rfl fun e _ => ?_).trans hq1
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq' univ, sum_ite_eq' univ,
      ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
    split_ifs <;> ring
  have hconn (g h : Finset (Link N)) : ReflTransGen (fun x y => x ≠ y ∧ 0 < a x y) g h := by
    have h1 (d : Finset (Link N)) :
        ReflTransGen (fun x y => x ≠ y ∧ 0 < a x y) g (symmDiff g d) := by
      induction d using Finset.induction_on with
      | empty => rw [← bot_eq_empty, symmDiff_bot]
      | insert e d he ih =>
        have h2 : symmDiff g (insert e d) = change (symmDiff g d) e := by
          rw [change, symmDiff_assoc]
          congr 1
          ext x
          simp only [mem_insert, mem_symmDiff, mem_singleton]
          by_cases hx : x = e
          · simp [hx, he]
          · simp [hx]
        rw [h2]
        exact ih.tail ⟨(change_ne _ e).symm, hapos.2 ⟨e, rfl⟩⟩
    have h2 := h1 (symmDiff g h)
    rwa [symmDiff_symmDiff_cancel_left] at h2
  obtain ⟨μ, hμ, μ₀, hlim, h0, h1, hpos⟩ := exists_limit (step := Step u) ha
    (fun ε i j hij => by convert hQ ε i j hij) hrow hconn
  have hvalid {r : Finset (Link N)} {t : Finset (Link N) → Finset (Link N)} :
      IsValid a r t ↔ IsChangeTree r t :=
    and_congr_right fun _ => forall₂_congr fun _ _ => hapos
  have hres (r : Finset (Link N)) (t : Finset (Link N) → Finset (Link N)) :
      res (Step u) r t = resistance u r t := by
    unfold res resistance
    congr
  have hleast {g : Finset (Link N)} {t : Finset (Link N) → Finset (Link N)} :
      IsLeast a (Step u) g t ↔ IsChangeTree g t ∧
        ∀ r s, IsChangeTree r s → resistance u g t ≤ resistance u r s := by
    simp only [IsLeast, hvalid, hres]
  refine ⟨μ, fun ε hε ν => ?_, μ₀, hlim, h0, h1, fun g => ?_, fun g hg => ?_⟩
  · rw [← hμ ε hε ν, IsStationary]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [funext_iff]
    refine forall_congr' fun h => ?_
    simp only [Matrix.vecMul, dotProduct, Q, mul_sub, sum_sub_distrib, Pi.zero_apply, mul_ite,
      mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, sub_eq_zero]
  · rw [hpos]
    exact exists_congr fun t => hleast
  · obtain ⟨t, ht⟩ := (hpos g).1 hg
    exact stable_or_cycle fun h hh => ht.path_back
      (fun i j ⟨e, he, _⟩ => hapos.2 ⟨e, he⟩) not_step_self hh

end Domains.Economics.NetworkEvolution
