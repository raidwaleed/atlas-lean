/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Entringer–Jackson–Snyder extremal Wiener index theorem for trees

Proves `wienerIndex_starGraph`, `wienerIndex_pathGraph`, and `extremal_wienerIndex_of_isTree`:
among trees with $n$ vertices the Wiener index lies between $(n - 1)^2$ and $\binom{n + 1}{3}$;
for $n \ge 4$ the star is the only minimizer and the path the only maximizer, up to isomorphism,
while for $n \le 3$ every tree is isomorphic to both and attains both bounds.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

section TwiceWiener

private lemma dist_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (u v : V) : G.dist u v = H.dist (φ u) (φ v) := by
  apply le_antisymm
  · by_cases h : H.Reachable (φ u) (φ v)
    · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
      have hlen : (p.map φ.symm.toHom).length = H.dist (φ u) (φ v) := by
        simp [hp]
      have hle := G.dist_le (p.map φ.symm.toHom)
      rw [hlen] at hle
      change G.dist (φ.symm (φ u)) (φ.symm (φ v)) ≤ H.dist (φ u) (φ v) at hle
      simpa only [RelIso.symm_apply_apply] using hle
    · rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr h)]
      have hnot : ¬G.Reachable u v := fun hr ↦ h (hr.map φ.toHom)
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hnot)]
  · by_cases h : G.Reachable u v
    · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
      have hlen : (p.map φ.toHom).length = G.dist u v := by
        simpa [SimpleGraph.Walk.length_map] using hp
      have hle := H.dist_le (p.map φ.toHom)
      rw [hlen] at hle
      exact hle
    · rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr h)]
      have hnot : ¬H.Reachable (φ u) (φ v) := fun hr ↦ by
        have := hr.map φ.symm.toHom
        change G.Reachable (φ.symm (φ u)) (φ.symm (φ v)) at this
        exact h (by simpa using this)
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hnot)]

private lemma dist_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hvw.exists_walk_length_eq_dist
  have hle := G.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at hle
  exact hle

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Twice the Wiener index: the sum of graph distances over all ordered pairs of vertices. -/
private noncomputable def twiceWiener (G : SimpleGraph V) : ℕ :=
  ∑ u : V, ∑ v : V, G.dist u v

private lemma twiceWiener_congr {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    twiceWiener G = twiceWiener H := by
  unfold twiceWiener
  refine Fintype.sum_equiv φ.toEquiv _ _ fun u ↦ ?_
  refine Fintype.sum_equiv φ.toEquiv _ _ fun v ↦ ?_
  exact dist_congr φ u v

private lemma two_mul_wienerIndex_univ {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * wienerIndex G Finset.univ = twiceWiener G := by
  let φ : G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, Finset.mem_coe.2 (Finset.mem_univ x)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro _ _; rfl }
  have hW : wienerIndex G Finset.univ =
      ∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0 := by
    unfold wienerIndex
    rw [Finset.sum_attach (s := Finset.univ)
      (f := fun u ↦ ∑ v ∈ Finset.univ.attach,
        if u < v.1 then (G.induce _).dist ⟨u, by simp⟩ ⟨v.1, by simp⟩ else 0)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_attach (s := Finset.univ)
      (f := fun v ↦ if u < v then (G.induce _).dist ⟨u, by simp⟩ ⟨v, by simp⟩ else 0)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · exact dist_congr φ ⟨u, by simp⟩ ⟨v, by simp⟩
    · rfl
  rw [hW, two_mul]
  have hswap : (∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if v < u then G.dist u v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · exact SimpleGraph.dist_comm
    · rfl
  nth_rw 2 [hswap]
  unfold twiceWiener
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp [hlt, not_lt.mpr hlt.le]
  · simp
  · simp [hgt, not_lt.mpr hgt.le]

end TwiceWiener

section StarAndPath

private lemma dist_starGraph {n : ℕ} (r u v : Fin n) :
    (SimpleGraph.starGraph r).dist u v =
      if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
  split_ifs with huv hr
  · subst huv; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.starGraph_adj.mpr ⟨huv, hr⟩)
  · push Not at hr
    have hnot_adj : ¬(SimpleGraph.starGraph r).Adj u v := by
      rw [SimpleGraph.starGraph_adj]; tauto
    have hne0 : (SimpleGraph.starGraph r).dist u v ≠ 0 := by
      intro h0
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
      · exact huv rfl
      · exact hnr ((SimpleGraph.isTree_starGraph r).connected u v)
    have hne1 : (SimpleGraph.starGraph r).dist u v ≠ 1 := by
      intro h1
      exact hnot_adj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    have hle2 : (SimpleGraph.starGraph r).dist u v ≤ 2 := by
      have hadj1 : (SimpleGraph.starGraph r).Adj u r :=
        SimpleGraph.starGraph_adj.mpr ⟨hr.1, Or.inr rfl⟩
      have hadj2 : (SimpleGraph.starGraph r).Adj r v :=
        SimpleGraph.starGraph_adj.mpr ⟨hr.2.symm, Or.inl rfl⟩
      let hw : (SimpleGraph.starGraph r).Walk u v :=
        SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil)
      simpa [hw] using (SimpleGraph.starGraph r).dist_le hw
    omega

/-- **Wiener index of the star.** For every vertex $r$ of the vertex set $\{0, \dots, n - 1\}$,
so that $n \ge 1$, the star $K_{1,n-1}$ with centre $r$, in which $r$ is adjacent to every other
vertex and there are no other edges, has Wiener index
$W(K_{1,n-1}) = \sum_{\{u, v\}} d(u, v) = (n - 1)^2$, the sum running over unordered pairs of
distinct vertices.

Source: R. C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401 (p. 285,
the value $mn + m(m - 1) + n(n - 1)$ for $K_{m,n}$, here with $m = 1$). -/
public theorem wienerIndex_starGraph (n : ℕ) (r : Fin n) :
    wienerIndex (SimpleGraph.starGraph r) Finset.univ = (n - 1) ^ 2 := by
  have h2 := two_mul_wienerIndex_univ (SimpleGraph.starGraph r)
  have htw : twiceWiener (SimpleGraph.starGraph r) = 2 * (n - 1) ^ 2 := by
    unfold twiceWiener
    have hrow : ∀ u : Fin n,
        (∑ v : Fin n, (SimpleGraph.starGraph r).dist u v) =
          if u = r then n - 1 else 2 * n - 3 := by
      intro u
      by_cases hur : u = r
      · subst hur
        have hsum : (∑ v : Fin n, (SimpleGraph.starGraph u).dist u v) =
            ∑ v : Fin n, if v = u then 0 else 1 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [dist_starGraph]
          by_cases hvu : v = u
          · simp [hvu]
          · simp [hvu, Ne.symm hvu]
        simp only [↓reduceIte]
        rw [hsum, Finset.sum_ite, Finset.sum_const_zero, zero_add,
          Finset.sum_const, smul_eq_mul, mul_one]
        have hc : (Finset.univ.filter fun v : Fin n ↦ ¬v = u).card = n - 1 := by
          have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
            (p := fun v ↦ v = u)
          simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
            Finset.card_univ, Fintype.card_fin] at h
          omega
        exact hc
      · simp only [hur, ↓reduceIte]
        have hsum : (∑ v : Fin n, (SimpleGraph.starGraph r).dist u v) =
            ∑ v : Fin n, if v = u then 0 else if v = r then 1 else 2 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [dist_starGraph]
          by_cases hvu : v = u
          · subst hvu; simp
          · by_cases hvr : v = r
            · subst hvr; simp [hvu, hur]
            · simp [hvu, Ne.symm hvu, hvr, hur]
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [↓reduceIte, zero_add]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hur, Finset.mem_univ r⟩)]
        simp only [Ne.symm hur, ↓reduceIte]
        have hrest : (∑ v ∈ (Finset.univ.erase u).erase r,
            if v = u then 0 else if v = r then 1 else 2) =
            ∑ _v ∈ (Finset.univ.erase u).erase r, 2 := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
          have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          simp [hvu, hvr]
        rw [hrest, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hur, Finset.mem_univ r⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        have hn2 : 2 ≤ n := by
          have : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨u, r, hur⟩
          rw [Fintype.card_fin] at this
          omega
        omega
    simp_rw [hrow]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp only [↓reduceIte]
    have hrest : (∑ u ∈ Finset.univ.erase r, if u = r then n - 1 else 2 * n - 3) =
        ∑ _u ∈ Finset.univ.erase r, (2 * n - 3) := by
      refine Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
    rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
    have hn1 : 1 ≤ n := by have := r.isLt; omega
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · simp
    · zify [hn1, show 3 ≤ 2 * n by omega]
      ring
  omega

private lemma six_mul_choose_three (n : ℕ) :
    6 * (n + 1).choose 3 = (n - 1) * n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hch_step : (n + 2).choose 3 = (n + 1).choose 2 + (n + 1).choose 3 :=
      Nat.choose_succ_succ (n + 1) 2
    have hch2 : 2 * (n + 1).choose 2 = n * (n + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
      have hmul : (n + 1) * n = 2 * k := by linarith
      omega
    have h6 : 6 * (n + 2).choose 3 = 3 * (n * (n + 1)) + 6 * (n + 1).choose 3 := by omega
    rw [h6, ih]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma dist_pathGraph {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).dist u v =
      if u.val ≤ v.val then v.val - u.val else u.val - v.val := by
  wlog hle : u.val ≤ v.val generalizing u v
  · have hge : v.val ≤ u.val := by omega
    rw [SimpleGraph.dist_comm, this v u hge]
    simp only [hge, hle, ↓reduceIte]
  simp only [hle, ↓reduceIte]
  apply le_antisymm
  · -- Construct a walk of length `v.val - u.val` by induction on `d = v.val - u.val`
    have hwalk : ∀ (d : ℕ) (a b : Fin n), a.val + d = b.val →
        (SimpleGraph.pathGraph n).dist a b ≤ d := by
      intro d
      induction d with
      | zero =>
        intro a b hab
        have : a = b := Fin.ext (by omega)
        subst this; simp
      | succ d ih =>
        intro a b hab
        let a' : Fin n := ⟨a.val + 1, by omega⟩
        have hadj : (SimpleGraph.pathGraph n).Adj a a' :=
          SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
        have hstep := dist_triangle (SimpleGraph.preconnected_pathGraph n a a')
          (SimpleGraph.preconnected_pathGraph n a' b)
        have hd1 : (SimpleGraph.pathGraph n).dist a a' = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have hih := ih a' b (by dsimp [a']; omega)
        omega
    exact hwalk (v.val - u.val) u v (by omega)
  · -- Lower bound: every walk changes `.val` by at most 1 per step
    have hwalk_lb : ∀ {a b : Fin n} (p : (SimpleGraph.pathGraph n).Walk a b),
        b.val ≤ a.val + p.length := by
      intro a b p
      induction p with
      | nil => omega
      | cons hadj _ ih =>
        have hstep := SimpleGraph.pathGraph_adj.mp hadj
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have hreach : (SimpleGraph.pathGraph n).Reachable u v :=
      SimpleGraph.preconnected_pathGraph n u v
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hlb := hwalk_lb p
    omega

/-- **Wiener index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has Wiener index $W(P_n) = \binom{n + 1}{3}$, and
$6 \binom{n + 1}{3} = (n - 1)\, n\, (n + 1)$, where $n - 1$ is truncated subtraction (both sides
are $0$ for $n = 0$).

Source: R. C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401 (p. 284,
the value $(n^3 - n)/6$). -/
public theorem wienerIndex_pathGraph (n : ℕ) :
    wienerIndex (SimpleGraph.pathGraph n) Finset.univ = (n + 1).choose 3 ∧
      6 * (n + 1).choose 3 = (n - 1) * n * (n + 1) := by
  refine ⟨?_, six_mul_choose_three n⟩
  have htw : twiceWiener (SimpleGraph.pathGraph n) = 2 * (n + 1).choose 3 := by
    induction n with
    | zero =>
      simp only [twiceWiener, Finset.univ_eq_empty, Finset.sum_empty]
      decide
    | succ n ih =>
      unfold twiceWiener at ih ⊢
      rw [Fin.sum_univ_castSucc]
      have hsplit : (∑ i : Fin n, ∑ j : Fin (n + 1), (SimpleGraph.pathGraph (n + 1)).dist
            i.castSucc j) =
          (∑ i : Fin n, ∑ j : Fin n, (SimpleGraph.pathGraph n).dist i j) +
          (∑ i : Fin n, (n - i.val)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dist_pathGraph, dist_pathGraph]
          rfl
        · rw [dist_pathGraph]
          simp [Nat.le_of_lt i.isLt]
      have hlast : (∑ j : Fin (n + 1), (SimpleGraph.pathGraph (n + 1)).dist (Fin.last n) j) =
          ∑ i : Fin n, (n - i.val) := by
        rw [Fin.sum_univ_castSucc, SimpleGraph.dist_self, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dist_pathGraph]
        have hlt : i.val < n := i.isLt
        simp [Fin.val_last, not_le.mpr hlt]
      have htri : 2 * ∑ i : Fin n, (n - i.val) = n * (n + 1) := by
        have hrev : (∑ i : Fin n, (n - i.val)) = ∑ i : Fin n, (i.val + 1) := by
          refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i ↦ ?_
          simp only [Fin.revPerm_apply, Fin.val_rev]
          omega
        rw [hrev]
        clear hrev hsplit hlast ih
        induction n with
        | zero => simp
        | succ k ihk =>
          rw [Fin.sum_univ_castSucc, Nat.mul_add]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ihk]
          ring
      have hch : 2 * (n + 1 + 1).choose 3 = 2 * (n + 1).choose 3 + n * (n + 1) := by
        have h6a := six_mul_choose_three (n + 1)
        have h6b := six_mul_choose_three n
        cases n with
        | zero => decide
        | succ k =>
          simp only [Nat.add_sub_cancel] at h6a h6b
          have h6 : 6 * (k + 1 + 1 + 1).choose 3 =
              6 * (k + 1 + 1).choose 3 + 3 * ((k + 1) * (k + 1 + 1)) := by
            rw [h6a, h6b]; ring
          omega
      rw [hsplit, hlast, ih]
      omega
  have h2 := two_mul_wienerIndex_univ (SimpleGraph.pathGraph n)
  omega

end StarAndPath

section TreeExtremality

private lemma isAcyclic_induce {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (S : Set V) :
    (G.induce S).IsAcyclic := by
  intro v c hc
  exact hG (c.map (SimpleGraph.Embedding.induce (G := G) S).toHom)
    (hc.map (SimpleGraph.Embedding.induce (G := G) S).injective)

/-- In a tree `T`, deleting a leaf `v` (with unique neighbor `u`) yields a tree `T - v` and
preserves all distances among vertices other than `v`. -/
private lemma isTree_induce_ne_leaf {V : Type*}
    {T : SimpleGraph V} {v u : V} [Fintype (T.neighborSet v)]
    (hT : T.IsTree) (hvu : T.neighborFinset v = {u}) :
    (T.induce {x : V | x ≠ v}).IsTree ∧
      (∀ a b : {x : V // x ≠ v}, (T.induce {x : V | x ≠ v}).dist a b = T.dist a.1 b.1) ∧
      (∀ w : {x : V // x ≠ v},
        T.dist v w.1 = 1 + (T.induce {x : V | x ≠ v}).dist ⟨u, by
          have hadj : T.Adj v u := (T.mem_neighborFinset v u).mp (by rw [hvu]; simp)
          exact hadj.ne.symm⟩ w) := by
  classical
  have hadj_vu : T.Adj v u := (T.mem_neighborFinset v u).mp (by rw [hvu]; simp)
  have huv : u ≠ v := hadj_vu.ne.symm
  have hnb_only : ∀ x : V, T.Adj v x → x = u := fun x hx ↦ by
    have : x ∈ T.neighborFinset v := (T.mem_neighborFinset v x).mpr hx
    rw [hvu, Finset.mem_singleton] at this
    exact this
  -- Any path in `T` between two vertices `≠ v` cannot pass through leaf `v`
  have hpath_avoids : ∀ {a b : V} (p : T.Walk a b), p.IsPath → a ≠ v → b ≠ v →
      ∀ x ∈ p.support, x ≠ v := by
    intro a b p hp ha hb
    induction p with
    | nil =>
      intro x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ ha
    | cons hadj q ih =>
      rename_i a₁ a₂ b₁
      have hq_path : q.IsPath := hp.of_cons
      have ha₂ : a₂ ≠ v := by
        intro h
        subst h
        cases q with
        | nil => exact hb rfl
        | cons hadj2 q' =>
          have h1 : a₁ = u := hnb_only a₁ hadj.symm
          have h2 : _ = u := hnb_only _ hadj2
          have hnodup := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
          have hmem : a₁ ∈ SimpleGraph.Walk.support (SimpleGraph.Walk.cons hadj2 q') := by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            right
            rw [h1, ← h2]
            exact SimpleGraph.Walk.start_mem_support q'
          exact hnodup.1 hmem
      intro x hx
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · exact ih hq_path ha₂ hb x hx'
  -- Lift any walk avoiding `v` into `T.induce {x | x ≠ v}`
  have hlift : ∀ {a b : V} (p : T.Walk a b) (ha : a ≠ v) (hb : b ≠ v),
      (∀ x ∈ p.support, x ≠ v) →
      ∃ p' : (T.induce {x : V | x ≠ v}).Walk ⟨a, ha⟩ ⟨b, hb⟩, p'.length = p.length := by
    intro a b p
    induction p with
    | nil =>
      intro ha hb _
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | cons hadj q ih =>
      rename_i a₁ a₂ b₁
      intro ha hb havoid
      have ha₂ : a₂ ≠ v := havoid a₂ (by simp)
      have hq_avoid : ∀ x ∈ q.support, x ≠ v := fun x hx ↦ havoid x (by simp [hx])
      obtain ⟨q', hq'⟩ := ih ha₂ hb hq_avoid
      have hadj' : (T.induce {x : V | x ≠ v}).Adj ⟨a₁, ha⟩ ⟨a₂, ha₂⟩ := hadj
      exact ⟨SimpleGraph.Walk.cons hadj' q', by simp [hq']⟩
  have hconn : (T.induce {x : V | x ≠ v}).Connected := by
    have : Nonempty {x : V // x ≠ v} := ⟨⟨u, huv⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.1 b.1
    obtain ⟨p', _⟩ := hlift p a.2 b.2 (hpath_avoids p hp a.2 b.2)
    exact ⟨p'⟩
  have htree' : (T.induce {x : V | x ≠ v}).IsTree := ⟨hconn, isAcyclic_induce hT.isAcyclic _⟩
  have hdist_eq : ∀ a b : {x : V // x ≠ v},
      (T.induce {x : V | x ≠ v}).dist a b = T.dist a.1 b.1 := by
    intro a b
    apply le_antisymm
    · obtain ⟨p, hp⟩ := (hT.connected a.1 b.1).exists_walk_length_eq_dist
      have hq_len : p.bypass.length = T.dist a.1 b.1 :=
        le_antisymm (p.length_bypass_le_length.trans hp.le) (T.dist_le p.bypass)
      obtain ⟨p', hp'⟩ := hlift p.bypass a.2 b.2 (hpath_avoids p.bypass p.bypass_isPath a.2 b.2)
      exact ((T.induce {x : V | x ≠ v}).dist_le p').trans (by rw [hp', hq_len])
    · obtain ⟨p', hp'⟩ := (hconn a b).exists_walk_length_eq_dist
      have hmap := T.dist_le (p'.map (SimpleGraph.Embedding.induce (G := T) _).toHom)
      rw [SimpleGraph.Walk.length_map, hp'] at hmap
      exact hmap
  have hdist_v : ∀ w : {x : V // x ≠ v},
      T.dist v w.1 = 1 + (T.induce {x : V | x ≠ v}).dist ⟨u, huv⟩ w := by
    intro w
    rw [hdist_eq ⟨u, huv⟩ w]
    apply le_antisymm
    · have htri := dist_triangle (hT.connected v u) (hT.connected u w.1)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_vu] at htri
      exact htri
    · obtain ⟨p, hp⟩ := (hT.connected v w.1).exists_walk_length_eq_dist
      generalize hw_eq : w.1 = w' at p hp
      cases p with
      | nil => exact absurd hw_eq w.2
      | cons hadj q =>
        rename_i y
        have hyu : y = u := hnb_only y hadj
        subst hyu
        have hle := T.dist_le q
        simp only [SimpleGraph.Walk.length_cons] at hp
        change 1 + T.dist y w' ≤ T.dist v w'
        omega
  exact ⟨htree', hdist_eq, hdist_v⟩

/-- For any tree `T` on `n` vertices and any vertex `u`, `2 * ∑ w, T.dist u w ≤ n * (n - 1)`,
with equality forcing an isomorphism `T ≃g pathGraph n` sending `u` to `0`. -/
private lemma two_mul_sum_dist_le (n : ℕ) :
    ∀ {V : Type*} [Fintype V] (T : SimpleGraph V),
      Fintype.card V = n → T.IsTree → ∀ u : V,
      2 * (∑ w : V, T.dist u w) ≤ n * (n - 1) ∧
      (2 * (∑ w : V, T.dist u w) = n * (n - 1) →
        ∃ φ : T ≃g SimpleGraph.pathGraph n, (φ u).val = 0) := by
  induction n with
  | zero =>
    intro V _ T hcard hT
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact fun u ↦ IsEmpty.elim this u
  | succ m ih =>
    intro V _ T hcard hT u
    classical
    cases m with
    | zero =>
      have huniq : ∀ x : V, x = u := fun x ↦
        (Fintype.card_le_one_iff.mp (by omega : Fintype.card V ≤ 1)) x u
      have hsum0 : ∑ w : V, T.dist u w = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ by rw [huniq w, SimpleGraph.dist_self]
      refine ⟨by simp [hsum0], fun _ ↦ ⟨{
        toFun := fun _ ↦ ⟨0, by omega⟩
        invFun := fun _ ↦ u
        left_inv := fun x ↦ (huniq x).symm
        right_inv := fun i ↦ by ext; omega
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.pathGraph_adj]
          constructor
          · intro h; omega
          · intro h; exact absurd ((huniq a).trans (huniq b).symm) h.ne
      }, rfl⟩⟩
    | succ k =>
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨z₁, z₂, hne12, hd1, hd2⟩ := hT.exists_ne_and_degree_eq_one
      have hz_ex : ∃ z : V, z ≠ u ∧ T.degree z = 1 := by
        by_cases h1 : z₁ = u
        · exact ⟨z₂, h1 ▸ hne12.symm, hd2⟩
        · exact ⟨z₁, h1, hd1⟩
      obtain ⟨z, hzu, hdegz⟩ := hz_ex
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdegz
      obtain ⟨p, hzp⟩ := Finset.card_eq_one.mp hdegz
      obtain ⟨hT', hdist', _⟩ := isTree_induce_ne_leaf hT hzp
      have hcard' : Fintype.card ↑{x : V | x ≠ z} = k + 1 := by
        change Fintype.card {x : V // x ≠ z} = k + 1
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      have hih := ih (T.induce {x : V | x ≠ z}) hcard' hT' ⟨u, hzu.symm⟩
      have hsum_split : (∑ w : V, T.dist u w) =
          T.dist u z + ∑ w : ↑{x : V | x ≠ z},
            (T.induce {x : V | x ≠ z}).dist ⟨u, hzu.symm⟩ w := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
        congr 1
        refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
          (fun w hw ↦ (hdist' ⟨u, hzu.symm⟩ ⟨w, (Finset.mem_erase.mp hw).1⟩).symm)
      -- `T.dist u z ≤ k + 1` since any path has `support.length ≤ Fintype.card V = k + 2`
      obtain ⟨walk0, hwalk0_len⟩ := (hT.connected u z).exists_walk_length_eq_dist
      let walk := walk0.bypass
      have hwalk_path : walk.IsPath := walk0.bypass_isPath
      have hwalk_len : walk.length = T.dist u z :=
        le_antisymm (walk0.length_bypass_le_length.trans hwalk0_len.le) (T.dist_le walk)
      have hsup_le : walk.support.length ≤ k + 2 := by
        have hnd := hwalk_path.support_nodup
        have hle := hnd.length_le_card
        omega
      have hdist_le : T.dist u z ≤ k + 1 := by
        have := walk.length_support
        omega
      have hih1 := hih.1
      rw [Nat.add_sub_cancel] at hih1
      have hcalc : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by ring
      have hbound : 2 * (∑ w : V, T.dist u w) ≤ (k + 1 + 1) * (k + 1 + 1 - 1) := by
        have h1 : (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 2) * (k + 1) := by
          simp only [Nat.add_sub_cancel]
        rw [h1, hsum_split]
        omega
      refine ⟨hbound, fun heq ↦ ?_⟩
      -- Equality forces `T.dist u z = k + 1`, so `walk` visits all `k + 2` vertices!
      have hdist_eq : T.dist u z = k + 1 := by
        have h1 : (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 2) * (k + 1) := by
          simp only [Nat.add_sub_cancel]
        rw [h1, hsum_split] at heq
        omega
      have hlen_eq : walk.length = k + 1 := hwalk_len.trans hdist_eq
      have hsup_eq : walk.support.length = Fintype.card V := by
        have := walk.length_support; omega
      have hmem_all : ∀ x : V, x ∈ walk.support := by
        intro x
        have hset : walk.support.toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup hwalk_path.support_nodup, hsup_eq]
        exact List.mem_toFinset.mp (hset ▸ Finset.mem_univ x)
      -- Use `walk.isPath.pathGraphIsoToSubgraph` to map `pathGraph (k + 2) ≃g T`!
      let ψ := hwalk_path.pathGraphIsoToSubgraph
      have hsub_all : ∀ x : V, x ∈ walk.toSubgraph.verts := fun x ↦
        walk.mem_verts_toSubgraph.mpr (hmem_all x)
      -- Every edge of `T` lies in `walk.toSubgraph`, else `walk` + that edge forms a cycle!
      have hedge_eq : ∀ a b : V,
          walk.toSubgraph.Adj a b ↔ T.Adj a b := by
        intro a b
        refine ⟨fun h ↦ walk.toSubgraph.adj_sub h, fun hab ↦ ?_⟩
        by_contra hnot
        let q : T.Walk a b := SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil
        have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.cons
          SimpleGraph.Walk.IsPath.nil (by simp [hab.ne])
        -- Inside `walk.toSubgraph`, `a` and `b` are connected by a path `r`
        have hr_conn : walk.toSubgraph.coe.Connected := by
          have : Nonempty walk.toSubgraph.verts := ⟨⟨a, hsub_all a⟩⟩
          refine ⟨fun x y ↦ ?_⟩
          obtain ⟨p_path⟩ := SimpleGraph.preconnected_pathGraph (walk.length + 1)
            (ψ.symm x) (ψ.symm y)
          refine ⟨by simpa using p_path.map ψ.toHom⟩
        obtain ⟨r, hr⟩ := hr_conn.exists_isPath ⟨a, hsub_all a⟩ ⟨b, hsub_all b⟩
        let rT : T.Walk a b := r.map walk.toSubgraph.hom
        have hrT_path : rT.IsPath := hr.map Subtype.val_injective
        have huniq_p := (hT.isAcyclic.subsingleton_path a b).elim ⟨rT, hrT_path⟩ ⟨q, hq_path⟩
        have hreq : rT = q := congrArg Subtype.val huniq_p
        have hr_len : r.length = 1 := by
          calc r.length = rT.length := (SimpleGraph.Walk.length_map walk.toSubgraph.hom r).symm
            _ = q.length := congrArg SimpleGraph.Walk.length hreq
            _ = 1 := rfl
        cases r with
        | nil => simp at hr_len
        | cons hadj_r r' =>
          cases r' with
          | nil => exact hnot hadj_r
          | cons _ _ => simp at hr_len
      let θ : SimpleGraph.pathGraph (k + 2) ≃g T :=
        { toFun := fun i ↦ (ψ ⟨i.val, by omega⟩).1
          invFun := fun x ↦ ⟨(ψ.symm ⟨x, hsub_all x⟩).val, by
            have := (ψ.symm ⟨x, hsub_all x⟩).isLt; omega⟩
          left_inv := fun i ↦ by ext; simp
          right_inv := fun x ↦ by
            have h := congrArg Subtype.val (ψ.apply_symm_apply ⟨x, hsub_all x⟩)
            simp
          map_rel_iff' := by
            intro i j
            rw [← hedge_eq]
            exact (ψ.map_rel_iff (a := ⟨i.val, by omega⟩) (b := ⟨j.val, by omega⟩)).trans
              (by simp [SimpleGraph.pathGraph_adj]) }
      refine ⟨θ.symm, ?_⟩
      have h0 : θ ⟨0, by omega⟩ = u := by
        change (ψ ⟨0, by omega⟩).1 = u
        simp [ψ, SimpleGraph.Walk.IsPath.pathGraphIsoToSubgraph,
          SimpleGraph.Walk.pathGraphHomToSubgraph]
      have hsymm : θ.symm u = ⟨0, by omega⟩ := (θ.symm_apply_eq).mpr h0.symm
      rw [hsymm]

/-- Attaching a leaf `v` to vertex `0` of `G - v ≃g pathGraph m` gives `G ≃g pathGraph (m + 1)`. -/
private lemma iso_pathGraph_of_leaf_at_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V} (hvu : G.neighborFinset v = {u})
    {m : ℕ} (φ : G.induce {x : V | x ≠ v} ≃g SimpleGraph.pathGraph m)
    (hu : u ≠ v) (h0 : (φ ⟨u, hu⟩).val = 0) :
    Nonempty (G ≃g SimpleGraph.pathGraph (m + 1)) := by
  classical
  have hnb_iff : ∀ x : V, G.Adj v x ↔ x = u := fun x ↦ by
    rw [← G.mem_neighborFinset v x, hvu, Finset.mem_singleton]
  let e : V ≃ Fin (m + 1) :=
    { toFun := fun x ↦ if hx : x = v then ⟨0, by omega⟩ else (φ ⟨x, hx⟩).succ
      invFun := fun i ↦ if hi : i.val = 0 then v else (φ.symm ⟨i.val - 1, by omega⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x = v
        · simp [hx]
        · simp only [hx, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, Nat.add_sub_cancel, Fin.eta, RelIso.symm_apply_apply]
      right_inv := fun i ↦ by
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]; ext; exact hi.symm
        · simp only [hi, ↓reduceDIte]
          have hne : (φ.symm ⟨i.val - 1, by omega⟩).1 ≠ v := (φ.symm ⟨i.val - 1, by omega⟩).2
          simp only [hne, ↓reduceDIte, Subtype.coe_eta, RelIso.apply_symm_apply]
          ext; change (i.val - 1) + 1 = i.val; omega }
  refine ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro x y
      change (SimpleGraph.pathGraph (m + 1)).Adj (e x) (e y) ↔ G.Adj x y
      dsimp only [e, Equiv.coe_fn_mk]
      by_cases hx : x = v <;> by_cases hy : y = v
      · subst hx hy; simp [SimpleGraph.irrefl]
      · subst hx
        simp only [↓reduceDIte, hy, SimpleGraph.pathGraph_adj, Fin.val_succ, hnb_iff]
        constructor
        · intro h
          have h0' : (φ ⟨y, hy⟩).val = 0 := by omega
          exact congrArg Subtype.val (φ.injective (Fin.ext (h0'.trans h0.symm)))
        · rintro rfl; omega
      · subst hy
        simp only [hx, ↓reduceDIte, SimpleGraph.pathGraph_adj, Fin.val_succ]
        rw [SimpleGraph.adj_comm, hnb_iff]
        constructor
        · intro h
          have h0' : (φ ⟨x, hx⟩).val = 0 := by omega
          exact congrArg Subtype.val (φ.injective (Fin.ext (h0'.trans h0.symm)))
        · rintro rfl; omega
      · simp only [hx, hy, ↓reduceDIte, SimpleGraph.pathGraph_adj, Fin.val_succ]
        have hφ := φ.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
        simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
          SimpleGraph.pathGraph_adj] at hφ
        rw [← hφ]; omega
  }⟩

/-- Upper bound `twiceWiener T ≤ 2 * (n + 1).choose 3` and path uniqueness for every tree `T`
on `n` vertices. -/
private lemma twiceWiener_le_and_path_iff (n : ℕ) :
    ∀ {V : Type*} [Fintype V] (T : SimpleGraph V),
      Fintype.card V = n → T.IsTree →
      twiceWiener T ≤ 2 * (n + 1).choose 3 ∧
      (twiceWiener T = 2 * (n + 1).choose 3 → Nonempty (T ≃g SimpleGraph.pathGraph n)) := by
  induction n with
  | zero =>
    intro V _ T hcard hT
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact IsEmpty.elim this hT.connected.nonempty.some
  | succ m ih =>
    intro V _ T hcard hT
    classical
    cases m with
    | zero =>
      obtain ⟨v₀⟩ := hT.connected.nonempty
      have huniq : ∀ x : V, x = v₀ := fun x ↦
        (Fintype.card_le_one_iff.mp (by omega : Fintype.card V ≤ 1)) x v₀
      have htw0 : twiceWiener T = 0 := by
        unfold twiceWiener
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
          rw [huniq a, huniq b, SimpleGraph.dist_self]
      refine ⟨by simp [htw0], fun _ ↦ ⟨{
        toFun := fun _ ↦ ⟨0, by omega⟩
        invFun := fun _ ↦ v₀
        left_inv := fun x ↦ (huniq x).symm
        right_inv := fun i ↦ by ext; omega
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.pathGraph_adj]
          constructor
          · intro h; omega
          · intro h; exact absurd ((huniq a).trans (huniq b).symm) h.ne
      }⟩⟩
    | succ k =>
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, _, _, hdegv, _⟩ := hT.exists_ne_and_degree_eq_one
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdegv
      obtain ⟨u, hvu⟩ := Finset.card_eq_one.mp hdegv
      have hadj : T.Adj v u := (T.mem_neighborFinset v u).mp (by rw [hvu]; simp)
      have huv : u ≠ v := hadj.ne.symm
      obtain ⟨hT', hdist', hdist_v⟩ := isTree_induce_ne_leaf hT hvu
      have hcard' : Fintype.card ↑{x : V | x ≠ v} = k + 1 := by
        change Fintype.card {x : V // x ≠ v} = k + 1
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      have hih := ih (T.induce {x : V | x ≠ v}) hcard' hT'
      have hsingle := two_mul_sum_dist_le (k + 1) (T.induce {x : V | x ≠ v}) hcard' hT' ⟨u, huv⟩
      -- Decompose `twiceWiener T` around leaf `v`
      have htw_eq : twiceWiener T = twiceWiener (T.induce {x : V | x ≠ v}) +
          2 * (k + 1) + 2 * ∑ w : ↑{x : V | x ≠ v},
            (T.induce {x : V | x ≠ v}).dist ⟨u, huv⟩ w := by
        unfold twiceWiener
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        have hrow_v : (∑ w : V, T.dist v w) =
            (k + 1) + ∑ w : ↑{x : V | x ≠ v}, (T.induce {x : V | x ≠ v}).dist ⟨u, huv⟩ w := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.dist_self, zero_add]
          have hbij : (∑ w ∈ Finset.univ.erase v, T.dist v w) =
              ∑ w : ↑{x : V | x ≠ v}, (1 + (T.induce {x : V | x ≠ v}).dist ⟨u, huv⟩ w) := by
            refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, rfl⟩)
              (fun w hw ↦ hdist_v ⟨w, (Finset.mem_erase.mp hw).1⟩)
          rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard',
            smul_eq_mul, mul_one]
        have hrest : (∑ a ∈ Finset.univ.erase v, ∑ b : V, T.dist a b) =
            (∑ a : ↑{x : V | x ≠ v}, ∑ b : ↑{x : V | x ≠ v},
              (T.induce {x : V | x ≠ v}).dist a b) +
            ((k + 1) + ∑ w : ↑{x : V | x ≠ v}, (T.induce {x : V | x ≠ v}).dist ⟨u, huv⟩ w) := by
          have hstep : ∀ a ∈ Finset.univ.erase v,
              (∑ b : V, T.dist a b) =
                (∑ b ∈ Finset.univ.erase v, T.dist a b) + T.dist v a := by
            intro a _
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.dist_comm, add_comm]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun a _ ↦ ⟨a.1, Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩, rfl⟩)
              (fun a ha ↦ ?_)
            refine Finset.sum_bij (fun b hb ↦ ⟨b, (Finset.mem_erase.mp hb).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
              (fun b hb ↦ (hdist' ⟨a, (Finset.mem_erase.mp ha).1⟩
                ⟨b, (Finset.mem_erase.mp hb).1⟩).symm)
          · rw [← hrow_v, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), SimpleGraph.dist_self,
              zero_add]
        rw [hrow_v, hrest]
        change (k + 1) + ∑ w : ↑{x : V | x ≠ v}, (T.induce {x : V | x ≠ v}).dist ⟨u, huv⟩ w +
            (twiceWiener (T.induce {x : V | x ≠ v}) +
              ((k + 1) + ∑ w : ↑{x : V | x ≠ v}, (T.induce {x : V | x ≠ v}).dist ⟨u, huv⟩ w)) =
            twiceWiener (T.induce {x : V | x ≠ v}) + 2 * (k + 1) +
              2 * ∑ w : ↑{x : V | x ≠ v}, (T.induce {x : V | x ≠ v}).dist ⟨u, huv⟩ w
        omega
      have hch : 2 * (k + 1 + 1 + 1).choose 3 =
          2 * (k + 1 + 1).choose 3 + 2 * (k + 1) + (k + 1) * k := by
        have h6a := six_mul_choose_three (k + 1 + 1)
        have h6b := six_mul_choose_three (k + 1)
        simp only [Nat.add_sub_cancel] at h6a h6b
        have h6 : 6 * (k + 1 + 1 + 1).choose 3 =
            6 * (k + 1 + 1).choose 3 + 3 * (2 * (k + 1) + (k + 1) * k) := by
          rw [h6a, h6b]; ring
        omega
      have h1 := hih.1
      have h2 := hsingle.1
      rw [Nat.add_sub_cancel] at h2
      have hle : twiceWiener T ≤ 2 * (k + 1 + 1 + 1).choose 3 := by omega
      refine ⟨hle, fun heq ↦ ?_⟩
      have hseq : 2 * ∑ w : ↑{x : V | x ≠ v}, (T.induce {x : V | x ≠ v}).dist ⟨u, huv⟩ w =
          (k + 1) * (k + 1 - 1) := by
        rw [Nat.add_sub_cancel]
        omega
      obtain ⟨φ, hφ0⟩ := hsingle.2 hseq
      exact iso_pathGraph_of_leaf_at_zero hvu φ huv hφ0

/-- Lower bound `2 * (n - 1)^2 ≤ twiceWiener T` and star uniqueness for every tree `T` on
`Fin n`. -/
private lemma twiceWiener_ge_and_star_iff {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    2 * (n - 1) ^ 2 ≤ twiceWiener T ∧
      (2 ≤ n → (twiceWiener T = 2 * (n - 1) ^ 2 ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) := by
  classical
  have hedge : T.edgeFinset.card + 1 = n := by
    have hnc := hT.ncard_edgeSet_add_one
    rw [← SimpleGraph.coe_edgeFinset T, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hnc
    exact hnc
  have hsum_deg : ∑ u : Fin n, T.degree u = 2 * (n - 1) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges T]
    omega
  -- Compare `T.dist u v` against `lb u v := if u = v then 0 else if T.Adj u v then 1 else 2`
  let lb : Fin n → Fin n → ℕ := fun u v ↦ if u = v then 0 else if T.Adj u v then 1 else 2
  have hlb_le : ∀ u v : Fin n, lb u v ≤ T.dist u v := by
    intro u v
    dsimp only [lb]
    split_ifs with huv hadj
    · simp
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    · have hne0 : T.dist u v ≠ 0 := by
        intro h0
        rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
        · exact huv rfl
        · exact hnr (hT.connected u v)
      have hne1 : T.dist u v ≠ 1 := fun h1 ↦ hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      omega
  have hlb_sum : ∑ u : Fin n, ∑ v : Fin n, lb u v = 2 * (n - 1) ^ 2 := by
    have hrow : ∀ u : Fin n, (∑ v : Fin n, lb u v) + T.degree u = 2 * (n - 1) := by
      intro u
      have hadd : ∀ v : Fin n,
          lb u v + (if T.Adj u v then 1 else 0) = if u = v then 0 else 2 := by
        intro v
        dsimp only [lb]
        split_ifs with huv hadj
        · subst huv; exact absurd hadj (T.loopless.irrefl u)
        · rfl
        · rfl
        · rfl
      have hdeg_eq : T.degree u = ∑ v : Fin n, if T.Adj u v then 1 else 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
        have hflt : T.neighborFinset u = Finset.univ.filter (fun v ↦ T.Adj u v) := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hflt, Finset.sum_filter]
      rw [hdeg_eq, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ ↦ hadd v,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp only [↓reduceIte, zero_add]
      have hrest : (∑ v ∈ Finset.univ.erase u, if u = v then 0 else 2) =
          ∑ _v ∈ Finset.univ.erase u, 2 :=
        Finset.sum_congr rfl fun v hv ↦ by simp [Ne.symm (Finset.mem_erase.mp hv).1]
      rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      ring
    have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun u _ ↦ hrow u
    rw [Finset.sum_add_distrib, hsum_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at htot
    have hn1 : 1 ≤ n := by
      have : Nonempty (Fin n) := hT.connected.nonempty
      exact (Fintype.card_pos_iff.mpr this).trans_eq (Fintype.card_fin n)
    zify [hn1] at htot ⊢
    linarith
  have hle : 2 * (n - 1) ^ 2 ≤ twiceWiener T := by
    rw [← hlb_sum]
    exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hlb_le u v
  refine ⟨hle, fun hn2 ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · -- Equality forces `T.dist u v = lb u v ≤ 2` for every `u, v`!
    have hdist_eq : ∀ u v : Fin n, T.dist u v = lb u v := by
      have hall : ∀ u ∈ (Finset.univ : Finset (Fin n)),
          ∑ v : Fin n, lb u v = ∑ v : Fin n, T.dist u v :=
        (Finset.sum_eq_sum_iff_of_le (fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hlb_le u v)).mp
          (hlb_sum.trans heq.symm)
      intro u v
      exact ((Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hlb_le u w)).mp
        (hall u (Finset.mem_univ u)) v (Finset.mem_univ v)).symm
    have hle2 : ∀ u v : Fin n, T.dist u v ≤ 2 := fun u v ↦ by
      rw [hdist_eq u v]; dsimp only [lb]; split_ifs <;> omega
    -- Pick a leaf `v` with unique neighbor `c`; then every `w ≠ c` has `T.dist c w ≤ 1`!
    have : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    obtain ⟨v, _, _, hdegv, _⟩ := hT.exists_ne_and_degree_eq_one
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdegv
    obtain ⟨c, hvc⟩ := Finset.card_eq_one.mp hdegv
    have hadj_vc : T.Adj v c := (T.mem_neighborFinset v c).mp (by rw [hvc]; simp)
    obtain ⟨_, hdist', hdist_v⟩ := isTree_induce_ne_leaf hT hvc
    have hcov : ∀ w : Fin n, w ≠ c → T.Adj c w := by
      intro w hwc
      by_cases hwv : w = v
      · exact hwv ▸ hadj_vc.symm
      · have h1 := hdist_v ⟨w, hwv⟩
        have h2 := hle2 v w
        have h3 := hdist' ⟨c, hadj_vc.ne.symm⟩ ⟨w, hwv⟩
        dsimp only at h1 h3
        rw [h3] at h1
        have hdcw : T.dist c w ≤ 1 := by omega
        have hne0 : T.dist c w ≠ 0 := by
          intro h0
          rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
          · exact hwc rfl
          · exact hnr (hT.connected c w)
        exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
    have hTeq : T = SimpleGraph.starGraph c := by
      ext a b
      rw [SimpleGraph.starGraph_adj]
      constructor
      · intro hab
        refine ⟨hab.ne, ?_⟩
        by_contra hnc
        push Not at hnc
        have hcl : T.IsNClique 3 ({c, a, b} : Finset (Fin n)) := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact hcov _ hnc.1
            · exact hcov _ hnc.2
            · exact (hcov _ hnc.1).symm
            · exact absurd rfl hxy
            · exact hab
            · exact (hcov _ hnc.2).symm
            · exact hab.symm
            · exact absurd rfl hxy
          · rw [Finset.card_insert_of_notMem (by simp [Ne.symm hnc.1, Ne.symm hnc.2]),
              Finset.card_pair hab.ne]
        exact hT.isAcyclic.cliqueFree_three {c, a, b} hcl
      · rintro ⟨hne, rfl | rfl⟩
        · exact hcov b hne.symm
        · exact (hcov a hne).symm
    exact ⟨c, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := by intro x y; rw [hTeq]; rfl }⟩⟩
  · rintro ⟨c, ⟨φ⟩⟩
    rw [twiceWiener_congr φ, ← two_mul_wienerIndex_univ, wienerIndex_starGraph]

/-- For `n ∈ {1, 2, 3}`, `pathGraph n` is isomorphic to a star graph. -/
private lemma pathGraph_iso_star_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ∃ c : Fin n, Nonempty (SimpleGraph.pathGraph n ≃g SimpleGraph.starGraph c) := by
  match n with
  | 1 =>
    refine ⟨⟨0, by omega⟩, ⟨{
      toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj, SimpleGraph.pathGraph_adj]
        omega
    }⟩⟩
  | 2 =>
    refine ⟨⟨0, by omega⟩, ⟨{
      toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj, SimpleGraph.pathGraph_adj,
          Fin.ext_iff]
        omega
    }⟩⟩
  | 3 =>
    refine ⟨⟨1, by omega⟩, ⟨{
      toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        simp only [Equiv.refl_apply, SimpleGraph.starGraph_adj, SimpleGraph.pathGraph_adj,
          Fin.ext_iff]
        omega
    }⟩⟩

/-- **Entringer–Jackson–Snyder extremal Wiener index theorem for trees.** Let $T$ be a tree on
the vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, with Wiener index
$W(T) = \sum_{\{u, v\}} d(u, v)$, the sum over unordered pairs of distinct vertices of their
path distance in $T$. Then

$$(n - 1)^2 \le W(T) \le \binom{n + 1}{3}.$$

For $n \ge 4$, equality on the left holds if and only if $T$ is isomorphic to a star
$K_{1,n-1}$, and equality on the right if and only if $T$ is isomorphic to the path $P_n$ on
$0, \dots, n - 1$. For $n \le 3$, $T$ is isomorphic both to a star $K_{1,n-1}$ and to $P_n$, and
both bounds are equalities.

Source: R. C. Entringer, D. E. Jackson and D. A. Snyder, *Distance in graphs*, Czechoslovak
Mathematical Journal 26(2) (1976) 283–296, https://doi.org/10.21136/cmj.1976.101401 (Theorem
2.3, p. 285, with $n - 1$ edges), for the two bounds; M. Knor, R. Škrekovski and A. Tepeh,
*Mathematical aspects of Wiener index*, Ars Mathematica Contemporanea 11 (2016) 327–352,
https://doi.org/10.26493/1855-3974.795.ebf (Section 2, p. 330), which states that among trees on
$n$ vertices the star minimizes and the path maximizes the Wiener index. The sources cited here
do not state the characterization of equality for $n \ge 4$. The sources do not state the case
$n \le 3$. -/
public theorem extremal_wienerIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    (hT : T.IsTree) :
    (n - 1) ^ 2 ≤ wienerIndex T Finset.univ ∧
      wienerIndex T Finset.univ ≤ (n + 1).choose 3 ∧
      (4 ≤ n → (wienerIndex T Finset.univ = (n - 1) ^ 2 ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (4 ≤ n → (wienerIndex T Finset.univ = (n + 1).choose 3 ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (n ≤ 3 → (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        wienerIndex T Finset.univ = (n - 1) ^ 2 ∧
        wienerIndex T Finset.univ = (n + 1).choose 3) := by
  classical
  have hn1 : 1 ≤ n := by
    have : Nonempty (Fin n) := hT.connected.nonempty
    exact (Fintype.card_pos_iff.mpr this).trans_eq (Fintype.card_fin n)
  have h2 := two_mul_wienerIndex_univ T
  obtain ⟨hlo2, hstar_iff⟩ := twiceWiener_ge_and_star_iff T hT
  obtain ⟨hhi2, hpath_imp⟩ := twiceWiener_le_and_path_iff n T (Fintype.card_fin n) hT
  refine ⟨by omega, by omega, fun hn4 ↦ ?_, fun hn4 ↦ ?_, fun hn3 ↦ ?_⟩
  · rw [← hstar_iff (by omega), ← h2]
    omega
  · constructor
    · intro heq
      exact hpath_imp (by omega)
    · rintro ⟨φ⟩
      have htw := twiceWiener_congr φ
      rw [← two_mul_wienerIndex_univ (SimpleGraph.pathGraph n), (wienerIndex_pathGraph n).1] at htw
      omega
  · have hbd_eq : (n - 1) ^ 2 = (n + 1).choose 3 := by
      interval_cases n <;> decide
    have heq_lo : wienerIndex T Finset.univ = (n - 1) ^ 2 := by omega
    have heq_hi : wienerIndex T Finset.univ = (n + 1).choose 3 := by omega
    obtain ⟨φ⟩ := hpath_imp (by omega)
    obtain ⟨c, ⟨ψ⟩⟩ := pathGraph_iso_star_of_le_three hn1 hn3
    exact ⟨⟨c, ⟨φ.trans ψ⟩⟩, ⟨φ⟩, heq_lo, heq_hi⟩

end TreeExtremality

end WantedExt.Chemistry.ChemicalGraphTheory
