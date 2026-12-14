/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.Identifiability
public import CSLibExt.MachineLearning.GraphicalModels.DoCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Joint Back-Door Adjustment in Causal DAGs

This module proves Pearl's joint back-door adjustment formula for heterogeneous finite causal
Bayesian networks. Given node-specific finite nonempty state spaces $\alpha_k$, the tagged
network `taggedBayesNet` embeds configurations into $\Sigma_k \alpha_k$ while assigning zero
probability to any mistagged configuration both observationally and under interventions.

For pairwise disjoint node sets $A, B, Z$ with $A, B$ nonempty, if every pair
$(i, j) \in A \times B$ satisfies the back-door criterion relative to $Z$ and every supported
stratum $z$ satisfies $P(A = a, Z = z) > 0$, then:
$$P^{\mathrm{do}(A = a)}(B = b) = \sum_{z : P(Z = z) > 0} P(Z = z) \,
  \frac{P(A = a, B = b, Z = z)}{P(A = a, Z = z)}.$$

The proof combines:
1. Support reduction of `taggedBayesNet` marginals to typed configurations
   $(k : \mathrm{Fin}\ n) \to \alpha_k$;
2. Invariance of non-descendant marginals $P^{\mathrm{do}(A=a)}(Z = z) = P(Z = z)$ via
   `BayesNet.doCalculus_rule3`;
3. Action/observation exchange $P^{\mathrm{do}(A=a)}(B = b \mid Z = z) = P(B = b \mid A = a, Z = z)$
   via `BayesNet.doCalculus_rule2` after verifying d-separation in $G_{\underline{A}}$.

Source: J. Pearl, *Causal diagrams for empirical research*, Biometrika 82(4) (1995), 669–688,
§3.1, Definition 3, Theorem 1, eq. (6); §4.3, Theorem 3, Rule 2.
-/

@[expose] public section

namespace WantedExt.Biology.BackdoorAdjustmentWanted

open Cslib.MachineLearning.GraphicalModels Convexity Finset MetaMathlibExt.FiniteWeight

open Classical in
/-- Embed node-specific state spaces in their tagged disjoint union. At correctly tagged
parent tuples the table is pushed forward by the node's inclusion; at other tuples it is
a point mass at a fixed state of that node. The parent lists are unchanged. -/
noncomputable def taggedBayesNet {n : ℕ} (α : Fin n → Type*)
    [∀ k, Nonempty (α k)] (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k)) : BayesNet (Σ k, α k) n where
  pa := pa
  cpt k u :=
    if h : ∀ j : pa k, (u j).1 = Fin.castLE k.2.le j.1 then
      (cpt k (fun j => (h j) ▸ (u j).2)).map (Sigma.mk k)
    else StdSimplex.single ⟨k, Classical.arbitrary (α k)⟩

private def embedTyped {n : ℕ} {α : Fin n → Type*} (x : (k : Fin n) → α k) :
    Fin n → (Σ k, α k) :=
  fun k => ⟨k, x k⟩

private lemma embedTyped_injective {n : ℕ} {α : Fin n → Type*} :
    Function.Injective (embedTyped (n := n) (α := α)) := by
  intro x₁ x₂ h
  funext k
  have hk : (⟨k, x₁ k⟩ : Σ i, α i) = ⟨k, x₂ k⟩ := congrFun h k
  exact eq_of_heq (Sigma.mk.inj_iff.mp hk).2

private lemma taggedBayesNet_cpt_eq_zero_of_fst_ne {n : ℕ} (α : Fin n → Type*)
    [∀ k, Nonempty (α k)] (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k))
    (k : Fin n) (u : (taggedBayesNet α pa cpt).pa k → Σ i, α i)
    (v : Σ i, α i) (hv : v.1 ≠ k) :
    ((taggedBayesNet α pa cpt).cpt k u).weights v = 0 := by
  classical
  simp only [taggedBayesNet]
  split_ifs with h
  · rw [StdSimplex.weights_map]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨a, ha⟩
    exact hv (congrArg Sigma.fst ha).symm
  · have hne : v ≠ ⟨k, Classical.arbitrary (α k)⟩ := fun heq => hv (congrArg Sigma.fst heq)
    simp [StdSimplex.single, hne]

private lemma taggedBayesNet_joint_eq_zero_of_mistagged {n : ℕ} (α : Fin n → Type*)
    [∀ k, Nonempty (α k)] [Nonempty (Σ k, α k)] (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k))
    (y : Fin n → Σ i, α i) (h : ∃ k, (y k).1 ≠ k) :
    (taggedBayesNet α pa cpt).joint y = 0 := by
  obtain ⟨k, hk⟩ := h
  rw [BayesNet.joint_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k)
    (taggedBayesNet_cpt_eq_zero_of_fst_ne α pa cpt k _ (y k) hk)

private lemma taggedBayesNet_mutilateSet_joint_eq_zero_of_mistagged {n : ℕ} (α : Fin n → Type*)
    [∀ k, Nonempty (α k)] [Nonempty (Σ k, α k)]
    (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k))
    (A : Finset (Fin n)) (w : Fin n → Σ i, α i) (hw : ∀ k, (w k).1 = k)
    (y : Fin n → Σ i, α i) (h : ∃ k, (y k).1 ≠ k) :
    ((taggedBayesNet α pa cpt).mutilateSet A w).joint y = 0 := by
  classical
  obtain ⟨k, hk⟩ := h
  rw [BayesNet.joint_mutilateSet]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  by_cases hkA : k ∈ A
  · simp only [hkA, ↓reduceIte]
    have hne : y k ≠ w k := fun heq => hk (by rw [heq, hw k])
    simp [hne]
  · simp only [hkA, ↓reduceIte]
    exact taggedBayesNet_cpt_eq_zero_of_fst_ne α pa cpt k _ (y k) hk

private lemma sigma_mk_cast_eq {ι : Type*} {β : ι → Type*} {k : ι}
    (s : Σ i, β i) (h : s.1 = k) :
    (⟨k, h ▸ s.2⟩ : Σ i, β i) = s := by
  cases s
  subst h
  rfl

open Classical in
private lemma marginal_eq_sum_typed {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    (p : (Fin n → Σ k, α k) → ℝ)
    (hzero : ∀ y, (∃ k, (y k).1 ≠ k) → p y = 0)
    (S : Finset (Fin n)) (x₀ : (k : Fin n) → α k) :
    marginal p (S : Set (Fin n)) (embedTyped x₀) =
      ∑ x : (k : Fin n) → α k with ∀ k ∈ S, x k = x₀ k, p (embedTyped x) := by
  unfold marginal
  have hsub :
      ∑ y ∈ univ.filter (fun y : Fin n → Σ k, α k => ∀ v ∈ (S : Set (Fin n)),
          y v = embedTyped x₀ v), p y =
        ∑ y ∈ univ.filter (fun y : Fin n → Σ k, α k =>
          (∀ v ∈ S, y v = embedTyped x₀ v) ∧ ∀ k, (y k).1 = k), p y := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, mem_coe] at hy ⊢
      exact hy.1
    · intro y hy hnot
      simp only [mem_filter, mem_univ, true_and, mem_coe] at hy hnot
      have hex : ∃ k, (y k).1 ≠ k := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hy, hall⟩
      exact hzero y hex
  refine Eq.trans
    (b := ∑ y ∈ univ.filter (fun y : Fin n → Σ k, α k =>
      (∀ v ∈ S, y v = embedTyped x₀ v) ∧ ∀ k, (y k).1 = k), p y)
    (by convert hsub) ?_
  symm
  refine Finset.sum_nbij (fun x => embedTyped x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨fun v hv => ?_, fun _ => rfl⟩
    simp only [embedTyped, hx v hv]
  · intro x₁ _ x₂ _ h
    exact embedTyped_injective h
  · intro y hy
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy
    refine ⟨fun k => (hy.2 k) ▸ (y k).2, ?_, ?_⟩
    · simp only [mem_coe, mem_filter, mem_univ, true_and]
      intro v hv
      have hvy : y v = ⟨v, x₀ v⟩ := hy.1 v hv
      have hcast : (⟨v, (hy.2 v) ▸ (y v).2⟩ : Σ k, α k) = y v :=
        sigma_mk_cast_eq (y v) (hy.2 v)
      have heq : (⟨v, (hy.2 v) ▸ (y v).2⟩ : Σ k, α k) = ⟨v, x₀ v⟩ := hcast.trans hvy
      exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    · funext k
      exact sigma_mk_cast_eq (y k) (hy.2 k)

private lemma joint_mutilateSet_congr {β : Type*} [Nonempty β] {n : ℕ}
    (b : BayesNet β n) (A : Finset (Fin n)) {w₁ w₂ : Fin n → β}
    (hw : ∀ k ∈ A, w₁ k = w₂ k) :
    (b.mutilateSet A w₁).joint = (b.mutilateSet A w₂).joint := by
  classical
  funext x
  rw [BayesNet.joint_mutilateSet, BayesNet.joint_mutilateSet]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ A
  · simp [hj, hw j hj]
  · simp [hj]

private lemma dSeparated_mutilateSet_empty_of_not_isDescendant {β : Type*} [Nonempty β] {n : ℕ}
    (b : BayesNet β n) {A Z : Finset (Fin n)} (hAZ : Disjoint A Z) (x : Fin n → β)
    (hdesc : ∀ i ∈ A, ∀ z ∈ Z, ¬ b.IsDescendant i z) :
    (b.mutilateSet A x).DSeparated (Z : Set (Fin n)) (A : Set (Fin n)) ∅ := by
  set M := b.mutilateSet A x
  intro z hz i hi p hp
  rw [mem_coe] at hz hi
  suffices hrev : M.PathBlocked ∅ p.reverse by
    simpa using M.pathBlocked_reverse hrev
  set q := p.reverse
  have hq : M.IsPath i z q := M.isPath_reverse hp
  obtain ⟨_, hch, hhead, hlast⟩ := hq
  have hne : i ≠ z := fun h => Finset.disjoint_left.mp hAZ hi (h ▸ hz)
  have hlen : 1 < q.length := by
    by_contra hle
    have hq_nonempty : q ≠ [] := by
      intro hempty
      simp [hempty] at hhead
    have hq_len1 : q.length = 1 := by
      have : 0 < q.length := List.length_pos_of_ne_nil hq_nonempty
      omega
    rcases List.length_eq_one_iff.mp hq_len1 with ⟨v, hv⟩
    rw [hv] at hhead hlast
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    exact hne (hhead.symm.trans hlast)
  by_cases hcoll :
      ∃ (k : ℕ) (hk : k + 2 < q.length), M.Edge q[k] q[k + 1] ∧ M.Edge q[k + 2] q[k + 1]
  · obtain ⟨k, hk, h1, h2⟩ := hcoll
    exact ⟨k, hk, Or.inl ⟨h1, h2, fun _ _ hd => Set.notMem_empty _ hd⟩⟩
  · exfalso
    have hq0 : q[0] = i := by
      have := q.head?_eq_getElem?
      rw [hhead, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    have hdir : ∀ (m : ℕ) (hm : m < q.length),
        M.IsDescendant i q[m] ∧ (∀ hpos : 0 < m, M.Edge q[m - 1] q[m]) := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact ⟨hq0 ▸ Relation.ReflTransGen.refl, fun h => (Nat.not_lt_zero 0 h).elim⟩
      | succ m ih =>
        intro hm
        obtain ⟨hdesc_m, hedge_m⟩ := ih (by omega)
        have hadj : M.Adj q[m] q[m + 1] :=
          List.isChain_iff_getElem.mp hch m (by omega)
        have hstep : M.Edge q[m] q[m + 1] := by
          rcases hadj with hfwd | hbwd
          · exact hfwd
          · cases m with
            | zero =>
              rw [hq0] at hbwd
              exact (((b.edge_mutilateSet_iff A x).1 hbwd).2 hi).elim
            | succ m' =>
              have hprev : M.Edge q[m'] q[m' + 1] := hedge_m (Nat.succ_pos m')
              exact (hcoll ⟨m', hm, hprev, hbwd⟩).elim
        exact ⟨hdesc_m.tail hstep, fun _ => hstep⟩
    have hqlast : q[q.length - 1]'(by omega) = z := by
      have := q.getLast?_eq_getElem?
      rw [hlast, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this.symm
    have hMdesc : M.IsDescendant i z := by
      rw [← hqlast]
      exact (hdir (q.length - 1) (by omega)).1
    exact hdesc i hi z hz (hMdesc.of_mutilateSet b)

private lemma marginal_mutilateSet_eq_of_not_isDescendant {β : Type*} [Fintype β]
    [Nonempty β] {n : ℕ}
    (b : BayesNet β n) {A Z : Finset (Fin n)} (hAZ : Disjoint A Z) (x : Fin n → β)
    (hdesc : ∀ i ∈ A, ∀ z ∈ Z, ¬ b.IsDescendant i z) :
    marginal (b.mutilateSet A x).joint (Z : Set (Fin n)) x =
      marginal b.joint (Z : Set (Fin n)) x := by
  classical
  have hempty : ∀ b' : BayesNet β n,
      marginal b'.joint ((∅ : Finset (Fin n)) : Set (Fin n)) x = 1 := by
    intro b'
    unfold marginal
    simp only [coe_empty, Set.mem_empty_iff_false, false_implies, implies_true, filter_true]
    exact b'.sum_joint
  have hrule3 := b.doCalculus_rule3 (X := ∅) (Y := Z) (Z := A) (W := ∅) x
    (Finset.disjoint_empty_left Z) (Finset.disjoint_empty_left A) (Finset.disjoint_empty_left ∅)
    hAZ.symm (Finset.disjoint_empty_right Z) (Finset.disjoint_empty_right A) A
    (by intro a; simp)
    (by
      rw [Finset.empty_union, Finset.empty_union, Finset.coe_empty]
      exact dSeparated_mutilateSet_empty_of_not_isDescendant b hAZ x hdesc)
    (by rw [hempty]; exact one_ne_zero)
    (by rw [hempty]; exact one_ne_zero)
  simp only [Finset.empty_union, Finset.union_empty, b.joint_mutilateSet_empty x,
    hempty, div_one] at hrule3
  exact hrule3

private lemma dSeparated_cutOut_of_backdoor {β : Type*} [Nonempty β] {n : ℕ}
    (b : BayesNet β n) {A B Z : Finset (Fin n)} (hAB : Disjoint A B) (x : Fin n → β)
    (hbackdoor : ∀ i ∈ A, ∀ j ∈ B, b.BackdoorCriterion i j Z) :
    ((b.mutilateSet ∅ x).cutOut A x).DSeparated (B : Set (Fin n)) (A : Set (Fin n))
      ((∅ ∪ Z : Finset (Fin n)) : Set (Fin n)) := by
  set H := (b.mutilateSet ∅ x).cutOut A x
  have hedge_iff : ∀ u v, H.Edge u v ↔ b.Edge u v ∧ u ∉ A := by
    intro u v
    rw [BayesNet.edge_cutOut_iff, BayesNet.edge_mutilateSet_iff]
    simp
  have hedge_imp : ∀ {u v}, H.Edge u v → b.Edge u v := fun h => (hedge_iff _ _).1 h |>.1
  have hdesc_imp : ∀ {u v}, H.IsDescendant u v → b.IsDescendant u v := by
    intro u v h
    induction h with
    | refl => exact .refl
    | tail _ hst ih => exact ih.tail (hedge_imp hst)
  rw [Finset.empty_union]
  intro y hy i hi p hp
  rw [mem_coe] at hy hi
  suffices hrev : H.PathBlocked (Z : Set (Fin n)) p.reverse by
    simpa using H.pathBlocked_reverse hrev
  set q := p.reverse
  have hq : H.IsPath i y q := H.isPath_reverse hp
  obtain ⟨hnd, hch, hhead, hlast⟩ := hq
  have hne : i ≠ y := fun h => Finset.disjoint_left.mp hAB hi (h ▸ hy)
  have hlen : 1 < q.length := by
    by_contra hle
    have hq_nonempty : q ≠ [] := by
      intro hempty
      simp [hempty] at hhead
    have hq_len1 : q.length = 1 := by
      have : 0 < q.length := List.length_pos_of_ne_nil hq_nonempty
      omega
    rcases List.length_eq_one_iff.mp hq_len1 with ⟨v, hv⟩
    rw [hv] at hhead hlast
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    exact hne (hhead.symm.trans hlast)
  have hq0 : q[0] = i := by
    have := q.head?_eq_getElem?
    rw [hhead, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this.symm
  have hfirst_adj : H.Adj q[0] q[1] := List.isChain_iff_getElem.mp hch 0 (by omega)
  have hfirst_in : b.Edge q[1] i := by
    rw [hq0] at hfirst_adj
    rcases hfirst_adj with hfwd | hbwd
    · exact (((hedge_iff i q[1]).1 hfwd).2 hi).elim
    · exact hedge_imp hbwd
  have hbpath : b.IsPath i y q :=
    ⟨hnd, hch.imp fun _ _ hab => hab.imp hedge_imp hedge_imp, hhead, hlast⟩
  obtain ⟨k, hk, hblk⟩ := (hbackdoor i hi y hy).2 q hbpath ⟨hlen, hfirst_in⟩
  refine ⟨k, hk, ?_⟩
  rcases hblk with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hadj1 : H.Adj q[k] q[k + 1] := List.isChain_iff_getElem.mp hch k (by omega)
    have hadj2 : H.Adj q[k + 1] q[k + 2] := List.isChain_iff_getElem.mp hch (k + 1) (by omega)
    have hH1 : H.Edge q[k] q[k + 1] := by
      rcases hadj1 with h | h
      · exact h
      · exact (lt_asymm h1.1 (hedge_imp h).1).elim
    have hH2 : H.Edge q[k + 2] q[k + 1] := by
      rcases hadj2 with h | h
      · exact (lt_asymm h2.1 (hedge_imp h).1).elim
      · exact h
    exact Or.inl ⟨hH1, hH2, fun d hd => h3 d (hdesc_imp hd)⟩
  · exact Or.inr ⟨fun hc => h1 ⟨hedge_imp hc.1, hedge_imp hc.2⟩, h2⟩

set_option linter.unusedVariables false in
open Classical in
/-- **Joint back-door adjustment.** In a finite causal DAG with finite nonempty
node-specific state spaces, `cpt` gives a normalized nonnegative table for every parent
assignment, including unsupported ones. Observations have the product law `G.joint`;
the causal intervention is `G.mutilateSet A w`, whose truncated product law is
`BayesNet.joint_mutilateSet`.

For pairwise disjoint `A`, `B`, `Z` with `A` and `B` nonempty, assume the existing
back-door criterion for every treatment–outcome pair. It excludes descendants of treatments
from `Z` and blocks every incoming-first simple skeleton path, using collider/descendant
blocking. For the chosen joint treatment assignment `a`, require positivity of its joint
cell with each supported `z`. Then every joint outcome assignment `b` satisfies
`Pᵈᵒ(A=a)(B=b) = ∑_{z : P(Z=z)>0} P(Z=z) P(A=a,B=b,Z=z) / P(A=a,Z=z)`.
Zero-mass strata are omitted; empty `Z` has its single empty assignment of mass one.

The tagged encoding assigns zero probability to incorrectly tagged configurations, both
observationally and under interventions at original states, so the sums over typed
configurations recover the original heterogeneous-state probabilities without full support.
The action/observation test uses outgoing-arrow deletion (`BayesNet.cutOut`) and
d-separation (`BayesNet.DSeparated`), as in `BayesNet.doCalculus_rule2`.

Source: J. Pearl, "Causal diagrams for empirical research", Biometrika 82(4) (1995),
669–688, §3.1, Definition 3 (extension to sets), Theorem 1 and equation (6);
§4.3, Theorem 3, Rule 2, https://doi.org/10.1093/biomet/82.4.669. -/
public theorem joint_backdoor_adjustment {n : ℕ} (α : Fin n → Type*)
    [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
    (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k))
    (A B Z : Finset (Fin n)) (hAB : Disjoint A B) (hAZ : Disjoint A Z)
    (hBZ : Disjoint B Z) (hA : A.Nonempty) (hB : B.Nonempty)
    (a : (k : A) → α k.1) :
    letI : Nonempty (Σ k, α k) :=
      ⟨⟨hA.choose, Classical.arbitrary (α hA.choose)⟩⟩
    let G := taggedBayesNet α pa cpt
    let P := fun x : (k : Fin n) → α k => G.joint (fun k => ⟨k, x k⟩)
    ∀ (hbackdoor : ∀ i ∈ A, ∀ j ∈ B, G.BackdoorCriterion i j Z)
      (hpos : ∀ z : (k : Z) → α k.1,
        0 < (∑ x with (fun k : Z => x k.1) = z, P x) →
          0 < (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x)),
    ∀ b : (k : B) → α k.1,
      let w : Fin n → (Σ k, α k) := fun k =>
        ⟨k, if h : k ∈ A then a ⟨k, h⟩ else Classical.arbitrary (α k)⟩
      (∑ x : (k : Fin n) → α k with (fun k : B => x k.1) = b,
        (G.mutilateSet A w).joint (fun k => ⟨k, x k⟩)) =
        ∑ z : (k : Z) → α k.1 with
            0 < (∑ x with (fun k : Z => x k.1) = z, P x),
          (∑ x with (fun k : Z => x k.1) = z, P x) *
            ((∑ x with (fun k : A => x k.1) = a ∧ (fun k : B => x k.1) = b ∧
                (fun k : Z => x k.1) = z, P x) /
              (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x)) := by
  intro G P hbackdoor hpos b w
  let _ : Nonempty (Σ k, α k) := ⟨⟨hA.choose, Classical.arbitrary (α hA.choose)⟩⟩
  set Q : ((k : Fin n) → α k) → ℝ := fun x => (G.mutilateSet A w).joint (embedTyped x)
  have hdesc : ∀ i ∈ A, ∀ z ∈ Z, ¬ G.IsDescendant i z := fun i hi z hz =>
    (hbackdoor i hi hB.choose hB.choose_spec).1 z hz
  have hP_nonneg : ∀ x, 0 ≤ P x := fun x => G.toChain.joint_nonneg n (embedTyped x)
  have hQ_nonneg : ∀ x, 0 ≤ Q x := fun x =>
    (G.mutilateSet A w).toChain.joint_nonneg n (embedTyped x)
  have hGzero : ∀ y, (∃ k, (y k).1 ≠ k) → G.joint y = 0 :=
    taggedBayesNet_joint_eq_zero_of_mistagged α pa cpt
  -- Step 1: Decompose LHS over strata z : (k : Z) → α k.1
  have hfiber :
      (∑ x : (k : Fin n) → α k with (fun k : B => x k.1) = b, Q x) =
        ∑ z : (k : Z) → α k.1,
          ∑ x : (k : Fin n) → α k with (fun k : B => x k.1) = b ∧ (fun k : Z => x k.1) = z,
            Q x := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := fun x (k : Z) => x k.1)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp
  change (∑ x : (k : Fin n) → α k with (fun k : B => x k.1) = b, Q x) = _
  rw [hfiber]
  -- Helper: build a typed configuration agreeing with a on A, b on B, and z on Z
  let cfg : ((k : Z) → α k.1) → (k : Fin n) → α k := fun z k =>
    if hA' : k ∈ A then a ⟨k, hA'⟩
    else if hB' : k ∈ B then b ⟨k, hB'⟩
    else if hZ' : k ∈ Z then z ⟨k, hZ'⟩
    else Classical.arbitrary (α k)
  have hcfgA : ∀ z (k : A), cfg z k.1 = a k := fun z k => by
    simp [cfg, k.2]
  have hcfgB : ∀ z (k : B), cfg z k.1 = b k := fun z k => by
    have hnotA : k.1 ∉ A := Finset.disjoint_right.mp hAB k.2
    simp [cfg, hnotA, k.2]
  have hcfgZ : ∀ z (k : Z), cfg z k.1 = z k := fun z k => by
    have hnotA : k.1 ∉ A := Finset.disjoint_right.mp hAZ k.2
    have hnotB : k.1 ∉ B := Finset.disjoint_right.mp hBZ k.2
    simp [cfg, hnotA, hnotB, k.2]
  have hmut_eq : ∀ z, (G.mutilateSet A (embedTyped (cfg z))).joint = (G.mutilateSet A w).joint := by
    intro z
    refine joint_mutilateSet_congr G A fun k hk => ?_
    simp only [embedTyped, w, hk, ↓reduceDIte, hcfgA z ⟨k, hk⟩]
  have hQzero : ∀ y, (∃ k, (y k).1 ≠ k) → (G.mutilateSet A w).joint y = 0 :=
    taggedBayesNet_mutilateSet_joint_eq_zero_of_mistagged α pa cpt A w (fun _ => rfl)
  -- Step 2: Stratum marginal invariance P^{do(A=a)}(Z = z) = P(Z = z)
  have hZ_inv : ∀ z : (k : Z) → α k.1,
      (∑ x with (fun k : Z => x k.1) = z, Q x) =
        ∑ x with (fun k : Z => x k.1) = z, P x := by
    intro z
    have hinv := marginal_mutilateSet_eq_of_not_isDescendant G hAZ (embedTyped (cfg z)) hdesc
    rw [hmut_eq z] at hinv
    rw [marginal_eq_sum_typed _ hQzero Z (cfg z),
      marginal_eq_sum_typed _ hGzero Z (cfg z)] at hinv
    have hfilt : ∀ (f : ((k : Fin n) → α k) → ℝ),
        (∑ x with ∀ k ∈ Z, x k = cfg z k, f x) = ∑ x with (fun k : Z => x k.1) = z, f x := by
      intro f
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [mem_filter, mem_univ, true_and, funext_iff, Subtype.forall]
      constructor <;> intro h k hk
      · rw [h k hk, hcfgZ z ⟨k, hk⟩]
      · rw [h k hk, hcfgZ z ⟨k, hk⟩]
    simp only [hfilt] at hinv
    exact hinv
  -- Step 3: Restrict outer sum to supported strata 0 < P(Z = z)
  have hrestrict :
      (∑ z : (k : Z) → α k.1,
          ∑ x with (fun k : B => x k.1) = b ∧ (fun k : Z => x k.1) = z, Q x) =
        ∑ z : (k : Z) → α k.1 with 0 < (∑ x with (fun k : Z => x k.1) = z, P x),
          ∑ x with (fun k : B => x k.1) = b ∧ (fun k : Z => x k.1) = z, Q x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hnot => ?_
    simp only [mem_filter, mem_univ, true_and, not_lt] at hnot
    have hP0 : (∑ x with (fun k : Z => x k.1) = z, P x) = 0 :=
      le_antisymm hnot (Finset.sum_nonneg fun x _ => hP_nonneg x)
    have hQ0 : (∑ x with (fun k : Z => x k.1) = z, Q x) = 0 := by
      rw [hZ_inv z, hP0]
    have hle : (∑ x with (fun k : B => x k.1) = b ∧ (fun k : Z => x k.1) = z, Q x) ≤
        ∑ x with (fun k : Z => x k.1) = z, Q x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hQ_nonneg x)
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.2
    exact le_antisymm (hle.trans hQ0.le) (Finset.sum_nonneg fun x _ => hQ_nonneg x)
  rw [hrestrict]
  -- Step 4: Apply do-calculus Rule 2 on each supported stratum
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [mem_filter, mem_univ, true_and] at hz
  have hPZ_pos : 0 < ∑ x with (fun k : Z => x k.1) = z, P x := hz
  have hPAZ_pos : 0 < ∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x :=
    hpos z hPZ_pos
  -- Match marginals to typed sums
  have hmZ_Q : marginal (G.mutilateSet A (embedTyped (cfg z))).joint (Z : Set (Fin n))
      (embedTyped (cfg z)) = ∑ x with (fun k : Z => x k.1) = z, P x := by
    rw [hmut_eq z, marginal_eq_sum_typed _ hQzero Z (cfg z), ← hZ_inv z]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_univ, true_and, funext_iff, Subtype.forall]
    constructor <;> intro h k hk <;> rw [h k hk, hcfgZ z ⟨k, hk⟩]
  have hmBZ_Q : marginal (G.mutilateSet A (embedTyped (cfg z))).joint
      ((B ∪ Z : Finset (Fin n)) : Set (Fin n)) (embedTyped (cfg z)) =
        ∑ x with (fun k : B => x k.1) = b ∧ (fun k : Z => x k.1) = z, Q x := by
    rw [hmut_eq z, marginal_eq_sum_typed _ hQzero (B ∪ Z) (cfg z)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, funext_iff, Subtype.forall]
    constructor
    · intro h
      exact ⟨fun k hk => by rw [h k (Or.inl hk), hcfgB z ⟨k, hk⟩],
        fun k hk => by rw [h k (Or.inr hk), hcfgZ z ⟨k, hk⟩]⟩
    · rintro ⟨h1, h2⟩ k (hk | hk)
      · rw [h1 k hk, hcfgB z ⟨k, hk⟩]
      · rw [h2 k hk, hcfgZ z ⟨k, hk⟩]
  have hmAZ_P : marginal G.joint ((A ∪ Z : Finset (Fin n)) : Set (Fin n))
      (embedTyped (cfg z)) =
        ∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x := by
    rw [marginal_eq_sum_typed _ hGzero (A ∪ Z) (cfg z)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, funext_iff, Subtype.forall]
    constructor
    · intro h
      exact ⟨fun k hk => by rw [h k (Or.inl hk), hcfgA z ⟨k, hk⟩],
        fun k hk => by rw [h k (Or.inr hk), hcfgZ z ⟨k, hk⟩]⟩
    · rintro ⟨h1, h2⟩ k (hk | hk)
      · rw [h1 k hk, hcfgA z ⟨k, hk⟩]
      · rw [h2 k hk, hcfgZ z ⟨k, hk⟩]
  have hmBAZ_P : marginal G.joint ((B ∪ A ∪ Z : Finset (Fin n)) : Set (Fin n))
      (embedTyped (cfg z)) =
        ∑ x with (fun k : A => x k.1) = a ∧ (fun k : B => x k.1) = b ∧
            (fun k : Z => x k.1) = z, P x := by
    rw [marginal_eq_sum_typed _ hGzero (B ∪ A ∪ Z) (cfg z)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, funext_iff, Subtype.forall]
    constructor
    · intro h
      exact ⟨fun k hk => by rw [h k (Or.inl (Or.inr hk)), hcfgA z ⟨k, hk⟩],
        fun k hk => by rw [h k (Or.inl (Or.inl hk)), hcfgB z ⟨k, hk⟩],
        fun k hk => by rw [h k (Or.inr hk), hcfgZ z ⟨k, hk⟩]⟩
    · rintro ⟨h1, h2, h3⟩ k ((hk | hk) | hk)
      · rw [h2 k hk, hcfgB z ⟨k, hk⟩]
      · rw [h1 k hk, hcfgA z ⟨k, hk⟩]
      · rw [h3 k hk, hcfgZ z ⟨k, hk⟩]
  have hrule2 := G.doCalculus_rule2 (X := ∅) (Y := B) (Z := A) (W := Z) (embedTyped (cfg z))
    (Finset.disjoint_empty_left B) (Finset.disjoint_empty_left A) (Finset.disjoint_empty_left Z)
    hAB.symm hBZ hAZ
    (dSeparated_cutOut_of_backdoor G hAB (embedTyped (cfg z)) hbackdoor)
    (by rw [Finset.empty_union, hmZ_Q]; exact hPZ_pos.ne')
    (by rw [G.joint_mutilateSet_empty, hmAZ_P]; exact hPAZ_pos.ne')
  simp only [Finset.empty_union, G.joint_mutilateSet_empty] at hrule2
  rw [hmBZ_Q, hmZ_Q, hmBAZ_P, hmAZ_P] at hrule2
  have hne : (∑ x with (fun k : Z => x k.1) = z, P x) ≠ 0 := hPZ_pos.ne'
  rw [← hrule2]
  field_simp

end WantedExt.Biology.BackdoorAdjustmentWanted
