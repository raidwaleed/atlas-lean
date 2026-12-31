/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ForestPairSignal
public import Domains.Biology.Phylogenetics.AlignmentMarginals
import all Domains.Biology.Phylogenetics.AlignmentMarginals
import all Domains.Biology.Phylogenetics.FitchReconstructionAccuracy
import all Domains.Biology.Phylogenetics.ForestPairSignal

/-!
**Two marked observations on a fixed gene tree.** Summing a column likelihood over leaf
assignments commutes with pruning when the leaves carry distinct labels. Weighting just two
leaves by a contrast isolates the signal on their connecting path.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2, conditional Jukes–Cantor observations.
-/

public noncomputable section

open Finset Real
open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.PhyloCSF (leafData)
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open Domains.Biology.Phylogenetics.FitchReconstructionAccuracy
open Domains.Biology.Phylogenetics.StochasticFarris (GeneTree)
open MathlibExt.Biology.Phylogenetics.JukesCantor
open Domains.Biology.Phylogenetics.ForestPairSignal
open Domains.Biology.Phylogenetics.MarkedPairProjection (carries)

namespace Domains.Biology.Phylogenetics.MarkedColumn

private abbrev PruningTree (n : ℕ) := Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning.Tree
  (Fin n) (Fin 4) ℝ

private def weighted {n : ℕ} (W : Fin n → Fin 4 → ℝ) (T : PruningTree n) (a : Fin 4)
    (c : Fin n → Fin 4) : ℝ := prune (leafData c) T a * ∏ x ∈ (leafLabels T).toFinset, W x (c x)

private theorem weighted_congr {n : ℕ} (W : Fin n → Fin 4 → ℝ) (T : PruningTree n) (a : Fin 4)
    (c d : Fin n → Fin 4) (h : ∀ x ∈ (leafLabels T).toFinset, c x = d x) :
    weighted W T a c = weighted W T a d := by
  delta weighted
  rw [prune_leafData_congr c d T (fun x hx ↦ h x (Multiset.mem_toFinset.mpr hx)) a]
  congr 1
  exact prod_congr rfl fun x hx ↦ congrArg (W x) (h x hx)

private theorem weighted_sum {n : ℕ} (W : Fin n → Fin 4 → ℝ) (T : PruningTree n)
    (hT : RowSumOne T) (hnd : (leafLabels T).Nodup) (a : Fin 4) :
    (∑ c, weighted W T a c) * (4 : ℝ) ^ (leafLabels T).card =
      (4 : ℝ) ^ n * prune W T a := by
  induction T generalizing a with
  | leaf x =>
    have hterm (c : Fin n → Fin 4) : weighted W (.leaf x) a c =
        W x a * prune (leafData c) (.leaf x) a := by
      by_cases hc : c x = a <;> simp [weighted, prune, leafData, hc]
    have hbase := sum_prune_leafData_mul (.leaf x : PruningTree n) hT hnd a
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hbase
    simp_rw [hterm]
    rw [← mul_sum, mul_assoc, hbase, mul_comm]
    rfl
  | node P L Q R hl hr =>
    rw [leafLabels_node, Multiset.nodup_add] at hnd
    obtain ⟨hndl, hndr, hdis⟩ := hnd
    obtain ⟨_, _, hL, hR⟩ := hT
    have hd : Disjoint (leafLabels L).toFinset (leafLabels R).toFinset := disjoint_left.mpr
      fun {_} hx hy ↦ Multiset.disjoint_left.mp hdis (Multiset.mem_toFinset.mp hx)
        (Multiset.mem_toFinset.mp hy)
    have hpair (b c : Fin 4) : (∑ f, weighted W L b f * weighted W R c f) *
        (4 ^ (leafLabels L).card * 4 ^ (leafLabels R).card) =
        (4 : ℝ) ^ n * (prune W L b * prune W R c) := by
      have hsep := card_mul_sum_mul_of_disjoint hd (weighted W L b) (weighted W R c)
        (weighted_congr W L b) (weighted_congr W R c)
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hsep
      apply mul_left_cancel₀ (by positivity : (4 : ℝ) ^ n ≠ 0)
      calc
        _ = ((∑ f, weighted W L b f) * 4 ^ (leafLabels L).card) *
            ((∑ f, weighted W R c f) * 4 ^ (leafLabels R).card) := by
          linear_combination (4 ^ (leafLabels L).card * 4 ^ (leafLabels R).card) * hsep
        _ = _ := by rw [hl hL hndl, hr hR hndr]; ring
    have hterm (f : Fin n → Fin 4) : weighted W (.node P L Q R) a f = ∑ b, ∑ c,
        P a b * Q a c * (weighted W L b f * weighted W R c f) := by
      simp only [weighted, prune, leafLabels_node, Multiset.toFinset_add, prod_union hd,
        sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      ring
    have hrhs : 4 ^ n * prune W (.node P L Q R) a = ∑ b, ∑ c,
        4 ^ n * (P a b * Q a c * (prune W L b * prune W R c)) := by
      rw [prune, sum_mul_sum]
      simp only [mul_sum]
      exact sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ by ring
    rw [hrhs]
    simp only [hterm, leafLabels_node, Multiset.card_add, pow_add]
    rw [sum_comm]
    simp only [sum_mul]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    calc
      _ = P a b * Q a c * ((∑ f, weighted W L b f * weighted W R c f) *
          (4 ^ (leafLabels L).card * 4 ^ (leafLabels R).card)) := by
        simp only [sum_mul, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [hpair]; ring

/-- **Column marginal by pruning.** For any leaf weights $W_x$ and a gene tree in which
all labels occur once, the sum of the column mass times $\prod_x W_x(c_x)$ is the likelihood
computed with the weights $W_x$ themselves as leaf data, under the same uniform root law.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2; summation of conditional column likelihoods derived here. -/
theorem siteMass_weighted {n : ℕ} (G : GeneTree n) (W : Fin n → Fin 4 → ℝ)
    (hlabels : leafLabels (G.2.toTree (jcRateMatrix 1)) = (univ : Finset (Fin n)).val) :
    (∑ c, G.siteMass c * ∏ x, W x (c x)) =
      ∑ a : Fin 4, 1 / 4 * prune W (G.2.toTree (jcRateMatrix 1)) a := by
  have hobs (c : Fin n → Fin 4) : (fun x ↦ Pi.single (c x) (1 : ℝ)) = leafData c := by
    funext x a
    simp only [Pi.single_apply, leafData]
    split_ifs <;> simp_all
  delta GeneTree.siteMass
  simp only [BranchLengthTree.columnLik, likelihood_eq_sum_prune, hobs, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [mul_assoc, ← mul_sum]
  congr 1
  have hr := weighted_sum W (G.2.toTree (jcRateMatrix 1)) (AlignmentMarginals.jc_rows G.2)
    (hlabels ▸ univ.nodup) a
  have huniv : (univ : Finset (Fin n)).val.toFinset = univ := by ext; simp
  simp only [weighted, hlabels, huniv, card_val, card_univ, Fintype.card_fin] at hr
  apply mul_right_cancel₀ (by positivity : (4 : ℝ) ^ n ≠ 0)
  exact hr.trans (mul_comm _ _)

private def sign (i : Fin 3) (a : Fin 4) : ℝ :=
  ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]] i a

private theorem sign_sq (i : Fin 3) (a : Fin 4) : sign i a * sign i a = 1 := by
  fin_cases i <;> fin_cases a <;> norm_num [sign]

private theorem sign_transition (i : Fin 3) (s : Fin 4) (t : ℝ) :
    (∑ b, jcProb 1 t s b * sign i b) = exp (-4 / 3 * t) * sign i s := by
  delta jcProb
  fin_cases i <;> fin_cases s <;> norm_num [sign, Fin.sum_univ_four] <;> ring_nf

private def weights {n : ℕ} (x y : Fin n) (i : Fin 3) (v : Fin n) (s : Fin 4) : ℝ :=
  (if v = x then sign i s else 1) * (if v = y then sign i s else 1)

private theorem weighted_obs {n : ℕ} (x y : Fin n) (i : Fin 3) (c : Fin n → Fin 4) :
    (∏ v, weights x y i v (c v)) = sign i (c x) * sign i (c y) := by
  delta weights
  rw [prod_mul_distrib]
  simp

private theorem at_leaf {n : ℕ} {v x : Fin n} : carries x (0, BranchLengthTree.leaf v) ↔ x = v := by
  delta carries
  simp [BranchLengthTree.toTree, FitchReconstructionAccuracy.leafLabels_leaf]

open scoped Classical in
private def mode {n : ℕ} (x y : Fin n) (T : BranchLengthTree (Fin n)) (i : Fin 3) (s : Fin 4) : ℝ :=
  if carries x (0, T) ↔ carries y (0, T) then 1 else sign i s

private theorem weighted_child {n : ℕ} (x y : Fin n) (T : BranchLengthTree (Fin n)) (i : Fin 3)
    (t : ℝ) (s : Fin 4)
    (h : ∀ a, prune (weights x y i) (T.toTree (jcRateMatrix 1)) a =
      exp (-4 / 3 * inside x y T) * mode x y T i a) :
    (∑ a, ProbabilityTheory.ctmcTransition (jcRateMatrix 1) t s a *
      prune (weights x y i) (T.toTree (jcRateMatrix 1)) a) =
      exp (-4 / 3 * (t * flag x y T + inside x y T)) * mode x y T i s := by
  classical
  have hfun (a : Fin 4) : ProbabilityTheory.ctmcTransition (jcRateMatrix 1) t s a =
      jcProb 1 t s a := (jcProb_eq_exp 1 t s a).symm
  simp_rw [hfun, h, mul_left_comm (jcProb 1 t s _) (exp _), ← mul_sum]
  rw [flag_eq]
  by_cases hodd : carries x (0, T) ↔ carries y (0, T)
  · simp [mode, hodd, sum_jcProb]
  · simp only [mode, ite_eq_right hodd, sign_transition, mul_one, mul_add, exp_add]
    ring

private theorem weighted_prune {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (i : Fin 3)
    (T : BranchLengthTree (Fin n)) (hnd : (leafLabels (T.toTree (jcRateMatrix 1))).Nodup)
    (s : Fin 4) : prune (weights x y i) (T.toTree (jcRateMatrix 1)) s =
      exp (-4 / 3 * inside x y T) * mode x y T i s := by
  classical
  induction T generalizing s with
  | leaf v =>
    rw [inside_leaf]
    simp only [BranchLengthTree.toTree, prune, mul_zero, exp_zero, one_mul, mode,
      at_leaf, weights]
    by_cases hx : v = x <;> by_cases hy : v = y <;> simp_all [eq_comm]
  | node u L v R hl hr =>
    have hlab : leafLabels ((BranchLengthTree.node u L v R).toTree (jcRateMatrix 1)) =
        leafLabels (L.toTree (jcRateMatrix 1)) + leafLabels (R.toTree (jcRateMatrix 1)) :=
      leafLabels_node _ _ _ _
    rw [hlab, Multiset.nodup_add] at hnd
    obtain ⟨hL, hR, hdis⟩ := hnd
    have hd (a : Fin n) : carries a (0, L) → ¬ carries a (0, R) :=
      fun h₁ h₂ ↦ Multiset.disjoint_left.mp hdis h₁ h₂
    have hc (a : Fin n) : carries a (0, BranchLengthTree.node u L v R) ↔
        carries a (0, L) ∨ carries a (0, R) := by delta carries; rw [hlab, Multiset.mem_add]
    rw [inside_node]
    simp only [BranchLengthTree.toTree, prune, weighted_child x y L i u s (hl hL),
      weighted_child x y R i v s (hr hR), mul_add, exp_add]
    have hbits : mode x y L i s * mode x y R i s = mode x y (.node u L v R) i s := by
      have hx := hd x
      have hy := hd y
      delta mode
      simp only [hc]
      by_cases xL : carries x (0, L) <;> by_cases xR : carries x (0, R) <;>
        by_cases yL : carries y (0, L) <;> by_cases yR : carries y (0, R) <;> simp_all [sign_sq]
    rw [← hbits]
    ring

private theorem site_contrast {n : ℕ} (G : GeneTree n) (x y : Fin n) (hxy : x ≠ y)
    (hlabels : leafLabels (G.2.toTree (jcRateMatrix 1)) = (univ : Finset (Fin n)).val)
    (i : Fin 3) : (∑ c, G.siteMass c * (sign i (c x) * sign i (c y))) =
      exp (-4 / 3 * pathLength x y [G]) := by
  have h := siteMass_weighted G (weights x y i) hlabels
  simp_rw [weighted_obs, weighted_prune hxy i G.2 (hlabels ▸ univ.nodup)] at h
  have hi (a : Fin n) : carries a (0, G.2) := by delta carries; simp [hlabels]
  simpa [singleton_path, flag_eq, mode, hi] using h

private theorem mismatch_signs (a b : Fin 4) : (if a ≠ b then 1 else 0 : ℝ) =
    3 / 4 - (∑ i : Fin 3, sign i a * sign i b) / 4 := by
  fin_cases a <;> fin_cases b <;> norm_num [sign, Fin.sum_univ_three]

/-- **Mismatch marginalized from the actual column likelihood.** For a fixed gene tree
with every label occurring once and distinct leaves $x,y$, summing over all four-state
columns gives $\tfrac34(1-e^{-4D_{xy}/3})$, with $D_{xy}$ the accumulated path between
the marked leaves. No independent pairwise observation law is assumed.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2, pairwise Jukes–Cantor model conditional on the gene tree. -/
theorem siteMass_pair_mismatch {n : ℕ} (G : GeneTree n) {x y : Fin n} (hxy : x ≠ y)
    (hlabels : leafLabels (G.2.toTree (jcRateMatrix 1)) = (univ : Finset (Fin n)).val) :
    (∑ c, G.siteMass c * (if c x ≠ c y then 1 else 0)) =
      3 / 4 * (1 - exp (-4 / 3 * pathLength x y [G])) := by
  simp_rw [mismatch_signs, mul_sub, ← mul_div_assoc, mul_sum]
  rw [sum_sub_distrib, ← sum_div, ← sum_mul, AlignmentMarginals.siteMass_sum G hlabels,
    ← sum_div, sum_comm]
  simp only [site_contrast G x y hxy hlabels, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Domains.Biology.Phylogenetics.MarkedColumn
