/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RandomCluster.FKInterfaceSubadd
public import PhyslibExt.StatisticalMechanics.RandomCluster.SuperMultiplicative
public import PhyslibExt.StatisticalMechanics.RandomCluster.FreeEnergyDyadic
public import PhyslibExt.StatisticalMechanics.RandomCluster.BoxTiling
public import PhyslibExt.StatisticalMechanics.RandomCluster.GenuineEdgeCollapse
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.BoxSurfaceVolume

/-!
# Conditional ambient-log limits along the scales `2^{j+1} - 1` by additive gluing

Splitting a vertex set into two parts bounds `-log Z` by the sum over the parts plus an interface
cost. Translating and gluing boxes along `K_j = 2^{j+1} - 1`, with `K_{j+1} = 2 K_j + 1`,
gives doubling bounds. A separate conditional lemma adds boundedness and oscillation hypotheses
to deduce convergence of the ambient tilted log normalizers.

Here `Z` is the ambient normalizer `fkZ`. The convergence specialization assumes bounded
`|agl_ambientNegLogZ / agl_E|` and vanishing oscillation. The ambient non-edge factor makes
this boundedness premise fail on growing boxes in positive dimension; this file does not
establish their thermodynamic limit. The generic convergence lemmas remain applicable to
edge-restricted quantities, whose box convergence is proved in `EdgePartitionFunction`.

## i. Overview

For a graph `K₀` and a predicate `P`, the induced graphs on `{P}` and `{¬P}` glue back to `K₀`
along an interface (`agl_partitionCrossInterface`), so `-log Z_{K₀} ≤ -log Z_{left} - log Z_{right}
+ |interface| · (-log(1 - p))`. Translated copies of boxes have the same partition function.
Along `K_j` the box `Λ_{K_{j+1}}` splits into a translated copy of `Λ_{K_j}` and a remainder, which
gives `agl_AdditiveDoublingBound`. With bounded per-edge values and vanishing oscillation between
`n` and the scale `K_{b(n)}` (`agl_AdditiveBoxFeketeData`), the ambient tilted log normalizers
  converge. `agl_ambientNegLogZ`
and `agl_E` coincide with
`bxt_ambientNegLogZ` and `bxt_E` of `BoxTiling`.

## ii. Key results

- `agl_neglog_partition_le` : the partition bound on `-log Z`.
- `agl_fkZ_translate` : translated blocks have the same partition function.
- `agl_perVolume_converges` : convergence along a subsequence of scales with vanishing oscillation.
- `agl_boxAmbientTiltLogZ_tendsto` : convergence of the box ambient tilted log normalizers.

## iii. Table of contents

- A. Partitioning a graph
- B. Translated blocks
- C. Convergence along a subsequence of scales
- D. Box ambient tilted log normalizers along `K_j`

## iv. References

- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Theorem 4.58.
-/

@[expose] public section

open scoped BigOperators
open SimpleGraph Filter Topology Set MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace StatMech

namespace FK

section Partition

variable {U : Type*} [Fintype U] [DecidableEq U] (K₀ : SimpleGraph U) [DecidableRel K₀.Adj]
  (P : U → Prop) [DecidablePred P]

/-! ## A. Partitioning a graph -/

/-- The graph induced by `K₀` on `{x | P x}`. -/
abbrev agl_left : SimpleGraph {x // P x} := K₀.comap (Subtype.val)

/-- The graph induced by `K₀` on `{x | ¬ P x}`. -/
abbrev agl_right : SimpleGraph {x // ¬ P x} := K₀.comap (Subtype.val)

/-- Classical decidability of adjacency in `agl_left`. -/
noncomputable instance : DecidableRel (agl_left K₀ P).Adj := Classical.decRel _

/-- Classical decidability of adjacency in `agl_right`. -/
noncomputable instance : DecidableRel (agl_right K₀ P).Adj := Classical.decRel _

/-- The identification `{P} ⊕ {¬P} ≃ U`. -/
noncomputable def agl_sumEquiv : ({x // P x} ⊕ {x // ¬ P x}) ≃ U := Equiv.sumCompl P

/-- `K₀` transported to `{P} ⊕ {¬P}`. -/
noncomputable def agl_glueGraph : SimpleGraph ({x // P x} ⊕ {x // ¬ P x}) :=
  K₀.comap (agl_sumEquiv P)

/-- Classical decidability of adjacency in `agl_glueGraph`. -/
noncomputable instance : DecidableRel (agl_glueGraph K₀ P).Adj := Classical.decRel _

@[simp] lemma agl_sumEquiv_inl (a : {x // P x}) :
    agl_sumEquiv P (Sum.inl a) = (a : U) := rfl

@[simp] lemma agl_sumEquiv_inr (b : {x // ¬ P x}) :
    agl_sumEquiv P (Sum.inr b) = (b : U) := rfl

@[simp] lemma agl_glueGraph_adj (u v : {x // P x} ⊕ {x // ¬ P x}) :
    (agl_glueGraph K₀ P).Adj u v ↔ K₀.Adj (agl_sumEquiv P u) (agl_sumEquiv P v) := by
  unfold agl_glueGraph
  rw [comap_adj]

lemma agl_partitionCrossInterface :
    fis_CrossInterface (agl_left K₀ P) (agl_right K₀ P) (agl_glueGraph K₀ P) := by
  refine ⟨?_, fun a b hab => ?_, fun c e hce => ?_⟩
  · rintro (a | c) (b | e) huv <;> simp only [SimpleGraph.sum_adj] at huv <;>
      simpa [agl_left, agl_right, comap_adj] using huv
  · simpa [agl_left, comap_adj] using hab
  · simpa [agl_right, comap_adj] using hce

/-- `K₀` is isomorphic to its transport `agl_glueGraph`. -/
noncomputable def agl_iso : K₀ ≃g agl_glueGraph K₀ P where
  toEquiv := (agl_sumEquiv P).symm
  map_rel_iff' := by
    intro a b
    rw [agl_glueGraph_adj]
    simp only [Equiv.apply_symm_apply]

/-- The number of edges of `K₀` joining `{P}` to `{¬P}`. -/
noncomputable def agl_interfaceCard : ℕ :=
  (fis_interface (agl_left K₀ P) (agl_right K₀ P) (agl_glueGraph K₀ P)).card

lemma agl_fkZ_eq (p q : ℝ) :
    fkZ K₀ p q = fkZ (agl_glueGraph K₀ P) p q :=
  fsm_fkZ_iso K₀ (agl_glueGraph K₀ P) (agl_iso K₀ P) p q

lemma agl_neglog_partition_le {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    -Real.log (fkZ K₀ p q)
      ≤ -Real.log (fkZ (agl_left K₀ P) p q) + -Real.log (fkZ (agl_right K₀ P) p q)
        - (agl_interfaceCard K₀ P : ℝ) * Real.log (1 - p) := by
  rw [agl_fkZ_eq K₀ P p q]
  exact fis_neglog_interface_le (agl_partitionCrossInterface K₀ P) hp hp1 hq

end Partition

open StatMech.Lattice

/-! ## B. Translated blocks -/

lemma agl_nn_translate (d : ℕ) (v x y : Site d) :
    (hypercubicLattice d).Adj (x + v) (y + v) ↔ (hypercubicLattice d).Adj x y := by
  simp only [hypercubicLattice_adj]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [← h] <;>
    refine Finset.sum_congr rfl (fun i _ => ?_) <;> simp [Pi.add_apply]

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Translating vertex embeddings by `v` gives isomorphic induced lattice graphs. -/
noncomputable def agl_transBlockIso (d : ℕ) (v : Site d) (f : V → Site d) (g : W → Site d)
    (φ : V ≃ W) (hfg : ∀ x, g (φ x) = f x + v) :
    (hypercubicLattice d).comap f ≃g (hypercubicLattice d).comap g where
  toEquiv := φ
  map_rel_iff' := by
    intro x y
    simp only [comap_adj, hfg]
    exact agl_nn_translate d v (f x) (f y)

lemma agl_fkZ_translate (d : ℕ) (v : Site d) (f : V → Site d) (g : W → Site d)
    (φ : V ≃ W) (hfg : ∀ x, g (φ x) = f x + v) (p q : ℝ)
    [DecidableRel ((hypercubicLattice d).comap f).Adj]
    [DecidableRel ((hypercubicLattice d).comap g).Adj] :
    fkZ ((hypercubicLattice d).comap f) p q = fkZ ((hypercubicLattice d).comap g) p q :=
  fsm_fkZ_iso _ _ (agl_transBlockIso d v f g φ hfg) p q

/-- A translated copy of `Λ_m` inside `{P}` induces a graph isomorphic to `Λ_m`. -/
noncomputable def agl_leftBlockIso {d : ℕ} (N m : ℕ) (P : boxVerts d N → Prop) [DecidablePred P]
    (v : Site d) (φ : boxVerts d m ≃ {x // P x})
    (hφ : ∀ y : boxVerts d m, ((φ y : boxVerts d N) : Site d) = (y : Site d) + v) :
    boxGraph d m ≃g agl_left (boxGraph d N) P where
  toEquiv := φ
  map_rel_iff' := by
    intro y z
    show (agl_left (boxGraph d N) P).Adj (φ y) (φ z) ↔ (boxGraph d m).Adj y z
    unfold agl_left boxGraph
    simp only [comap_adj]
    rw [hφ y, hφ z]
    exact agl_nn_translate d v (y : Site d) (z : Site d)

lemma agl_left_block_fkZ_eq {d : ℕ} (N m : ℕ) (P : boxVerts d N → Prop) [DecidablePred P]
    (v : Site d) (φ : boxVerts d m ≃ {x // P x})
    (hφ : ∀ y : boxVerts d m, ((φ y : boxVerts d N) : Site d) = (y : Site d) + v) (p q : ℝ) :
    fkZ (agl_left (boxGraph d N) P) p q = fkZ (boxGraph d m) p q :=
  (fsm_fkZ_iso (boxGraph d m) (agl_left (boxGraph d N) P)
    (agl_leftBlockIso N m P v φ hφ) p q).symm

/-- A translated copy of `Λ_m` inside `{¬P}` induces a graph isomorphic to `Λ_m`. -/
noncomputable def agl_rightBlockIso {d : ℕ} (N m : ℕ) (P : boxVerts d N → Prop) [DecidablePred P]
    (v : Site d) (φ : boxVerts d m ≃ {x // ¬ P x})
    (hφ : ∀ y : boxVerts d m, ((φ y : boxVerts d N) : Site d) = (y : Site d) + v) :
    boxGraph d m ≃g agl_right (boxGraph d N) P where
  toEquiv := φ
  map_rel_iff' := by
    intro y z
    show (agl_right (boxGraph d N) P).Adj (φ y) (φ z) ↔ (boxGraph d m).Adj y z
    unfold agl_right boxGraph
    simp only [comap_adj]
    rw [hφ y, hφ z]
    exact agl_nn_translate d v (y : Site d) (z : Site d)

lemma agl_right_block_fkZ_eq {d : ℕ} (N m : ℕ) (P : boxVerts d N → Prop) [DecidablePred P]
    (v : Site d) (φ : boxVerts d m ≃ {x // ¬ P x})
    (hφ : ∀ y : boxVerts d m, ((φ y : boxVerts d N) : Site d) = (y : Site d) + v) (p q : ℝ) :
    fkZ (agl_right (boxGraph d N) P) p q = fkZ (boxGraph d m) p q :=
  (fsm_fkZ_iso (boxGraph d m) (agl_right (boxGraph d N) P)
    (agl_rightBlockIso N m P v φ hφ) p q).symm

/-! ## C. Convergence along a subsequence of scales -/

lemma agl_full_from_subseq (g : ℕ → ℝ) (K : ℕ → ℕ) (L : ℝ)
    (hsub : Tendsto (fun j => g (K j)) atTop (𝓝 L))
    (bj : ℕ → ℕ) (hbj : Tendsto bj atTop atTop)
    (osc : ℕ → ℝ) (hosc : Tendsto osc atTop (𝓝 0))
    (hsand : ∀ n, |g n - g (K (bj n))| ≤ osc (bj n)) :
    Tendsto g atTop (𝓝 L) :=
  (hsub.comp hbj).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => (_root_.dist_comm _ _).trans_le (hsand n)) (hosc.comp hbj))

lemma agl_perVolume_converges (g : ℕ → ℝ) (K : ℕ → ℕ) (δ osc : ℕ → ℝ) (bj : ℕ → ℕ)
    (hδ : ∀ j, 0 ≤ δ j) (hsum : Summable δ)
    (hmono : ∀ j, g (K j) - δ j ≤ g (K (j + 1)))
    (hbdd : BddAbove (Set.range fun j => g (K j)))
    (hbj : Tendsto bj atTop atTop)
    (hosc : Tendsto osc atTop (𝓝 0))
    (hsand : ∀ n, |g n - g (K (bj n))| ≤ osc (bj n)) :
    ∃ L, Tendsto g atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := bpv_almost_mono_converges (fun j => g (K j)) δ hδ hsum hmono hbdd
  exact ⟨L, agl_full_from_subseq g K L hL bj hbj osc hosc hsand⟩

/-- The scales `K_j = 2^{j+1} - 1`, with `K_0 = 1` and `K_{j+1} = 2 K_j + 1`. -/
def agl_K (j : ℕ) : ℕ := 2 ^ (j + 1) - 1

@[simp] lemma agl_K_zero : agl_K 0 = 1 := rfl

lemma agl_K_succ (j : ℕ) : agl_K (j + 1) = 2 * agl_K j + 1 := by
  unfold agl_K
  have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (j + 1 + 1) := Nat.one_le_two_pow
  omega

lemma agl_K_pos (j : ℕ) : 1 ≤ agl_K j := by
  unfold agl_K
  have : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma agl_K_tendsto_atTop : Tendsto agl_K atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) tendsto_id
  have := (j + 1).lt_two_pow_self
  dsimp only [agl_K, id]
  omega

variable (d : ℕ)

/-! ## D. Box ambient tilted log normalizers along `K_j` -/

/-- The negative log ambient normalizer of `Λ_n`; the same as `bxt_ambientNegLogZ`. -/
noncomputable def agl_ambientNegLogZ (t : ℝ) (n : ℕ) : ℝ :=
  -Real.log (fkZ (boxGraph d n) (fsc_logistic t) 2)

/-- The number of edges of `Λ_n`; the same as `bxt_E`. -/
noncomputable def agl_E (n : ℕ) : ℝ := ((boxGraph d n).edgeFinset.card : ℝ)

lemma agl_ambientTiltLogZ_eq (t : ℝ) (n : ℕ) :
    ivp2_ambientTiltLogZ (boxGraph d n) 2 t
      = -(agl_ambientNegLogZ d t n / agl_E d n) + Real.log (1 + Real.exp t) := by
  unfold ivp2_ambientTiltLogZ agl_ambientNegLogZ agl_E
  ring

/-- Doubling bound along the scales `K_j`: `u(K_{j+1}) ≤ 2^d u(K_j) + I_j (-log(1 - p))` with
`|2^d E(K_j) - E(K_{j+1})| ≤ I_j` and `∑_j I_j / E(K_{j+1}) < ∞`.
-/
def agl_AdditiveDoublingBound (t : ℝ) : Prop :=
  ∃ (I : ℕ → ℝ),
    (∀ j, 0 ≤ I j)
    ∧ Summable (fun j => I j / agl_E d (agl_K (j + 1)))
    ∧ (∀ j, agl_ambientNegLogZ d t (agl_K (j + 1))
        ≤ (2 : ℝ) ^ d * agl_ambientNegLogZ d t (agl_K j) + I j * (-Real.log (1 - fsc_logistic t)))
    ∧ (∀ j, |(2 : ℝ) ^ d * agl_E d (agl_K j) - agl_E d (agl_K (j + 1))| ≤ I j)

lemma agl_boxAmbientTiltLogZ_tendsto (t : ℝ)
    (hbox : ∀ j, 0 < (boxGraph d (agl_K j)).edgeFinset.card)
    (hdoubling : agl_AdditiveDoublingBound d t)
    (hbdd : ∃ M : ℝ, ∀ j, |agl_ambientNegLogZ d t (agl_K j) / agl_E d (agl_K j)| ≤ M)
    (bj : ℕ → ℕ) (hbj : Tendsto bj atTop atTop)
    (osc : ℕ → ℝ) (hosc : Tendsto osc atTop (𝓝 0))
    (hsand : ∀ n, |ivp2_ambientTiltLogZ (boxGraph d n) 2 t
        - ivp2_ambientTiltLogZ (boxGraph d (agl_K (bj n))) 2 t| ≤ osc (bj n)) :
    ∃ L : ℝ, Tendsto (fun n => ivp2_ambientTiltLogZ (boxGraph d n) 2 t) atTop (𝓝 L) := by
  classical
  obtain ⟨I, hInn, hIsum, hudbl, hEdge⟩ := hdoubling
  obtain ⟨M, hM⟩ := hbdd
  set c : ℝ := -Real.log (1 - fsc_logistic t) with hc
  have hp1 : fsc_logistic t < 1 := fsc_logistic_lt_one t
  have hp0 : (0 : ℝ) < fsc_logistic t := fsc_logistic_pos t
  have hc0 : 0 ≤ c := by
    rw [hc, neg_nonneg]; exact Real.log_nonpos (by linarith) (by linarith)
  have hEpos : ∀ j, 0 < agl_E d (agl_K j) := fun j => by
    unfold agl_E; exact_mod_cast hbox j
  have hMc0 : 0 ≤ M + c := add_nonneg ((abs_nonneg _).trans (hM 0)) hc0
  have hIE0 : ∀ j, 0 ≤ I j / agl_E d (agl_K (j + 1)) := fun j =>
    div_nonneg (hInn j) (hEpos (j + 1)).le
  refine agl_perVolume_converges (fun n => ivp2_ambientTiltLogZ (boxGraph d n) 2 t) agl_K
    (fun j => (M + c) * (I j / agl_E d (agl_K (j + 1)))) osc bj
    (fun j => mul_nonneg hMc0 (hIE0 j)) (hIsum.mul_left (M + c)) (fun j => ?_)
    ⟨M + Real.log (1 + Real.exp t), ?_⟩ hbj hosc hsand
  · rw [agl_ambientTiltLogZ_eq d t (agl_K j), agl_ambientTiltLogZ_eq d t (agl_K (j + 1))]
    have hstep := bxt_perVolume_doubling_step (hEpos j) (hEpos (j + 1)) (hudbl j) (hEdge j)
    have habs := hM j
    rw [abs_div, abs_of_pos (hEpos j)] at habs
    linarith [mul_le_mul_of_nonneg_right (add_le_add_left habs c) (hIE0 j)]
  · rintro x ⟨j, rfl⟩
    dsimp only
    rw [agl_ambientTiltLogZ_eq d t (agl_K j)]
    linarith [(abs_le.mp (hM j)).1]

lemma agl_doublingStep_of_partition (t : ℝ) (K : ℕ) (P : boxVerts d (2 * K + 1) → Prop)
    [DecidablePred P] (v : Site d) (φ : boxVerts d K ≃ {x // P x})
    (hφ : ∀ y : boxVerts d K, ((φ y : boxVerts d (2 * K + 1)) : Site d) = (y : Site d) + v)
    (IR : ℝ)
    (hRight : -Real.log (fkZ (agl_right (boxGraph d (2 * K + 1)) P) (fsc_logistic t) 2)
        ≤ ((2 : ℝ) ^ d - 1) * agl_ambientNegLogZ d t K + IR * (-Real.log (1 - fsc_logistic t))) :
    agl_ambientNegLogZ d t (2 * K + 1)
      ≤ (2 : ℝ) ^ d * agl_ambientNegLogZ d t K
        + ((agl_interfaceCard (boxGraph d (2 * K + 1)) P : ℝ) + IR)
            * (-Real.log (1 - fsc_logistic t)) := by
  set p := fsc_logistic t with hp
  have hp0 : (0 : ℝ) < p := fsc_logistic_pos t
  have hp1 : p < 1 := fsc_logistic_lt_one t
  have hpart := agl_neglog_partition_le (boxGraph d (2 * K + 1)) P hp0 hp1
      (by norm_num : (0 : ℝ) < 2)
  have hleft : fkZ (agl_left (boxGraph d (2 * K + 1)) P) p 2 = fkZ (boxGraph d K) p 2 :=
    agl_left_block_fkZ_eq (2 * K + 1) K P v φ hφ p 2
  have hleftu : -Real.log (fkZ (agl_left (boxGraph d (2 * K + 1)) P) p 2) = agl_ambientNegLogZ d t K
    := by
    rw [hleft]; rfl
  rw [hleftu] at hpart
  unfold agl_ambientNegLogZ at *
  nlinarith [hpart, hRight]

lemma agl_rightBlock_recursion_satisfiable (t : ℝ) (K : ℕ) (P : boxVerts d (2 * K + 1) → Prop)
    [DecidablePred P] :
    ∃ IR : ℝ, 0 ≤ IR ∧
      -Real.log (fkZ (agl_right (boxGraph d (2 * K + 1)) P) (fsc_logistic t) 2)
        ≤ ((2 : ℝ) ^ d - 1) * agl_ambientNegLogZ d t K + IR * (-Real.log (1 - fsc_logistic t)) := by
  have hclog : 0 < -Real.log (1 - fsc_logistic t) :=
    neg_pos.2 (Real.log_neg (sub_pos.2 (fsc_logistic_lt_one t)) (by linarith [fsc_logistic_pos t]))
  refine ⟨max 0 ((-Real.log (fkZ (agl_right (boxGraph d (2 * K + 1)) P) (fsc_logistic t) 2) -
    ((2 : ℝ) ^ d - 1) * agl_ambientNegLogZ d t K) / (-Real.log (1 - fsc_logistic t))),
    le_max_left _ _, ?_⟩
  rw [← sub_le_iff_le_add']
  exact (div_le_iff₀ hclog).1 (le_max_right _ _)

/-- The doubling bound along `K_j`, a uniform bound on the ambient per-edge values
`agl_ambientNegLogZ / agl_E` at those scales, and vanishing oscillation of `ivp2_ambientTiltLogZ`
between `Λ_n` and `Λ_{K_{b(n)}}`. These are assumptions, not a box-convergence result. -/
def agl_AdditiveBoxFeketeData (t : ℝ) : Prop :=
  agl_AdditiveDoublingBound d t
    ∧ (∃ M : ℝ, ∀ j, |agl_ambientNegLogZ d t (agl_K j) / agl_E d (agl_K j)| ≤ M)
    ∧ (∃ (bj : ℕ → ℕ) (osc : ℕ → ℝ), Tendsto bj atTop atTop ∧ Tendsto osc atTop (𝓝 0)
        ∧ (∀ n, |ivp2_ambientTiltLogZ (boxGraph d n) 2 t
            - ivp2_ambientTiltLogZ (boxGraph d (agl_K (bj n))) 2 t| ≤ osc (bj n)))

lemma agl_additiveDoublingBound_satisfiable (d : ℕ) (hd : 1 ≤ d) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (u E : ℕ → ℝ),
      (∃ (I : ℕ → ℝ),
        (∀ j, 0 ≤ I j)
        ∧ Summable (fun j => I j / E (agl_K (j + 1)))
        ∧ (∀ j, u (agl_K (j + 1)) ≤ (2 : ℝ) ^ d * u (agl_K j) + I j * c)
        ∧ (∀ j, |(2 : ℝ) ^ d * E (agl_K j) - E (agl_K (j + 1))| ≤ I j)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hK (j : ℕ) : (agl_K (j + 1) : ℝ) = 2 * agl_K j + 1 := by exact_mod_cast agl_K_succ j
  have hKpos (j : ℕ) : (0 : ℝ) < agl_K j := by exact_mod_cast agl_K_pos j
  refine ⟨fun _ => 0, fun n => (n : ℝ) ^ (e + 1),
    fun j => |(2 : ℝ) ^ (e + 1) * (agl_K j : ℝ) ^ (e + 1) - (agl_K (j + 1) : ℝ) ^ (e + 1)|,
    fun j => abs_nonneg _, ?_, fun j => by simpa using mul_nonneg (abs_nonneg _) hc,
    fun j => le_rfl⟩
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((e + 1 : ℕ) : ℝ))
  have hpos := hKpos j
  have hpos' := hKpos (j + 1)
  -- `K_{j+1} = 2 K_j + 1`, so `K_{j+1}^{e+1} - (2 K_j)^{e+1} ≤ (e + 1) K_{j+1}^e`
  have h1 := boxSV_pow_sub_pow_le (agl_K (j + 1) : ℝ) (2 * agl_K j) (by positivity)
    (by linarith [hK j]) (e + 1)
  have h2 : (2 * (agl_K j : ℝ)) ^ (e + 1) ≤ (agl_K (j + 1) : ℝ) ^ (e + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith [hK j]) _
  have h3 : (2 : ℝ) ^ j ≤ agl_K (j + 1) := by
    have : 2 ^ j ≤ agl_K (j + 1) := by
      have := Nat.one_le_two_pow (n := j)
      rw [agl_K, pow_succ, pow_succ]
      omega
    exact_mod_cast this
  dsimp only
  rw [← mul_pow, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2), div_le_iff₀ (by positivity)]
  rw [hK j, add_sub_cancel_left, one_mul, ← hK j, Nat.add_sub_cancel] at h1
  refine h1.trans ?_
  calc ((e + 1 : ℕ) : ℝ) * (agl_K (j + 1) : ℝ) ^ e
      ≤ ((e + 1 : ℕ) : ℝ) * (agl_K (j + 1) : ℝ) ^ e * ((2 ^ j)⁻¹ * agl_K (j + 1)) :=
        le_mul_of_one_le_right (by positivity) (by rwa [le_inv_mul_iff₀ (by positivity), mul_one])
    _ = _ := by rw [one_div, inv_pow]; ring

end FK

end StatMech
