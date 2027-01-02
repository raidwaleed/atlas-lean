/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RandomCluster.BoxFreeEnergyBound
public import PhyslibExt.StatisticalMechanics.RandomCluster.QuadrantPartition
public import PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteVolume
public import PhyslibExt.StatisticalMechanics.RandomCluster.EdgePartitionFunction

/-!
# Van Hove limit of the random-cluster box free energy

For every `d ≥ 1` and `q ≥ 1` the edge-normalized random-cluster free energy on the box
`[-n, n]^d` converges as `n → ∞`.

## i. Overview

Let `fkc_u d s q n = -log Z^E_n` with `Z^E_n = ecz_fkZEdge (boxGraph d n) (fsc_logistic s) q`
the partition function over configurations closed off the box edges, and
`fkc_f = fkc_u / |E_n|` its per-edge value. Let `d ≥ 1` and `q ≥ 1`. Packing `T^d` copies of the
box of side `2m + 1` into the box of side `2n + 1` gives the van Hove subadditivity bound
(`fkc_box_vanHove_subadd`, `fkc_perEdge_vanHove`). The values `fkc_f d s q n` with `n ≥ 1` lie in a
closed interval independent of `n`, so by compactness some subsequence converges; the van Hove
bound then squeezes the full sequence to the same limit, and `fkc_f d s q n` converges
(`fkc_perEdgeDensityConverges`), in particular along the dyadic sides `agl_K j`
(`fkc_dyadic_f_tendsto`). Each closed edge costs at most `-log (1 - p)`, which bounds the boundary
terms.

Splitting a box into `2^d` subboxes plus a boundary layer also gives a doubling bound with a
summable error (`fkc_box_neglog_doubling`, `fkc_additiveDoublingBound`), and the van Hove bound
gives a lower bound for `fkc_f d s q n`, `n ≥ 1`, in terms of the dyadic limit (`fkc_f_lower`);
the convergence proof uses neither.

This generalizes the `q = 2` statements of `EdgeConfigZ` (`ecz_box_neglog_doubling`,
`ecz_box_vanHove_subadd`, `ecz_perEdgeDensityConverges`, ...) to all `q ≥ 1`; at `q = 2`,
`fkc_u` is `ecz_u` (`fkc_u_q2`).

## ii. Key results

- `StatMech.Walls.fkc_u`, `StatMech.Walls.fkc_f` : the box free energy and its per-edge value.
- `StatMech.Walls.fkc_box_vanHove_subadd` : the van Hove subadditivity bound.
- `StatMech.Walls.fkc_dyadic_f_tendsto` : convergence along dyadic sides.
- `StatMech.Walls.fkc_perEdgeDensityConverges` : convergence of the per-edge free energy.

## iii. Table of contents

- A. The box free energy
- B. Doubling and van Hove bounds
- C. Convergence along dyadic sides
- D. Convergence of the full sequence

## iv. References

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin (1969), Chapter 2.
- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Chapter 4.

-/

@[expose] public section

open scoped BigOperators
open SimpleGraph Filter Topology Set

set_option linter.unusedSectionVars false

namespace StatMech.Walls

open StatMech StatMech.FK StatMech.Lattice

/-!

## A. The box free energy

-/

/-- The box free energy `-log Z^E` of the random-cluster model on `[-n, n]^d` at edge parameter
`fsc_logistic s`, over configurations closed off the box edges. -/
noncomputable def fkc_u (d : ℕ) (s q : ℝ) (n : ℕ) : ℝ :=
  -Real.log (ecz_fkZEdge (boxGraph d n) (fsc_logistic s) q)

/-- The per-edge box free energy `fkc_u / |E|`. -/
noncomputable def fkc_f (d : ℕ) (s q : ℝ) (n : ℕ) : ℝ :=
  fkc_u d s q n / ((boxGraph d n).edgeFinset.card : ℝ)

lemma fkc_edgeFreeEnergy_eq (d : ℕ) (s q : ℝ) (n : ℕ) :
    fkc_edgeFreeEnergy d s q n = -fkc_f d s q n + Real.log (1 + Real.exp s) := by
  unfold fkc_edgeFreeEnergy fkc_f fkc_u
  rw [neg_div, neg_neg]

@[simp] lemma fkc_u_q2 (d : ℕ) (s : ℝ) (n : ℕ) : fkc_u d s 2 n = ecz_u d s n := rfl

/-!

## B. Doubling and van Hove bounds

-/

/-- For a finite type `ι`, if every `some` term of a real-valued function on `Option ι` equals
`x`, its sum is the `none` term plus `card ι * x`. -/
private lemma fkc_sum_option_const {ι : Type*} [Fintype ι] (f : Option ι → ℝ) (x : ℝ)
    (hf : ∀ a, f (some a) = x) : ∑ τ, f τ = f none + (Fintype.card ι : ℝ) * x := by
  rw [Fintype.sum_option,
    Finset.sum_eq_card_nsmul (s := Finset.univ) (f := fun a => f (some a)) (fun a _ => hf a),
    Finset.card_univ, nsmul_eq_mul]

/-- The cost `-log (1 - p)` of a closed edge is nonnegative at `p = fsc_logistic s`. -/
private lemma fkc_neglog_nonneg (s : ℝ) : 0 ≤ -Real.log (1 - fsc_logistic s) :=
  neg_nonneg.mpr (Real.log_nonpos (by linarith [fsc_logistic_lt_one s])
    (by linarith [fsc_logistic_pos s]))

/-- Doubling bound: the free energy of the box of side `2(2K + 1) + 1` is at most `2^d` times that
of side `2K + 1` plus `-log (1 - p)` times the number of boundary edges. -/
lemma fkc_box_neglog_doubling (d K : ℕ) (s q : ℝ) (hq : 1 ≤ q) :
    fkc_u d s q (2 * K + 1) ≤ (2 : ℝ) ^ d * fkc_u d s q K
      + ((2 * d * (qp_Jset d K).card + (2 ^ d + 1) * (2 * d * (qp_Jset d K).card) : ℕ) : ℝ)
          * (-Real.log (1 - fsc_logistic s)) := by
  have hp0 := fsc_logistic_pos s
  have hp1 := fsc_logistic_lt_one s
  have hc0 := fkc_neglog_nonneg s
  obtain ⟨I, hIle, hIbd⟩ := ecz_peel_le (boxGraph d (2 * K + 1)) (qp_boxTag d K)
    (fsc_logistic s) q hp0 hp1 (by linarith) Finset.univ
  have hrest : ecz_uu (qp_restG (boxGraph d (2 * K + 1)) (qp_boxTag d K) Finset.univ)
      (fsc_logistic s) q = fkc_u d s q (2 * K + 1) := by
    rw [ecz_uu, fkc_u, ecz_fkZEdge_iso (qp_restGUnivIso d K) _ q]
  rw [hrest, fkc_sum_option_const _ (fkc_u d s q K) fun t => by
    rw [ecz_uu, fkc_u, ecz_block_fkZEdge]] at hIle
  have hnone := (ecz_neglogZEdge_le_edges (qp_blkG (boxGraph d (2 * K + 1)) (qp_boxTag d K) none)
    hp0 hp1 hq).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (qp_blkNone_edge_le d K)) hc0)
  have hI := hIbd.trans (Finset.sum_le_sum fun τ _ => qp_straddle_card_le_all d K τ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at hI hIle
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hI) hc0
  unfold ecz_uu at hIle
  push_cast at *
  linarith

/-- Van Hove subadditivity: packing `T^d` copies of the side-`(2m + 1)` box into the
side-`(2n + 1)` box, the free energy is at most `T^d fkc_u m` plus `-log (1 - p)` per remaining
edge. -/
lemma fkc_box_vanHove_subadd (d m n : ℕ) (s q : ℝ) (hq : 1 ≤ q) :
    fkc_u d s q n ≤ ((ecz_T m n) ^ d : ℝ) * fkc_u d s q m
      + (((boxGraph d n).edgeFinset.card : ℝ)
          - ((ecz_T m n) ^ d : ℝ) * ((boxGraph d m).edgeFinset.card : ℝ))
          * (-Real.log (1 - fsc_logistic s)) := by
  classical
  have hp0 := fsc_logistic_pos s
  have hp1 := fsc_logistic_lt_one s
  have hsub := ecz_multiblock_subadd (boxGraph d n) (ecz_vanHoveTag m n) (fsc_logistic s) q
    hp0 hp1 (by linarith) Finset.univ
  have hrest : ecz_uu (qp_restG (boxGraph d n) (ecz_vanHoveTag m n) Finset.univ)
      (fsc_logistic s) q = fkc_u d s q n := by
    rw [ecz_uu, fkc_u, ecz_fkZEdge_iso (ecz_restUnivIso m n) _ q]
  rw [hrest, (ecz_restUnivIso m n).card_edgeFinset_eq,
    fkc_sum_option_const _ (fkc_u d s q m) fun a => by
      rw [ecz_uu, fkc_u, ecz_cellBlock_fkZEdge m n a],
    fkc_sum_option_const _ ((boxGraph d m).edgeFinset.card : ℝ) fun a => by
      rw [ecz_cellBlock_edge_card m n a], ecz_cell_card] at hsub
  have hnone := ecz_neglogZEdge_le_edges (qp_blkG (boxGraph d n) (ecz_vanHoveTag m n) none)
    hp0 hp1 hq
  unfold ecz_uu at hsub
  push_cast at hsub
  linarith

lemma fkc_perEdge_vanHove (d m n : ℕ) (s q : ℝ) (hq : 1 ≤ q)
    (hEn : 0 < (boxGraph d n).edgeFinset.card) (hEm : 0 < (boxGraph d m).edgeFinset.card) :
    fkc_f d s q n
      ≤ (((ecz_T m n) ^ d : ℝ) * ((boxGraph d m).edgeFinset.card : ℝ)
            / ((boxGraph d n).edgeFinset.card : ℝ)) * fkc_f d s q m
        + (1 - ((ecz_T m n) ^ d : ℝ) * ((boxGraph d m).edgeFinset.card : ℝ)
            / ((boxGraph d n).edgeFinset.card : ℝ)) * (-Real.log (1 - fsc_logistic s)) := by
  have hEnR : (0 : ℝ) < ((boxGraph d n).edgeFinset.card : ℝ) := by exact_mod_cast hEn
  have hEmR : (0 : ℝ) < ((boxGraph d m).edgeFinset.card : ℝ) := by exact_mod_cast hEm
  rw [fkc_f, fkc_f, div_le_iff₀ hEnR]
  refine (fkc_box_vanHove_subadd d m n s q hq).trans_eq ?_
  field_simp

/-!

## C. Convergence along dyadic sides

-/

/-- A doubling bound along the dyadic sides `agl_K j` with nonnegative errors `I j` whose
per-edge values are summable. -/
def fkc_AdditiveDoublingBound (d : ℕ) (s q : ℝ) : Prop :=
  ∃ I : ℕ → ℝ,
    (∀ j, 0 ≤ I j)
    ∧ Summable (fun j => I j / agl_E d (agl_K (j + 1)))
    ∧ (∀ j, fkc_u d s q (agl_K (j + 1))
        ≤ (2 : ℝ) ^ d * fkc_u d s q (agl_K j)
          + I j * (-Real.log (1 - fsc_logistic s)))
    ∧ (∀ j, |(2 : ℝ) ^ d * agl_E d (agl_K j) - agl_E d (agl_K (j + 1))| ≤ I j)

/-- The doubling bound holds for all `q ≥ 1`. -/
lemma fkc_additiveDoublingBound (d : ℕ) (hd : 1 ≤ d) (s q : ℝ) (hq : 1 ≤ q) :
    fkc_AdditiveDoublingBound d s q := by
  set N : ℕ → ℝ := fun j => ((2 * d * (qp_Jset d (agl_K j)).card
    + (2 ^ d + 1) * (2 * d * (qp_Jset d (agl_K j)).card) : ℕ) : ℝ) with hN
  set G : ℕ → ℝ := fun j => agl_E d (agl_K (j + 1)) - (2 : ℝ) ^ d * agl_E d (agl_K j)
  have hG : ∀ j, G j = ((boxGraph d (2 * agl_K j + 1)).edgeFinset.card : ℝ)
      - (2 : ℝ) ^ d * (boxGraph d (agl_K j)).edgeFinset.card := fun j => by
    change agl_E d (agl_K (j + 1)) - _ = _
    rw [agl_K_succ, agl_E, agl_E]
  have hNnn : ∀ j, 0 ≤ N j := fun j => Nat.cast_nonneg _
  have hGnn : ∀ j, 0 ≤ G j := fun j => by
    linarith [hG j, qp_edge_le d (agl_K j) hd]
  have hInn : ∀ j, 0 ≤ N j + G j := fun j => add_nonneg (hNnn j) (hGnn j)
  refine ⟨fun j => N j + G j, hInn, qp_summable_ratio d hd _ (fun j => ?_) hInn, fun j => ?_,
    fun j => ?_⟩
  · have hNb : N j ≤ ((2 ^ d + 2) * (2 * d * d) : ℝ) * (4 * (agl_K j : ℝ) + 3) ^ (d - 1) := by
      have hJR : ((qp_Jset d (agl_K j)).card : ℝ)
          ≤ (d : ℝ) * (4 * (agl_K j : ℝ) + 3) ^ (d - 1) := by
        refine (Nat.cast_le.mpr (qp_Jset_card_le d (agl_K j))).trans_eq ?_
        push_cast
        ring
      calc N j = ((2 : ℝ) ^ d + 2) * (2 * d * ((qp_Jset d (agl_K j)).card : ℝ)) := by
            simp only [hN]; push_cast; ring
        _ ≤ ((2 : ℝ) ^ d + 2) * (2 * d * ((d : ℝ) * (4 * (agl_K j : ℝ) + 3) ^ (d - 1))) := by
            gcongr
        _ = _ := by ring
    linarith [hG j, qp_edge_gap_le d (agl_K j) hd]
  · rw [agl_K_succ]
    linarith [fkc_box_neglog_doubling d (agl_K j) s q hq,
      mul_nonneg (hGnn j) (fkc_neglog_nonneg s)]
  · rw [abs_sub_comm, abs_of_nonneg (hGnn j)]
    exact le_add_of_nonneg_left (hNnn j)

/-- For `d ≥ 1`, `q ≥ 1` and `n ≥ 1`, if `K j → ∞` and `fkc_f d s q (K j)` converges to `L`, then
`L` is at most the limit of the van Hove upper bound for the fixed side `2n + 1`. -/
private lemma fkc_limit_le (d : ℕ) (hd : 1 ≤ d) (s q : ℝ) (hq : 1 ≤ q) {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) {n : ℕ} (hn : 1 ≤ n) {L : ℝ}
    (hL : Tendsto (fun j => fkc_f d s q (K j)) atTop (nhds L)) :
    L ≤ (2 * (n : ℝ) / (2 * n + 1)) * fkc_f d s q n
      + (1 - 2 * (n : ℝ) / (2 * n + 1)) * (-Real.log (1 - fsc_logistic s)) := by
  have hr := (ecz_bulkFraction_tendsto hd n hn).comp hK
  refine le_of_tendsto_of_tendsto hL
    ((hr.mul_const _).add ((hr.const_sub 1).mul_const _)) ?_
  filter_upwards [hK.eventually_ge_atTop 1] with j hj
  exact fkc_perEdge_vanHove d n (K j) s q hq (ecz_box_edge_pos d hd hj) (ecz_box_edge_pos d hd hn)

/-- For `d ≥ 1` and `q ≥ 1`, the per-edge free energy `fkc_f d s q n` converges as `n → ∞`. The
values with `n ≥ 1` are bounded, so some subsequence converges, to `L` say. Let `g n` be the limit
of the van Hove upper bound for the fixed side `2n + 1`; then `g n - fkc_f d s q n → 0`. Since
`L ≤ g n` for `n ≥ 1` (`fkc_limit_le`), the values are eventually above any `a < L`. Since `g → L`
along the subsequence, the van Hove bound for one of its sides keeps them eventually below any
`b > L`. -/
private lemma fkc_exists_tendsto (d : ℕ) (hd : 1 ≤ d) (s q : ℝ) (hq : 1 ≤ q) :
    ∃ L : ℝ, Tendsto (fun n => fkc_f d s q n) atTop (nhds L) := by
  set c := -Real.log (1 - fsc_logistic s)
  set B := Real.log 2 + 2 * Real.log q
  have hbd : ∀ n, 1 ≤ n → fkc_f d s q n ∈ Icc (-B) c := by
    intro n hn
    have h := fkc_rq_bdd d n hd hn s q hq
    rw [fkc_edgeFreeEnergy_eq] at h
    refine ⟨by linarith, ?_⟩
    rw [fkc_f, div_le_iff₀ (by exact_mod_cast ecz_box_edge_pos d hd hn), mul_comm]
    exact ecz_neglogZEdge_le_edges _ (fsc_logistic_pos s) (fsc_logistic_lt_one s) hq
  obtain ⟨L, -, φ, hφ, hL⟩ := isCompact_Icc.tendsto_subseq fun n => hbd (n + 1) (by omega)
  have hK : Tendsto (fun j => φ j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
  let g : ℕ → ℝ := fun n =>
    (2 * (n : ℝ) / (2 * n + 1)) * fkc_f d s q n + (1 - 2 * (n : ℝ) / (2 * n + 1)) * c
  have hgf : Tendsto (fun n => g n - fkc_f d s q n) atTop (nhds 0) := by
    have hg : ∀ n, g n - fkc_f d s q n = (c - fkc_f d s q n) / (2 * n + 1) := fun n => by
      simp only [g]
      field_simp
      ring
    refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := c + B)).div_atTop
      ecz_denom_tendsto_atTop) <;> filter_upwards [eventually_ge_atTop 1] with n hn <;> rw [hg]
    · exact div_nonneg (by linarith [(hbd n hn).2]) (by positivity)
    · gcongr
      linarith [(hbd n hn).1]
  have hgK : Tendsto (fun j => g (φ j + 1)) atTop (nhds L) := by
    simpa using (hgf.comp hK).add hL
  refine ⟨L, tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
  · filter_upwards [hgf.eventually_lt_const (sub_pos.mpr ha), eventually_ge_atTop 1] with n h hn
    linarith [fkc_limit_le d hd s q hq hK hn hL]
  · obtain ⟨j, hj⟩ := (hgK.eventually_lt_const hb).exists
    have hr := ecz_bulkFraction_tendsto hd (φ j + 1) (by omega)
    filter_upwards [((hr.mul_const _).add ((hr.const_sub 1).mul_const c)).eventually_lt_const hj,
      eventually_ge_atTop 1] with n h hn
    exact (fkc_perEdge_vanHove d _ n s q hq (ecz_box_edge_pos d hd hn)
      (ecz_box_edge_pos d hd (by omega))).trans_lt h

/-- The per-edge free energy converges along the dyadic sides `agl_K j`. -/
lemma fkc_dyadic_f_tendsto (d : ℕ) (hd : 1 ≤ d) (s q : ℝ) (hq : 1 ≤ q) :
    ∃ L : ℝ, Tendsto (fun j => fkc_f d s q (agl_K j)) atTop (nhds L) :=
  (fkc_exists_tendsto d hd s q hq).imp fun _ h => h.comp agl_K_tendsto_atTop

/-!

## D. Convergence of the full sequence

-/

/-- The per-edge box free energy `fkc_f d s q n` converges as `n → ∞`. -/
def fkc_PerEdgeDensityConverges (d : ℕ) (s q : ℝ) : Prop :=
  ∃ ρ : ℝ, Tendsto (fun n => fkc_f d s q n) atTop (nhds ρ)

lemma fkc_f_lower (d : ℕ) (hd : 1 ≤ d) (s q : ℝ) (hq : 1 ≤ q)
    (n : ℕ) (hn : 1 ≤ n) (L : ℝ)
    (hL : Tendsto (fun j => fkc_f d s q (agl_K j)) atTop (nhds L)) :
    ((2 * (n : ℝ) + 1) / (2 * n)) * L
        - (-Real.log (1 - fsc_logistic s)) / (2 * n) ≤ fkc_f d s q n := by
  have h := fkc_limit_le d hd s q hq agl_K_tendsto_atTop hn hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 * (n : ℝ) + 1) / (2 * n))
  rw [sub_le_iff_le_add]
  refine h'.trans_eq ?_
  field_simp
  ring

/-- The limit of the van Hove upper bound for a fixed side `2m + 1`. -/
noncomputable def fkc_g (d : ℕ) (s q : ℝ) (m : ℕ) : ℝ :=
  (2 * (m : ℝ) / (2 * m + 1)) * fkc_f d s q m
    + (1 - 2 * (m : ℝ) / (2 * m + 1)) * (-Real.log (1 - fsc_logistic s))

lemma fkc_g_dyadic_tendsto (d : ℕ) (s q L : ℝ)
    (hL : Tendsto (fun j => fkc_f d s q (agl_K j)) atTop (nhds L)) :
    Tendsto (fun j => fkc_g d s q (agl_K j)) atTop (nhds L) := by
  have hR : Tendsto (fun n : ℕ => 2 * (n : ℝ) / (2 * n + 1)) atTop (nhds 1) := by
    simpa using ecz_oddEven_ratio_tendsto.inv₀ one_ne_zero
  have hR' := hR.comp agl_K_tendsto_atTop
  simpa [fkc_g] using
    (hR'.mul hL).add ((hR'.const_sub 1).mul_const (-Real.log (1 - fsc_logistic s)))

lemma fkc_upperSeq_tendsto (d : ℕ) (hd : 1 ≤ d) (s q : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n =>
        (((ecz_T m n) ^ d : ℝ) * ((boxGraph d m).edgeFinset.card : ℝ)
            / ((boxGraph d n).edgeFinset.card : ℝ)) * fkc_f d s q m
        + (1 - ((ecz_T m n) ^ d : ℝ) * ((boxGraph d m).edgeFinset.card : ℝ)
            / ((boxGraph d n).edgeFinset.card : ℝ)) * (-Real.log (1 - fsc_logistic s))) atTop
      (nhds (fkc_g d s q m)) := by
  have hr := ecz_bulkFraction_tendsto (d := d) hd m hm
  rw [fkc_g]
  exact (hr.mul tendsto_const_nhds).add ((tendsto_const_nhds.sub hr).mul tendsto_const_nhds)

/-- **Van Hove limit** of the random-cluster free energy: for `d ≥ 1` and `q ≥ 1`, the per-edge
free energy on the box `[-n, n]^d` converges. See D. Ruelle, *Statistical Mechanics: Rigorous
Results* (1969), and G. Grimmett, *The Random-Cluster Model* (2006), Chapter 4. -/
theorem fkc_perEdgeDensityConverges (d : ℕ) (hd : 1 ≤ d) (s q : ℝ) (hq : 1 ≤ q) :
    fkc_PerEdgeDensityConverges d s q :=
  fkc_exists_tendsto d hd s q hq

end StatMech.Walls
