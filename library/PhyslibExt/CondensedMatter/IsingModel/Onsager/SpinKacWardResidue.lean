/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.KWSpinFourier
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusSpinSectors

/-!

# From the spin Kac-Ward identities to Onsager's formula

If each signed sector sum squares to its sector determinant, the even-subgraph sums of the torus
have the growth rate of Onsager's integral.

## i. Overview

The spin Kac-Ward identities state that on every torus `spin_{ab}(tanh β)² = det_{ab}(β)` for the
four spin structures. Off the critical point all four sector determinants are positive and
`log det_{ab} / (2L²)` converges to `ons_freeEnergyIntegral β - 2 log cosh β`. Since
`2 X_L ≤ ∑ |spin_{ab}| ≤ 4 X_L`, the same limit holds for `log X_L / L²`, which is
`ons_KacWardResidue β`. At `β = 0` the identities hold trivially.

## ii. Key results

- `ons_spinKacWardIdentities` : the four spin Kac-Ward identities on all tori
- `ons_spinKacWardMatrixIdentities` : the same in terms of twisted Kac-Ward determinants
- `ons_KacWardResidue_of_spinKacWard` : the identities imply convergence of `log X_L / L²`

## iii. Table of contents

- A. The spin Kac-Ward identities
- B. Growth of the even-subgraph sums

## iv. References

- M. Kac and J. C. Ward, *A combinatorial solution of the two-dimensional Ising model*, Phys. Rev.
  88 (1952) 1332-1337
- N. P. Dolbilin, Yu. M. Zinov'ev, A. S. Mishchenko, M. A. Shtan'ko and M. I. Shtogrin, *Homological
  properties of two-dimensional coverings of lattices on surfaces*, Funct. Anal. Appl. 30 (1996)
  163-173
- D. Cimasoni, *A generalized Kac-Ward formula*, J. Stat. Mech. (2010) P07023

-/

@[expose] public section

namespace StatMech.Onsager

open StatMech.Ising

/-! ## A. The spin Kac-Ward identities -/

/-- The spin Kac-Ward identities at inverse temperature `β`: on every `L × L` torus with `L > 2`,
each signed sector sum at `tanh β` squares to the corresponding sector determinant. -/
def ons_spinKacWardIdentities (beta : ℝ) : Prop :=
  ∀ (L : ℕ) (hL : 2 < L),
    letI : Fact (2 < L) := ⟨hL⟩
    ons_spin11 L (Real.tanh beta) ^ 2 = ons_spinDet L beta 0 0 ∧
    ons_spin01 L (Real.tanh beta) ^ 2 = ons_spinDet L beta 1 0 ∧
    ons_spin10 L (Real.tanh beta) ^ 2 = ons_spinDet L beta 0 1 ∧
    ons_spin00 L (Real.tanh beta) ^ 2 = ons_spinDet L beta 1 1

/-- The spin Kac-Ward identities written with the twisted Kac-Ward determinants `det (1 - Λ_{ab})`
at `x = tanh β`. -/
def ons_spinKacWardMatrixIdentities (beta : ℝ) : Prop :=
  ∀ (L : ℕ) (hL : 2 < L),
    letI : Fact (2 < L) := ⟨hL⟩
    ((ons_spin11 L (Real.tanh beta) : ℂ) ^ 2 =
      (1 - ons_KWmatPhase L (Real.tanh beta : ℂ) ons_turnRoot
        (ons_spinPhase L 0) (ons_spinPhase L 0)).det) ∧
    ((ons_spin01 L (Real.tanh beta) : ℂ) ^ 2 =
      (1 - ons_KWmatPhase L (Real.tanh beta : ℂ) ons_turnRoot
        (ons_spinPhase L 1) (ons_spinPhase L 0)).det) ∧
    ((ons_spin10 L (Real.tanh beta) : ℂ) ^ 2 =
      (1 - ons_KWmatPhase L (Real.tanh beta : ℂ) ons_turnRoot
        (ons_spinPhase L 0) (ons_spinPhase L 1)).det) ∧
    ((ons_spin00 L (Real.tanh beta) : ℂ) ^ 2 =
      (1 - ons_KWmatPhase L (Real.tanh beta : ℂ) ons_turnRoot
        (ons_spinPhase L 1) (ons_spinPhase L 1)).det)

lemma ons_spinKacWardIdentities_of_matrix (beta : ℝ)
    (h : ons_spinKacWardMatrixIdentities beta) :
    ons_spinKacWardIdentities beta := by
  intro L hL
  let : Fact (2 < L) := ⟨hL⟩
  have : NeZero L := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  rcases h L hL with ⟨h11, h01, h10, h00⟩
  rw [ons_KWmatPhase_det_eq_spinDet] at h11 h01 h10 h00
  constructor
  · exact_mod_cast h11
  constructor
  · exact_mod_cast h01
  constructor
  · exact_mod_cast h10
  · exact_mod_cast h00

lemma ons_spinKacWardMatrixIdentities_zero :
    ons_spinKacWardMatrixIdentities 0 := by
  intro L hL
  let : Fact (2 < L) := ⟨hL⟩
  have hmat (a b : Fin 2) : ons_KWmatPhase L (0 : ℂ) ons_turnRoot
      (ons_spinPhase L a) (ons_spinPhase L b) = 0 := by
    ext p q
    simp [ons_KWmatPhase, ons_KWmat]
  simp [hmat, ons_spin00, ons_spin10, ons_spin01, ons_spin11, ons_sector00, ons_sector10,
    ons_sector01, ons_sector11, ons_sectorWeight_zero]

/-! ## B. Growth of the even-subgraph sums -/

private lemma log_abs_of_sq_eq {p d : ℝ} (h : p ^ 2 = d) :
    Real.log |p| = Real.log d / 2 := by
  calc
    Real.log |p| = Real.log (|p| ^ 2) / 2 := by
      rw [Real.log_pow]
      norm_num
    _ = Real.log d / 2 := by rw [sq_abs, h]

private lemma spin_abs_pos_of_sq_eq {p d : ℝ} (hd : 0 < d) (h : p ^ 2 = d) :
    0 < |p| := by
  apply abs_pos.mpr
  intro hp
  have hd0 : d = 0 := by rw [← h, hp]; norm_num
  exact hd.ne' hd0

/-- For a real sequence `f` defined at natural sizes `L > 2`, its logarithmic density is
`log |f L| / L²` there and zero for `L ≤ 2`. -/
private noncomputable def spinDensity (f : ∀ (L : ℕ) [Fact (2 < L)], ℝ) (L : ℕ) : ℝ :=
  if hL : 2 < L then
    letI : Fact (2 < L) := ⟨hL⟩
    Real.log |f L| / (L : ℝ) ^ 2
  else 0

private lemma tendsto_spinDensity {beta : ℝ} (hbeta : 0 ≤ beta) (hcrit : beta ≠ ons_betaC)
    (f : ∀ (L : ℕ) [Fact (2 < L)], ℝ) (a b : Fin 2)
    (hf : ∀ (L : ℕ) [Fact (2 < L)], f L ^ 2 = ons_spinDet L beta a b) :
    Filter.Tendsto (spinDensity f) Filter.atTop
      (nhds (ons_freeEnergyIntegral beta - 2 * Real.log (Real.cosh beta))) := by
  refine (ons_spinDet_density_tendsto beta hbeta hcrit a b).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 2] with L hL
  let : Fact (2 < L) := ⟨hL⟩
  rw [spinDensity, dite_eq_left hL, log_abs_of_sq_eq (hf L), div_div]

lemma ons_KacWardResidue_of_spinKacWard (beta : ℝ) (hbeta : 0 ≤ beta)
    (hcrit : beta ≠ ons_betaC) (hspin : ons_spinKacWardIdentities beta) :
    ons_KacWardResidue beta := by
  let s11 := spinDensity fun L _ => ons_spin11 L (Real.tanh beta)
  let s01 := spinDensity fun L _ => ons_spin01 L (Real.tanh beta)
  let s10 := spinDensity fun L _ => ons_spin10 L (Real.tanh beta)
  let s00 := spinDensity fun L _ => ons_spin00 L (Real.tanh beta)
  let mlog : ℕ → ℝ := fun L => max (s00 L) (max (s10 L) (max (s01 L) (s11 L)))
  have hmlog : Filter.Tendsto mlog Filter.atTop
      (nhds (ons_freeEnergyIntegral beta - 2 * Real.log (Real.cosh beta))) := by
    have hs11 := tendsto_spinDensity hbeta hcrit _ 0 0 fun L h => (hspin L h.out).1
    have hs01 := tendsto_spinDensity hbeta hcrit _ 1 0 fun L h => (hspin L h.out).2.1
    have hs10 := tendsto_spinDensity hbeta hcrit _ 0 1 fun L h => (hspin L h.out).2.2.1
    have hs00 := tendsto_spinDensity hbeta hcrit _ 1 1 fun L h => (hspin L h.out).2.2.2
    simpa only [max_self] using hs00.max (hs10.max (hs01.max hs11))
  let xlog : ℕ → ℝ := spinDensity fun L _ => ons_X (onsTorusGraph L) (Real.tanh beta)
  have htanh : 0 ≤ Real.tanh beta := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hbeta) (Real.cosh_pos beta).le
  have hbounds : ∀ᶠ L in Filter.atTop,
      mlog L ≤ xlog L ∧ xlog L ≤ mlog L + Real.log 2 / (L : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_gt_atTop 2] with L hL
    let : Fact (2 < L) := ⟨hL⟩
    have hXpos := ons_X_pos (onsTorusGraph L) (Real.tanh beta) htanh
    have hle := ons_abs_spin_le_X L htanh
    have hsum := ons_two_mul_X_le_sum_abs_spin L (Real.tanh beta)
    have hp11 := spin_abs_pos_of_sq_eq
      (ons_spinDet_pos L beta hbeta hcrit 0 0) (hspin L hL).1
    have hp01 := spin_abs_pos_of_sq_eq
      (ons_spinDet_pos L beta hbeta hcrit 1 0) (hspin L hL).2.1
    have hp10 := spin_abs_pos_of_sq_eq
      (ons_spinDet_pos L beta hbeta hcrit 0 1) (hspin L hL).2.2.1
    have hp00 := spin_abs_pos_of_sq_eq
      (ons_spinDet_pos L beta hbeta hcrit 1 1) (hspin L hL).2.2.2
    simp only [mlog, s00, s10, s01, s11, xlog, spinDensity, dite_eq_left hL, abs_of_pos hXpos]
    generalize ons_X (onsTorusGraph L) (Real.tanh beta) = X at hXpos hle hsum ⊢
    constructor
    · have lower {p : ℝ} (hp : 0 < |p|) (h : |p| ≤ X) :
          Real.log |p| / (L : ℝ) ^ 2 ≤ Real.log X / (L : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log hp h) (sq_nonneg _)
      exact max_le (lower hp00 hle.1) (max_le (lower hp10 hle.2.1)
        (max_le (lower hp01 hle.2.2.1) (lower hp11 hle.2.2.2)))
    · have upper {p : ℝ} (hp : 0 < |p|) (h : X ≤ 2 * |p|) :
          Real.log X / (L : ℝ) ^ 2 ≤ Real.log |p| / (L : ℝ) ^ 2 + Real.log 2 / (L : ℝ) ^ 2 := by
        rw [← add_div, add_comm, ← Real.log_mul two_ne_zero hp.ne']
        exact div_le_div_of_nonneg_right (Real.log_le_log hXpos h) (sq_nonneg _)
      -- Since the four absolute values sum to at least 2X, one is at least X/2.
      simp only [← max_add_add_right, le_max_iff]
      refine Or.imp (upper hp00) (Or.imp (upper hp10) (Or.imp (upper hp01) (upper hp11))) ?_
      by_contra! h
      linarith only [hsum, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have herr : Filter.Tendsto (fun L : ℕ => Real.log 2 / (L : ℝ) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  obtain ⟨hlower, hupper⟩ := Filter.eventually_and.mp hbounds
  refine (hmlog.squeeze' (by simpa using hmlog.add herr) hlower hupper).congr fun L => ?_
  simp only [xlog, spinDensity, Real.log_abs]

end StatMech.Onsager
