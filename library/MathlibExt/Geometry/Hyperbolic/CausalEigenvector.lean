/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.LorentzMap
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# The causal eigenvector of a positive Lorentz map

Lorentzian space is `ℝ × ℝⁿ` (time coordinate first) with the Lorentz form of signature
`(−, +, …, +)`. A vector `v` is *future light-like* when `lorentzForm v v = 0` and `0 < v.1`.

We prove that **every positive Lorentz map has an eigenvector with positive eigenvalue that is
future time-like or future light-like** (`IsPositiveLorentzMap.exists_causal_eigenvector`), the
Lorentzian analogue of the Perron–Frobenius theorem for the future cone. For a future time-like
eigenvector the eigenvalue is `1` (`IsLorentzMap.eigenvalue_eq_one_of_isTimelike`), so
every positive Lorentz map fixes a future time-like vector or has a future light-like eigenvector
(`IsPositiveLorentzMap.exists_fixed_or_lightlike_eigenvector`); for a linear map this gives a
positive eigenvalue in the sense of `Module.End.HasEigenvalue`
(`IsPositiveLorentzMap.exists_hasEigenvalue`).

The argument is a Collatz–Wielandt maximisation and uses no fixed point theorem. Among the vectors
`v` with `v.1 = 1` in the closed future cone (a compact set), and the reals `t` for which
`f v - t • v` still lies in the closed future cone, take a pair with `t` as large as possible. If
the vector `f v - t • v` were nonzero it would be future time-like or future light-like; in the
first case `t` could be enlarged slightly, and in the second case either a small move of `v` in
its direction enlarges `t`, or it is itself an eigenvector, by the equality case of the
Cauchy–Schwarz inequality. Otherwise `v` is an eigenvector.

## Main declarations

* `MathlibExt.Hyperbolic.IsPositiveLorentzMap.exists_causal_eigenvector`.
* `IsLorentzMap.eigenvalue_eq_one_of_isTimelike`,
  `IsPositiveLorentzMap.exists_fixed_or_lightlike_eigenvector`,
  `IsPositiveLorentzMap.exists_hasEigenvalue`.
* `IsPositiveLorentzMap.isLightlike_apply`: positive Lorentz maps preserve future light-like
  vectors.
* `IsLightlike.exists_pos_smul_eq_of_lorentzForm_eq_zero`: two future light-like vectors with
  Lorentz product `0` are positive multiples of each other.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, GTM 149, §3.1 (positive Lorentz
  transformations); the result is used in §12.4.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Hyperbolic

variable {n : ℕ}

/-! ### Light-like vectors -/

/-- A light-like vector has space part of norm `|x.1|`. -/
theorem IsLightlike.norm_snd {v : Minkowski n} (hv : IsLightlike v) : ‖v.2‖ = |v.1| := by
  have hsq : ‖v.2‖ ^ 2 = v.1 ^ 2 := ((isLightlike_iff v).mp hv).symm
  have h := (sq_eq_sq_iff_abs_eq_abs ‖v.2‖ v.1).mp hsq
  rwa [abs_of_nonneg (norm_nonneg v.2)] at h

private theorem lorentzForm_pos_of_isFutureTimelike_of_past {x y : Minkowski n}
    (hx : IsFutureTimelike x) (hy : IsLightlike y) (hy1 : y.1 < 0) : 0 < lorentzForm x y := by
  have hnormy : ‖y.2‖ = -y.1 := by rw [hy.norm_snd, abs_of_neg hy1]
  have hnx : ‖x.2‖ < x.1 := (isFutureTimelike_iff x).mp hx
  have hc : -(‖x.2‖ * ‖y.2‖) ≤ inner ℝ x.2 y.2 :=
    (abs_le.mp (abs_real_inner_le_norm x.2 y.2)).1
  have hmul : ‖x.2‖ * -y.1 < x.1 * -y.1 := mul_lt_mul_of_pos_right hnx (neg_pos.mpr hy1)
  rw [lorentzForm_apply]
  rw [hnormy] at hc
  linarith

/-- A positive Lorentz map sends future light-like vectors to future light-like vectors. -/
theorem IsPositiveLorentzMap.isLightlike_apply {f : Minkowski n → Minkowski n}
    (hf : IsPositiveLorentzMap f) {v : Minkowski n} (hv : IsLightlike v) (hv1 : 0 < v.1) :
    IsLightlike (f v) ∧ 0 < (f v).1 := by
  obtain ⟨L, rfl⟩ := hf.1.exists_linearMap
  have hlight : IsLightlike (L v) := by
    change lorentzForm (L v) (L v) = 0
    rw [hf.1]
    exact hv
  have hvne : v ≠ 0 := fun h => by simp [h] at hv1
  have hAne : L v ≠ 0 := fun h => hvne (hf.1.injective_of_linearMap (by rw [h, map_zero]))
  have htime_ne : (L v).1 ≠ 0 := by
    intro ht
    apply hAne
    have hs : (L v).2 = 0 := by
      have hsq : ‖(L v).2‖ ^ 2 = (L v).1 ^ 2 := ((isLightlike_iff _).mp hlight).symm
      rw [ht] at hsq
      simpa using hsq
    exact Prod.ext ht hs
  refine ⟨hlight, ?_⟩
  rcases lt_or_gt_of_ne htime_ne with hneg | hpos
  · exfalso
    have hfuture : IsFutureTimelike (L (1, 0)) :=
      hf.2 _ ((isFutureTimelike_iff _).mpr (by simp))
    have hpos := lorentzForm_pos_of_isFutureTimelike_of_past hfuture hlight hneg
    rw [hf.1] at hpos
    have hformov : lorentzForm ((1, 0) : Minkowski n) v = -v.1 := by
      simp [lorentzForm_apply]
    rw [hformov] at hpos
    linarith
  · exact hpos

private theorem norm_snd_le_fst {w : Minkowski n} (hw : lorentzForm w w ≤ 0) (hw1 : 0 ≤ w.1) :
    ‖w.2‖ ≤ w.1 := by
  have hsq : ‖w.2‖ ^ 2 ≤ w.1 ^ 2 := by
    rw [lorentzForm_self] at hw
    linarith
  have h := abs_le_of_sq_le_sq hsq hw1
  rwa [abs_of_nonneg (norm_nonneg w.2)] at h

private theorem lorentzForm_nonpos_of_isLightlike {x y : Minkowski n}
    (hx : lorentzForm x x ≤ 0) (hx1 : 0 ≤ x.1) (hy : IsLightlike y) (hy1 : 0 < y.1) :
    lorentzForm x y ≤ 0 := by
  have hny : ‖y.2‖ = y.1 := by rw [hy.norm_snd, abs_of_pos hy1]
  have hnx : ‖x.2‖ ≤ x.1 := norm_snd_le_fst hx hx1
  have hc : inner ℝ x.2 y.2 ≤ ‖x.2‖ * ‖y.2‖ := real_inner_le_norm x.2 y.2
  have hmul : ‖x.2‖ * ‖y.2‖ ≤ x.1 * y.1 :=
    mul_le_mul hnx (le_of_eq hny) (norm_nonneg y.2) (le_trans (norm_nonneg x.2) hnx)
  rw [lorentzForm_apply]
  linarith

/-- Two future light-like vectors with Lorentz product `0` are positive multiples of each
other. -/
theorem IsLightlike.exists_pos_smul_eq_of_lorentzForm_eq_zero {v u : Minkowski n}
    (hv : IsLightlike v) (hv1 : 0 < v.1) (hu : IsLightlike u) (hu1 : 0 < u.1)
    (h : lorentzForm v u = 0) : ∃ t : ℝ, 0 < t ∧ u = t • v := by
  have hnv : ‖v.2‖ = v.1 := by rw [hv.norm_snd, abs_of_pos hv1]
  have hnu : ‖u.2‖ = u.1 := by rw [hu.norm_snd, abs_of_pos hu1]
  have hinner : inner ℝ v.2 u.2 = v.1 * u.1 := by
    rw [lorentzForm_apply] at h
    linarith
  have hprod : u.1 • v.2 = v.1 • u.2 := by
    have hcs : inner ℝ v.2 u.2 = ‖v.2‖ * ‖u.2‖ := by rw [hnv, hnu]; exact hinner
    have h := (inner_eq_norm_mul_iff_real (x := v.2) (y := u.2)).mp hcs
    rwa [hnv, hnu] at h
  refine ⟨u.1 / v.1, div_pos hu1 hv1, Prod.ext ?_ ?_⟩
  · change u.1 = (u.1 / v.1) * v.1
    exact (div_mul_cancel₀ u.1 hv1.ne').symm
  · change u.2 = (u.1 / v.1) • v.2
    calc u.2 = v.1⁻¹ • (v.1 • u.2) := by rw [smul_smul, inv_mul_cancel₀ hv1.ne', one_smul]
      _ = v.1⁻¹ • (u.1 • v.2) := by rw [hprod]
      _ = (u.1 / v.1) • v.2 := by rw [smul_smul, div_eq_mul_inv, mul_comm]

/-! ### The variational argument -/

/-- The closed future cone `{w | lorentzForm w w ≤ 0, 0 ≤ w.1}`. -/
private def ClosedFuture (w : Minkowski n) : Prop := lorentzForm w w ≤ 0 ∧ 0 ≤ w.1

/-- The time-one section of the closed future cone. -/
private def coneSection (n : ℕ) : Set (Minkowski n) := {v | v.1 = 1 ∧ lorentzForm v v ≤ 0}

private theorem continuous_lorentzForm_self :
    Continuous (fun v : Minkowski n => lorentzForm v v) := by
  simp only [lorentzForm_self]
  fun_prop

private theorem isClosed_coneSection : IsClosed (coneSection n) :=
  (isClosed_singleton.preimage continuous_fst).inter
    (isClosed_Iic.preimage continuous_lorentzForm_self)

private theorem isClosed_closedFuture : IsClosed {w : Minkowski n | ClosedFuture w} :=
  (isClosed_Iic.preimage continuous_lorentzForm_self).inter (isClosed_Ici.preimage continuous_fst)

private theorem isCompact_coneSection : IsCompact (coneSection n) := by
  apply (isCompact_closedBall (0 : Minkowski n) 1).of_isClosed_subset isClosed_coneSection
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have hnorm : ‖v.2‖ ≤ 1 := by
    have h := norm_snd_le_fst hv.2 (by rw [hv.1]; norm_num)
    rwa [hv.1] at h
  simp [hv.1, hnorm]

section Linear

variable {L : Minkowski n →ₗ[ℝ] Minkowski n}

private theorem apply_coneSection (hL : IsPositiveLorentzMap L) {v : Minkowski n}
    (hv : v ∈ coneSection n) : ClosedFuture (L v) ∧ 0 < (L v).1 := by
  have hsq : lorentzForm (L v) (L v) = lorentzForm v v := hL.1 v v
  have ht : 0 < (L v).1 := by
    rcases lt_or_eq_of_le hv.2 with hlt | hzero
    · exact (hL.2 v ⟨hlt, by rw [hv.1]; exact one_pos⟩).2
    · exact (hL.isLightlike_apply hzero (by rw [hv.1]; exact one_pos)).2
  exact ⟨⟨by rw [hsq]; exact hv.2, ht.le⟩, ht⟩

private theorem exists_max_deficit (hL : IsPositiveLorentzMap L) :
    ∃ (v : Minkowski n) (Λ : ℝ), v ∈ coneSection n ∧ 0 ≤ Λ ∧ ClosedFuture (L v - Λ • v) ∧
      ∀ w ∈ coneSection n, ∀ t : ℝ, ClosedFuture (L w - t • w) → t ≤ Λ := by
  have hv₀ : ((1, 0) : Minkowski n) ∈ coneSection n := ⟨rfl, by simp [lorentzForm_self]⟩
  have hcontL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  obtain ⟨vM, -, hMmax⟩ :=
    isCompact_coneSection.exists_isMaxOn ⟨_, hv₀⟩ (continuous_fst.comp hcontL).continuousOn
  set M : ℝ := (L vM).1
  have hMbound : ∀ w ∈ coneSection n, (L w).1 ≤ M := fun w hw => hMmax hw
  have hMpos : 0 < M := lt_of_lt_of_le (apply_coneSection hL hv₀).2 (hMbound _ hv₀)
  set P : Set (Minkowski n × ℝ) :=
    {p | p.1 ∈ coneSection n ∧ 0 ≤ p.2 ∧ p.2 ≤ M ∧ ClosedFuture (L p.1 - p.2 • p.1)}
  have hPcompact : IsCompact P := by
    apply (isCompact_coneSection.prod isCompact_Icc).of_isClosed_subset
    · have hF : Continuous (fun p : Minkowski n × ℝ => L p.1 - p.2 • p.1) := by fun_prop
      have h := (((isClosed_coneSection.preimage continuous_fst).inter
        ((isClosed_Ici (a := (0 : ℝ))).preimage continuous_snd)).inter
          ((isClosed_Iic (a := M)).preimage continuous_snd)).inter
            (isClosed_closedFuture.preimage hF)
      convert h using 1
      ext p
      simp [P, and_assoc]
    · intro p hp
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hPne : P.Nonempty :=
    ⟨((1, 0), 0), hv₀, le_rfl, hMpos.le, by simpa using (apply_coneSection hL hv₀).1⟩
  obtain ⟨p, hp, hpmax⟩ := hPcompact.exists_isMaxOn hPne continuous_snd.continuousOn
  refine ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2.2, fun w hw t ht => ?_⟩
  rcases lt_or_ge t 0 with htneg | ht0
  · linarith [hp.2.1]
  · have htM : t ≤ M := by
      have htime : (0 : ℝ) ≤ (L w - t • w).1 := ht.2
      have hcoord : (L w - t • w).1 = (L w).1 - t := by
        change (L w).1 - t * w.1 = _
        rw [hw.1, mul_one]
      rw [hcoord] at htime
      linarith [hMbound w hw]
    exact hpmax (show (w, t) ∈ P from ⟨hw, ht0, htM, ht⟩)

/-- For a linear map `L`, suppose `Λ` bounds above every `t` for which `L w - t • w` lies
in the closed future cone for some `w` in its time-one section. If `u` has nonpositive Lorentz
square and positive time coordinate, then `L u - Λ • u` is not future time-like. -/
private theorem not_isFutureTimelike_deficit {Λ : ℝ}
    (hmax : ∀ w ∈ coneSection n, ∀ t : ℝ, ClosedFuture (L w - t • w) → t ≤ Λ)
    {u : Minkowski n} (hu : lorentzForm u u ≤ 0) (hu1 : 0 < u.1) :
    ¬ IsFutureTimelike (L u - Λ • u) := by
  intro hd
  have hc : Continuous (fun t : ℝ => L u - t • u) := by fun_prop
  have he : ∀ᶠ t in 𝓝[>] Λ, IsFutureTimelike (L u - t • u) :=
    nhdsWithin_le_nhds (((isOpen_setOf_isFutureTimelike n).preimage hc).mem_nhds hd)
  obtain ⟨t, ht, hf⟩ := (eventually_mem_nhdsWithin.and he).exists
  have hn : u.1⁻¹ • u ∈ coneSection n := by
    refine ⟨inv_mul_cancel₀ hu1.ne', ?_⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hu
  apply (not_le.mpr ht) (hmax _ hn t ?_)
  rw [map_smul, smul_comm t, ← smul_sub]
  have hs := hf.smul (inv_pos.mpr hu1)
  exact ⟨hs.1.le, hs.2.le⟩

private theorem exists_causal_eigenvector_of_linearMap (hL : IsPositiveLorentzMap L) :
    ∃ (v : Minkowski n) (μ : ℝ), 0 < μ ∧ (IsFutureTimelike v ∨ (IsLightlike v ∧ 0 < v.1)) ∧
      L v = μ • v := by
  obtain ⟨v, Λ, hv, -, hdeficit, hmax⟩ := exists_max_deficit hL
  have hv1 : 0 < v.1 := by rw [hv.1]; exact one_pos
  obtain ⟨hLv, hLv1⟩ := apply_coneSection hL hv
  set y : Minkowski n := L v - Λ • v with hydef
  have hy : ClosedFuture y := hdeficit
  by_cases hy0 : y = 0
  · have heig : L v = Λ • v := sub_eq_zero.mp hy0
    have hΛpos : 0 < Λ := by simpa [heig, hv.1] using hLv1
    refine ⟨v, Λ, hΛpos, ?_, heig⟩
    rcases lt_or_eq_of_le hv.2 with hlt | heq
    · exact Or.inl ⟨hlt, hv1⟩
    · exact Or.inr ⟨heq, hv1⟩
  have hy1 : 0 < y.1 := by
    rcases eq_or_lt_of_le hy.2 with h0 | hpos
    · exfalso
      apply hy0
      have hn : ‖y.2‖ = 0 := le_antisymm (by simpa [← h0] using norm_snd_le_fst hy.1 hy.2)
        (norm_nonneg _)
      exact Prod.ext h0.symm (norm_eq_zero.mp hn)
    · exact hpos
  rcases lt_or_eq_of_le hy.1 with hylt | hyeq
  · exact (not_isFutureTimelike_deficit hmax hv.2 hv1 ⟨hylt, hy1⟩).elim
  -- A light-like deficit.
  set w : Minkowski n := L y with hwdef
  have hw := hL.isLightlike_apply hyeq hy1
  have hformle : lorentzForm y w ≤ 0 :=
    lorentzForm_nonpos_of_isLightlike hyeq.le hy1.le hw.1 hw.2
  rcases lt_or_eq_of_le hformle with hformlt | hformeq
  swap
  · obtain ⟨s, hspos, hs⟩ :=
      IsLightlike.exists_pos_smul_eq_of_lorentzForm_eq_zero hyeq hy1 hw.1 hw.2 hformeq
    exact ⟨y, s, hspos, Or.inr ⟨hyeq, hy1⟩, hs⟩
  -- Moving to `v + L v = (1 + Λ) • v + y` gives the deficit `y + L y`.
  have hsum : lorentzForm (v + L v) (v + L v) ≤ 0 := by
    rw [lorentzForm_self, sub_nonpos]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le v.2 (L v).2).trans
      (add_le_add (norm_snd_le_fst hv.2 hv1.le) (norm_snd_le_fst hLv.1 hLv.2))) 2
  exfalso
  apply not_isFutureTimelike_deficit hmax hsum (add_pos hv1 hLv1)
  have hdef : L (v + L v) - Λ • (v + L v) = y + w := by
    rw [hwdef, hydef, map_add, map_sub, map_smul, smul_add, add_sub_add_comm]
  rw [hdef]
  refine ⟨?_, add_pos hy1 hw.2⟩
  have hww : lorentzForm w w = 0 := hw.1
  simp only [IsTimelike, map_add, LinearMap.add_apply, lorentzForm_comm w y, hyeq, hww,
    zero_add, add_zero]
  exact add_neg hformlt hformlt

end Linear

/-! ### The causal eigenvector -/

/-- **Causal eigenvector of a positive Lorentz map.** Every positive Lorentz map `f` of
Lorentzian space `ℝ × ℝⁿ` (time first, signature `(−, +, …, +)`) has an eigenvector `v` with
positive eigenvalue `μ` that is future time-like (`lorentzForm v v < 0`, `0 < v.1`) or future
light-like (`lorentzForm v v = 0`, `0 < v.1`). -/
theorem IsPositiveLorentzMap.exists_causal_eigenvector {f : Minkowski n → Minkowski n}
    (hf : IsPositiveLorentzMap f) :
    ∃ (v : Minkowski n) (μ : ℝ), 0 < μ ∧ (IsFutureTimelike v ∨ (IsLightlike v ∧ 0 < v.1)) ∧
      f v = μ • v := by
  obtain ⟨L, rfl⟩ := hf.1.exists_linearMap
  exact exists_causal_eigenvector_of_linearMap hf

/-- A time-like eigenvector of a Lorentz map with positive eigenvalue has eigenvalue `1`. -/
theorem IsLorentzMap.eigenvalue_eq_one_of_isTimelike {f : Minkowski n → Minkowski n}
    (hf : IsLorentzMap f) {v : Minkowski n} (hv : IsTimelike v) {μ : ℝ} (hμ : 0 < μ)
    (h : f v = μ • v) : μ = 1 := by
  have hsq : lorentzForm (f v) (f v) = lorentzForm v v := hf v v
  simp only [h, map_smul, LinearMap.smul_apply, smul_eq_mul] at hsq
  have hv0 : lorentzForm v v ≠ 0 := hv.ne
  have hμ2 : μ * μ = 1 := by
    refine mul_right_cancel₀ hv0 ?_
    linarith [hsq]
  nlinarith

/-- Every positive Lorentz map fixes a future time-like vector or has a future light-like
eigenvector with positive eigenvalue. -/
theorem IsPositiveLorentzMap.exists_fixed_or_lightlike_eigenvector
    {f : Minkowski n → Minkowski n} (hf : IsPositiveLorentzMap f) :
    (∃ v, IsFutureTimelike v ∧ f v = v) ∨
      ∃ (v : Minkowski n) (μ : ℝ), 0 < μ ∧ IsLightlike v ∧ 0 < v.1 ∧ f v = μ • v := by
  obtain ⟨v, μ, hμ, hv | hv, h⟩ := hf.exists_causal_eigenvector
  · have h1 := hf.1.eigenvalue_eq_one_of_isTimelike hv.1 hμ h
    exact Or.inl ⟨v, hv, by rw [h, h1, one_smul]⟩
  · exact Or.inr ⟨v, μ, hμ, hv.1, hv.2, h⟩

/-- A positive Lorentz linear map has a positive eigenvalue. -/
theorem IsPositiveLorentzMap.exists_hasEigenvalue {L : Minkowski n →ₗ[ℝ] Minkowski n}
    (hL : IsPositiveLorentzMap L) : ∃ μ : ℝ, 0 < μ ∧ Module.End.HasEigenvalue L μ := by
  obtain ⟨v, μ, hμ, hv, h⟩ := hL.exists_causal_eigenvector
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases hv with hv | hv
    · exact lt_irrefl _ hv.2
    · exact lt_irrefl _ hv.2
  exact ⟨μ, hμ, Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr h, hv0⟩⟩

end MathlibExt.Hyperbolic
