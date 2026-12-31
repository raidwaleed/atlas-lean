/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The spatial beam equation with clamped ends

All derivatives at the ends of the beam are taken within the interval. The differential
condition in `ClampedBeam.solves` is imposed only in the interior.
-/

open Set

namespace ClampedBeam

/-- **Beam derivatives on a closed interval.** The $n$-th derivative of a real profile $X$
taken within $[0,L]$. For $L>0$, derivatives at $0$ are taken from the right and those at $L$
from the left. -/
noncomputable def trace (X : ℝ → ℝ) (L : ℝ) (n : ℕ) : ℝ → ℝ :=
  iteratedDerivWithin n X (Icc 0 L)

/-- **Beam flux.** For a real profile $X$, the quantity $X'X''-XX'''$ evaluated at $x$,
with derivatives taken within $[0,L]$. -/
noncomputable def flux (X : ℝ → ℝ) (L x : ℝ) : ℝ :=
  trace X L 1 x * trace X L 2 x - X x * trace X L 3 x

/-- **Solution of the spatial beam equation.** A real profile $X$ is of class $C^4$ on
$[0,L]$ and satisfies $X^{(4)}=aX$ on $(0,L)$. No end conditions or nonvanishing condition
are included. -/
def solves (X : ℝ → ℝ) (L a : ℝ) : Prop :=
  ContDiffOn ℝ 4 X (Icc 0 L) ∧ ∀ x ∈ Ioo 0 L, iteratedDeriv 4 X x = a * X x

variable {X : ℝ → ℝ} {L a s t x : ℝ}

private theorem hasDerivWithinAt_trace (hL : 0 < L) (hX : ContDiffOn ℝ 4 X (Icc 0 L))
    (hx : x ∈ Icc 0 L) (n : ℕ) (hn : n < 4) :
    HasDerivWithinAt (trace X L n) (trace X L (n + 1) x) (Icc 0 L) x := by
  unfold trace
  rw [iteratedDerivWithin_succ]
  exact (hX.differentiableOn_iteratedDerivWithin (by exact_mod_cast hn)
    (uniqueDiffOn_Icc hL) x hx).hasDerivWithinAt

private theorem hasDerivWithinAt_flux (hL : 0 < L) (hX : solves X L a) (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (flux X L) (trace X L 2 x ^ 2 - a * X x ^ 2) (Icc 0 L) x := by
  have hu := uniqueDiffOn_Icc hL
  have he : EqOn (trace X L 4) (fun y => a * X y) (Ioo 0 L) := by
    intro y hy
    exact (iteratedDerivWithin_eq_iteratedDeriv hu
      (hX.1.contDiffAt (Icc_mem_nhds hy.1 hy.2)) (Ioo_subset_Icc_self hy)).trans (hX.2 y hy)
  have h4 : trace X L 4 x = a * X x :=
    he.of_subset_closure (hX.1.continuousOn_iteratedDerivWithin (by norm_num) hu)
      (continuousOn_const.mul hX.1.continuousOn) Ioo_subset_Icc_self (closure_Ioo hL.ne).ge hx
  have d := hasDerivWithinAt_trace hL hX.1 hx
  have d0 : HasDerivWithinAt X (trace X L 1 x) (Icc 0 L) x := by
    simpa only [trace, iteratedDerivWithin_zero] using d 0 (by decide)
  have d3 := (d 3 (by decide)).congr_deriv h4
  apply (((d 1 (by decide)).mul (d 2 (by decide))).sub (d0.mul d3)).congr_deriv
  ring

private theorem trace_succ_eq_zero (hX : ContDiffOn ℝ 4 X (Icc 0 L))
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ L) (n : ℕ) (hn : n < 4)
    (hz : ∀ y ∈ Icc s t, trace X L n y = 0) (hx : x ∈ Icc s t) :
    trace X L (n + 1) x = 0 := by
  have hsub := Icc_subset_Icc hs ht
  have d := hasDerivWithinAt_trace ((hs.trans_lt hst).trans_le ht) hX (hsub hx) n hn
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hst x hx) (d.mono hsub)
    ((hasDerivWithinAt_const x _ (0 : ℝ)).congr_of_mem hz hx)

/-- **Flux for a nonpositive beam parameter.** Let $X$ be real and $C^4$ on $[0,L]$, with
$X^{(4)}=aX$ on $(0,L)$ and $a\le 0$. Take the derivatives in $B=X'X''-XX'''$ from inside
the interval. For $0\le s<t\le L$, $B(s)\le B(t)$. Equality holds exactly when $X$ vanishes
on $[s,t]$ or when $a=0$ and $X''$ vanishes on $[s,t]$. -/
theorem flux_mono_and_eq_iff_of_nonpos (ha : a ≤ 0) (hX : solves X L a)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ L) :
    flux X L s ≤ flux X L t ∧ (flux X L s = flux X L t ↔
      (∀ x ∈ Icc s t, X x = 0) ∨ (a = 0 ∧ ∀ x ∈ Icc s t, trace X L 2 x = 0)) := by
  have hL := (hs.trans_lt hst).trans_le ht
  have hsub := Icc_subset_Icc hs ht
  have hd (y : ℝ) (hy : y ∈ Icc s t) := (hasDerivWithinAt_flux hL hX (hsub hy)).mono hsub
  have hm : MonotoneOn (flux X L) (Icc s t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun y hy => (hd y hy).continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).mono interior_subset)
      (fun y _ => sub_nonneg.mpr
        ((mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (X y))).trans (sq_nonneg _)))
  have hsm := left_mem_Icc.mpr hst.le
  have htm := right_mem_Icc.mpr hst.le
  refine ⟨hm hsm htm hst.le, ?_, ?_⟩
  · intro heq
    have hc (y : ℝ) (hy : y ∈ Icc s t) : flux X L y = flux X L s :=
      le_antisymm ((hm hy htm hy.2).trans heq.ge) (hm hsm hy hy.1)
    have hz (y : ℝ) (hy : y ∈ Icc s t) : trace X L 2 y ^ 2 = a * X y ^ 2 :=
      sub_eq_zero.mp (UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hst y hy) (hd y hy)
        ((hasDerivWithinAt_const y _ (flux X L s)).congr_of_mem hc hy))
    rcases ha.eq_or_lt with rfl | hneg
    · exact Or.inr ⟨rfl, fun y hy => sq_eq_zero_iff.mp (by simpa using hz y hy)⟩
    · left
      intro y hy
      by_contra hne
      exact (mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hne)).not_ge
        ((sq_nonneg _).trans (hz y hy).le)
  · intro h
    have hz (y : ℝ) (hy : y ∈ Icc s t) : flux X L y = 0 := by
      rcases h with h | ⟨_, h⟩
      · have h1 := trace_succ_eq_zero hX.1 hs hst ht 0 (by decide)
          (by simpa only [trace, iteratedDerivWithin_zero] using h) hy
        simp [flux, h y hy, h1]
      · have h3 := trace_succ_eq_zero hX.1 hs hst ht 2 (by decide) h hy
        simp [flux, h y hy, h3]
    exact (hz s hsm).trans (hz t htm).symm

/-- **Monotonicity and equality for a negative beam parameter.** Let $L>0$ and $a<0$.
For any real $C^4$ profile $X$ on $[0,L]$ satisfying $X^{(4)}=aX$ on $(0,L)$, put
$B=X'X''-XX'''$ with one-sided derivatives at the ends. If $0\le s<t\le L$, then
$B(s)\le B(t)$, with equality exactly when $X$ vanishes on $[s,t]$. No boundary condition
is required. The explicit length hypothesis also follows from the bounds on $s,t$. -/
theorem flux_mono_and_eq_iff (L a : ℝ) (X : ℝ → ℝ) (_hL : 0 < L) (ha : a < 0)
    (hX : solves X L a) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ L) :
    flux X L s ≤ flux X L t ∧ (flux X L s = flux X L t ↔ ∀ x ∈ Icc s t, X x = 0) := by
  simpa only [ha.ne, false_and, or_false] using flux_mono_and_eq_iff_of_nonpos ha.le hX hs hst ht

/-- **Positivity with a left clamp and nonpositive terminal flux.** Let $L>0$ and let $X$
be real and $C^4$ on $[0,L]$, with $X^{(4)}=aX$ on $(0,L)$. Assume $X(0)=X'(0)=0$ and
$(X'X''-XX''')(L)\le 0$, using derivatives from inside the interval. If $X$ is nonzero at
some point of $[0,L]$, then $a>0$. At $a=0$, $X$ vanishes on the whole interval. -/
theorem positive_of_nonzero_of_flux_nonpos (hL : 0 < L) (hX : solves X L a)
    (h0 : X 0 = 0) (hd0 : trace X L 1 0 = 0) (hB : flux X L L ≤ 0) :
    ((∃ x ∈ Icc 0 L, X x ≠ 0) → 0 < a) ∧ (a = 0 → ∀ x ∈ Icc 0 L, X x = 0) := by
  have hz (ha : a ≤ 0) : ∀ x ∈ Icc 0 L, X x = 0 := by
    obtain ⟨hle, heq⟩ := flux_mono_and_eq_iff_of_nonpos ha hX le_rfl hL le_rfl
    have hB0 : flux X L 0 = 0 := by simp [flux, h0, hd0]
    rcases heq.mp (le_antisymm hle (hB.trans hB0.ge)) with h | ⟨_, h2⟩
    · exact h
    have hs : DifferentiableOn ℝ (trace X L 1) (Icc 0 L) :=
      hX.1.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hL)
    have h1 (x : ℝ) (hx : x ∈ Icc 0 L) : trace X L 1 x = 0 := by
      refine (constant_of_derivWithin_zero hs ?_ x hx).trans hd0
      intro y hy
      rw [trace, ← iteratedDerivWithin_succ]
      exact h2 y (Ico_subset_Icc_self hy)
    intro x hx
    refine (constant_of_derivWithin_zero (hX.1.differentiableOn (by norm_num)) ?_ x hx).trans h0
    intro y hy
    rw [← iteratedDerivWithin_one]
    exact h1 y (Ico_subset_Icc_self hy)
  exact ⟨fun ⟨x, hx, hne⟩ => lt_of_not_ge fun ha => hne (hz ha x hx), fun ha => hz ha.le⟩

/-- **Excluding nonpositive parameters for a doubly clamped beam.** Let $L>0$. Suppose a real
profile $X$ of class $C^4$ on $[0,L]$ satisfies $X^{(4)}=aX$ on $(0,L)$ and has zero value and
zero one-sided slope at both ends. If $X$ is nonzero at some point of $[0,L]$, then $a>0$.
In particular, at $a=0$ the only profile on $[0,L]$ is zero. -/
theorem positive_of_nonzero_clamped (L a : ℝ) (X : ℝ → ℝ) (hL : 0 < L) (hX : solves X L a)
    (h0 : X 0 = 0) (hd0 : trace X L 1 0 = 0) (hL0 : X L = 0) (hdL : trace X L 1 L = 0) :
    ((∃ x ∈ Icc 0 L, X x ≠ 0) → 0 < a) ∧ (a = 0 → ∀ x ∈ Icc 0 L, X x = 0) :=
  positive_of_nonzero_of_flux_nonpos hL hX h0 hd0 (by simp [flux, hL0, hdL])

end ClampedBeam
