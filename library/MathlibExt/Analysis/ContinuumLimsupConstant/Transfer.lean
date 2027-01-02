/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Transferring a cut through shrinking rows

At each row we reset the density to one or zero where the test is low or high, respectively.
A pairing with the test pays for all the resets at once. Smooth each reset density before
sampling it on a common angular mesh. The resulting spatial and time moduli have the same
recurrence, so one weighted telescoping sum bounds both kinds of interfaces.
-/

open Set MeasureTheory Function Finset

noncomputable section

namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

/-- A measurable, `T`-periodic density with values between zero and one. -/
public structure Density (T : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  periodic : Periodic f T
  bounds : ∀ x, f x ∈ Icc (0 : ℝ) 1

/-- The integral of the absolute difference over the oriented interval from zero to `T`. -/
@[expose] public def gap (T : ℝ) (f g : ℝ → ℝ) := ∫ x in (0 : ℝ)..T, |f x - g x|

/-- A family of averages at positive times acting on `T`-periodic densities. It preserves mass,
is self-adjoint, commutes with translations, contracts the integral distance and forms a
semigroup. The last three fields bound spatial and temporal increments after changing the
input, and the influence of values outside eight times the averaging scale. -/
public structure Averaging (T : ℝ) (C : ℝ → (ℝ → ℝ) → ℝ → ℝ) : Prop where
  zero {s} : 0 < s → C s (fun _ => 0) = fun _ => 0
  map {s f} : 0 < s → Density T f → Density T (C s f)
  mass {s f} : 0 < s → Density T f → (∫ x in (0 : ℝ)..T, C s f x) = ∫ x in (0 : ℝ)..T, f x
  dual {s f g} : 0 < s → Density T f → Density T g →
    (∫ x in (0 : ℝ)..T, C s f x * g x) = ∫ x in (0 : ℝ)..T, f x * C s g x
  semigroup {s t f} : 0 < s → 0 < t → Density T f → C s (C t f) = C (s + t) f
  translate {s f} : 0 < s → Density T f → ∀ h, (fun x => C s f (x + h)) = C s (fun x => f (x + h))
  contract {s f g} : 0 < s → Density T f → Density T g → gap T (C s f) (C s g) ≤ gap T f g
  space {s h f g} : 0 < s → 0 < h → h ≤ s → Density T f → Density T g →
    gap T (fun x => C s f (x + h)) (C s f) ≤
      gap T (fun x => C s g (x + h)) (C s g) + h * (4 * gap T f g / s)
  time {s t f g} : 0 < s → 0 < t → Density T f → Density T g →
    gap T (C (s + t) f) (C s f) ≤ gap T (C (s + t) g) (C s g) + t * (4 * gap T f g / s)
  localize {s f} : 0 < s → Density T f → ∀ x a, a ∈ Icc (0 : ℝ) 1 →
    (∀ y, |y - x| ≤ 8 * s → f y = a) → |C s f x - a| ≤ 1 / 4

variable {T e q : ℝ} {C : ℝ → (ℝ → ℝ) → ℝ → ℝ} {s : ℕ → ℝ} {v : ℕ → ℝ → ℝ}
  {f g : ℝ → ℝ}

private def cut (e : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  if g x ≤ e then (1 : ℝ) else if 3 * e ≤ g x then 0 else f x

private def energy (T e : ℝ) (f g : ℝ → ℝ) :=
  ∫ x in (0 : ℝ)..T, g x + 2 * e * f x - f x * g x

private def incoming (C : ℝ → (ℝ → ℝ) → ℝ → ℝ) (e : ℝ) (s : ℕ → ℝ) (v : ℕ → ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | i + 1 => C (s i) (cut e (incoming C e s v i) (v i))

private def cell (q : ℝ) (f : ℝ → ℝ) (j : ℕ) :=
  (∫ x in (j : ℝ) * q..(↑(j + 1 : ℕ) : ℝ) * q, f x) / q

/-- A periodic density is interval integrable between any two real endpoints, by the constant
majorant in `MeasureTheory.Integrable.mono'`. -/
public lemma Density.integrable (hf : Density T f) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  apply IntegrableOn.intervalIntegrable
  refine (integrableOn_const (C := (1 : ℝ)) isCompact_uIcc.measure_lt_top.ne).mono'
    hf.measurable.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.bounds x).1]
    exact (hf.bounds x).2

/-- Translating the argument of a periodic density preserves its period and density bounds. -/
public lemma Density.shift (hf : Density T f) (h : ℝ) : Density T (fun x => f (x + h)) := by
  refine ⟨hf.measurable.comp (measurable_id.add_const h), fun x => ?_, fun x => hf.bounds _⟩
  rw [add_right_comm, hf.periodic]

private lemma Density.reset (hf : Density T f) (hg : Density T g) (e : ℝ) :
    Density T (cut e f g) := by
  constructor
  · exact Measurable.ite (measurableSet_le hg.measurable measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_const hg.measurable)
        measurable_const hf.measurable)
  · intro x
    simp only [cut, hg.periodic x, hf.periodic x]
  · intro x
    unfold cut
    split_ifs <;> simp [hf.bounds x]

private lemma Density.product (hf : Density T f) (hg : Density T g) :
    Density T (fun x => f x * g x) := by
  refine ⟨hf.measurable.mul hg.measurable, hf.periodic.mul hg.periodic, fun x => ?_⟩
  exact ⟨mul_nonneg (hf.bounds x).1 (hg.bounds x).1,
    (mul_le_of_le_one_right (hf.bounds x).1 (hg.bounds x).2).trans (hf.bounds x).2⟩

private lemma gap_integrable (hf : Density T f) (hg : Density T g) (a b : ℝ) :
    IntervalIntegrable (fun x => |f x - g x|) volume a b := by
  exact ((hf.integrable a b).sub (hg.integrable a b)).abs

private lemma energy_integrable (hf : Density T f) (hg : Density T g) (e : ℝ) :
    IntervalIntegrable (fun x => g x + 2 * e * f x - f x * g x) volume 0 T := by
  exact ((hg.integrable _ _).add ((hf.integrable _ _).const_mul (2 * e))).sub
    ((hf.product hg).integrable _ _)

private lemma gain (hT : 0 < T) (hf : Density T f) (hg : Density T g) :
    e * gap T (cut e f g) f ≤ energy T e (cut e f g) g - energy T e f g := by
  have hc := hf.reset hg e
  unfold gap energy
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (energy_integrable hc hg e) (energy_integrable hf hg e)]
  refine intervalIntegral.integral_mono_on hT.le ((gap_integrable hc hf _ _).const_mul _)
    ((energy_integrable hc hg e).sub (energy_integrable hf hg e)) ?_
  intro x _
  unfold cut
  split_ifs with h h'
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf.bounds x).2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hf.bounds x).2) (sub_nonneg.mpr h)]
  · rw [zero_sub, abs_neg, abs_of_nonneg (hf.bounds x).1]
    nlinarith [mul_nonneg (hf.bounds x).1 (sub_nonneg.mpr h')]
  · simp

private lemma move (hT : 0 < T) (hC : Averaging T C) {a : ℝ} (ha : 0 < a)
    (hf : Density T f) (hg : Density T g) {w : ℝ → ℝ} (hw : Density T w) (hle : g ≤ C a w) :
    energy T e f g ≤ energy T e (C a f) w := by
  have hu := hC.map ha hf
  have hv := hC.map ha hw
  have expand {p z : ℝ → ℝ} (hp : Density T p) (hz : Density T z) :
      energy T e p z = (∫ x in (0 : ℝ)..T, z x) + 2 * e * (∫ x in (0 : ℝ)..T, p x) -
        ∫ x in (0 : ℝ)..T, p x * z x := by
    unfold energy
    rw [intervalIntegral.integral_sub
        ((hz.integrable _ _).add ((hp.integrable _ _).const_mul _))
        ((hp.product hz).integrable _ _),
      intervalIntegral.integral_add (hz.integrable _ _) ((hp.integrable _ _).const_mul _),
      intervalIntegral.integral_const_mul]
  calc
    _ ≤ energy T e f (C a w) := by
      refine intervalIntegral.integral_mono_on hT.le (energy_integrable hf hg e)
        (energy_integrable hf hv e) fun x _ => ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr (hf.bounds x).2) (sub_nonneg.mpr (hle x))]
    _ = _ := by rw [expand hf hv, expand hu hw, hC.mass ha hw, hC.mass ha hf, hC.dual ha hf hw]

private lemma energy_bounds (hT : 0 < T) (he : 0 < e) (hf : Density T f) (hg : Density T g) :
    energy T e f g ∈ Icc 0 ((1 + 2 * e) * T) := by
  constructor
  · refine intervalIntegral.integral_nonneg hT.le fun x _ => ?_
    nlinarith [mul_nonneg (hg.bounds x).1 (sub_nonneg.mpr (hf.bounds x).2),
      mul_nonneg he.le (hf.bounds x).1]
  · calc
      _ ≤ ∫ _ in (0 : ℝ)..T, 1 + 2 * e := by
        refine intervalIntegral.integral_mono_on hT.le (energy_integrable hf hg e)
          intervalIntegrable_const fun x _ => ?_
        nlinarith [(hg.bounds x).2, mul_nonneg (hf.bounds x).1 (hg.bounds x).1,
          mul_nonneg he.le (sub_nonneg.mpr (hf.bounds x).2)]
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

private lemma incoming_density (hC : Averaging T C) (hs : ∀ i, 0 < s i)
    (hv : ∀ i, Density T (v i)) (e : ℝ) (i : ℕ) : Density T (incoming C e s v i) := by
  induction i with
  | zero => exact ⟨measurable_const, fun _ => rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  | succ i ih => exact hC.map (hs i) (ih.reset (hv i) e)

private lemma corrections (hT : 0 < T) (he : 0 < e) (hC : Averaging T C) (hs : ∀ i, 0 < s i)
    (hv : ∀ i, Density T (v i)) (hstep : ∀ i, v i ≤ C (s i) (v (i + 1))) (n : ℕ) :
    ∑ i ∈ range n, gap T (cut e (incoming C e s v i) (v i)) (incoming C e s v i) ≤
      (1 + 2 * e) * T / e := by
  let u := incoming C e s v
  let E := fun i => energy T e (u i) (v i)
  have hu := incoming_density hC hs hv e
  rw [le_div_iff₀ he, mul_comm, mul_sum]
  calc
    _ ≤ ∑ i ∈ range n, (E (i + 1) - E i) := by
      refine sum_le_sum fun i _ => (gain hT (hu i) (hv i)).trans (sub_le_sub ?_ le_rfl)
      exact move hT hC (hs i) ((hu i).reset (hv i) e) (hv i) (hv (i + 1)) (hstep i)
    _ ≤ _ := by
      rw [sum_range_sub]
      exact (sub_le_self _ (energy_bounds hT he (hu 0) (hv 0)).1).trans
        (energy_bounds hT he (hu n) (hv n)).2

private def regular (T : ℝ) (C : ℝ → (ℝ → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  (∀ h, 0 < h → h ≤ a → gap T (fun x => f (x + h)) f ≤ h * L) ∧
  (∀ t, 0 < t → gap T (C t f) f ≤ t * L)

private lemma regular_step (hC : Averaging T C) {a b L : ℝ} (hb : 0 < b) (hle : b ≤ a)
    (hf : Density T f) (hg : Density T g) (hr : regular T C g a L) :
    regular T C (C b f) b (L + 4 * gap T f g / b) := by
  constructor
  · intro h hh hhb
    rw [mul_add]
    refine (hC.space hb hh hhb hf hg).trans (add_le_add ?_ le_rfl)
    rw [hC.translate hb hg]
    exact (hC.contract hb (hg.shift h) hg).trans (hr.1 h hh (hhb.trans hle))
  · intro t ht
    rw [hC.semigroup ht hb hf, add_comm t b, mul_add]
    refine (hC.time hb ht hf hg).trans (add_le_add ?_ le_rfl)
    rw [← hC.semigroup hb ht hg]
    exact (hC.contract hb (hC.map ht hg) hg).trans (hr.2 t ht)

private lemma gap_next (hT : 0 < T) (hC : Averaging T C) {a L : ℝ} (ha : 0 < a)
    (hf : Density T f) (hg : Density T g) (hr : regular T C g a L) :
    gap T (C a f) g ≤ gap T f g + a * L := by
  have hu := hC.map ha hf
  have hv := hC.map ha hg
  refine le_trans ?_ (add_le_add (hC.contract ha hf hg) (hr.2 a ha))
  unfold gap
  rw [← intervalIntegral.integral_add (gap_integrable hu hv _ _) (gap_integrable hv hg _ _)]
  exact intervalIntegral.integral_mono_on hT.le (gap_integrable hu hg _ _)
    ((gap_integrable hu hv _ _).add (gap_integrable hv hg _ _)) fun x _ =>
      abs_sub_le (C a f x) (C a g x) (g x)

private lemma weighted_sum {r : ℝ} (hr' : r < 1) (hs : ∀ i, 0 < s i)
    (hscale : ∀ i, s (i + 1) = r * s i) {d L : ℕ → ℝ} (hL : ∀ i, 0 ≤ L i) (hzero : L 0 = 0)
    (hrec : ∀ i, L (i + 1) = L i + 4 * d i / s i) (n : ℕ) :
    ∑ i ∈ range n, s i * L (i + 1) ≤ 4 * (∑ i ∈ range n, d i) / (1 - r) := by
  have h (i) : s i * L (i + 1) * (1 - r) =
      4 * d i - (s (i + 1) * L (i + 1) - s i * L i) := by
    rw [hscale, hrec]
    have hi := hs i
    field_simp
    ring
  rw [le_div_iff₀ (sub_pos.mpr hr'), sum_mul]
  simp_rw [h]
  rw [sum_sub_distrib, sum_range_sub (fun i => s i * L i), ← mul_sum, hzero, mul_zero, sub_zero]
  exact sub_le_self _ (mul_nonneg (hs n).le (hL n))

private lemma cell_sub (hq : 0 < q) (hf : Density T f) (hg : Density T g)
    {m : ℕ} (hm : (m : ℝ) * q = T) :
    ∑ j ∈ range m, q * |cell q f j - cell q g j| ≤ gap T f g := by
  let a := fun j : ℕ => (j : ℝ) * q
  calc
    _ ≤ ∑ j ∈ range m, ∫ x in a j..a (j + 1), |f x - g x| := by
      refine sum_le_sum fun j _ => ?_
      have h : a j ≤ a (j + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast j.le_succ) hq.le
      unfold cell
      rw [← sub_div, abs_div, abs_of_pos hq, mul_div_cancel₀ _ hq.ne',
        ← intervalIntegral.integral_sub (hf.integrable _ _) (hg.integrable _ _)]
      exact intervalIntegral.abs_integral_le_integral_abs h
    _ = gap T f g := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (a := a)
        (fun j _ => gap_integrable hf hg _ _)]
      simp [a, hm, gap]

private lemma cell_shift (q : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    cell q f (j + 1) = cell q (fun x => f (x + q)) j := by
  simp only [cell, intervalIntegral.integral_comp_add_right, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul]

private lemma cell_bounds (hq : 0 < q) (hf : Density T f) (j : ℕ) {a b : ℝ}
    (hh : ∀ x ∈ Icc ((j : ℝ) * q) ((↑(j + 1 : ℕ) : ℝ) * q), f x ∈ Icc a b) :
    cell q f j ∈ Icc a b := by
  have h : (j : ℝ) * q ≤ (↑(j + 1 : ℕ) : ℝ) * q := by push_cast; nlinarith
  have h₁ := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := a))
    (hf.integrable _ _) fun x hx => (hh x hx).1
  have h₂ := intervalIntegral.integral_mono_on h (hf.integrable _ _)
    (intervalIntegrable_const (c := b)) fun x hx => (hh x hx).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  unfold cell
  rw [Set.mem_Icc, le_div_iff₀ hq, div_le_iff₀ hq]
  push_cast at *
  constructor <;> linarith

private lemma cell_local (he : 0 < e) (hC : Averaging T C) {a : ℝ} (ha : 0 < a)
    (hf : Density T f) (hg : Density T g) (hq : 0 < q) (j : ℕ) :
    let l := cell q (C a (cut e f g)) j
    let near := fun y => ∃ x ∈ Icc ((j : ℝ) * q) ((↑(j + 1 : ℕ) : ℝ) * q), |y - x| ≤ 8 * a
    l ∈ Icc (0 : ℝ) 1 ∧ ((∀ y, near y → g y ≤ e) → 3 / 4 ≤ l) ∧
      ((∀ y, near y → 3 * e ≤ g y) → l ≤ 1 / 4) := by
  have hc := hf.reset hg e
  have hm := hC.map ha hc
  refine ⟨cell_bounds hq hm j (fun x _ => hm.bounds x), fun h => ?_, fun h => ?_⟩
  · refine (cell_bounds (a := 3 / 4) (b := 1) hq hm j ?_).1
    intro x hx
    have hh := hC.localize ha hc x 1 ⟨zero_le_one, le_rfl⟩ fun y hy =>
      ite_eq_left (h y ⟨x, hx, hy⟩)
    exact ⟨by linarith [(abs_le.mp hh).1], (hm.bounds x).2⟩
  · refine (cell_bounds (a := 0) (b := 1 / 4) hq hm j ?_).2
    intro x hx
    have hh := hC.localize ha hc x 0 ⟨le_rfl, zero_le_one⟩ fun y hy => by
      have hy' := h y ⟨x, hx, hy⟩
      simp only [cut, ite_eq_right (show ¬g y ≤ e by linarith), ite_eq_left hy']
    exact ⟨(hm.bounds x).1, by linarith [(abs_le.mp hh).2]⟩

/-- For positive period `T`, threshold `e` and geometrically decreasing positive times `s` of
ratio `r < 1`, let each periodic density `v i` be dominated by the average of the next at
time `s i`. On a uniform mesh of `m` cells of positive width `q` spanning one period, with
`q ≤ s (i+1)` for `i < n`, one can label cells in `[0,1]`. Row `i+1` has label at least `3/4`
if `v i ≤ e` within `8 * s i` of the cell and at most `1/4` if `v i ≥ 3*e` there. The sum
of time-weighted angular jumps and width-weighted successive row jumps through row `n` is at
most `(1 + 8/(1-r)) (1 + 2e) T / e`. -/
public theorem transfer (hT : 0 < T) (he : 0 < e) (hC : Averaging T C) {r : ℝ}
    (hr' : r < 1) (hs : ∀ i, 0 < s i) (hscale : ∀ i, s (i + 1) = r * s i)
    (hv : ∀ i, Density T (v i)) (hstep : ∀ i, v i ≤ C (s i) (v (i + 1)))
    (n m : ℕ) (hq : 0 < q) (hm : (m : ℝ) * q = T) (hmesh : ∀ i < n, q ≤ s (i + 1)) :
    ∃ l : ℕ → ℕ → ℝ, (∀ i j : ℕ,
      let near := fun y => ∃ x ∈ Icc ((j : ℝ) * q) ((↑(j + 1 : ℕ) : ℝ) * q), |y - x| ≤ 8 * s i
      l (i + 1) j ∈ Icc (0 : ℝ) 1 ∧ ((∀ y, near y → v i y ≤ e) → 3 / 4 ≤ l (i + 1) j) ∧
        ((∀ y, near y → 3 * e ≤ v i y) → l (i + 1) j ≤ 1 / 4)) ∧
      ∑ i ∈ range n, ((∑ j ∈ range m, s i * |l (i + 1) (j + 1) - l (i + 1) j|) +
        ∑ j ∈ range m, q * |l (i + 1) j - l i j|) ≤
        (1 + 8 / (1 - r)) * ((1 + 2 * e) * T / e) := by
  let u := incoming C e s v
  let w := fun i => cut e (u i) (v i)
  let d := fun i => gap T (w i) (u i)
  let L := fun k => ∑ i ∈ range k, 4 * d i / s i
  have hu : ∀ i, Density T (u i) := incoming_density hC hs hv e
  have hw : ∀ i, Density T (w i) := fun i => (hu i).reset (hv i) e
  have hd (i) : 0 ≤ d i := intervalIntegral.integral_nonneg hT.le fun _ _ => abs_nonneg _
  have hL (i) : 0 ≤ L i := sum_nonneg fun j _ => div_nonneg (by linarith [hd j]) (hs j).le
  have hrec (i) : L (i + 1) = L i + 4 * d i / s i := sum_range_succ _ _
  have hinit : L 0 = 0 := by simp [L]
  have hnext (i) : u (i + 1) = C (s i) (w i) := by simp [u, incoming, w]
  have hreg (i) : regular T C (u i) (s i) (L i) := by
    induction i with
    | zero =>
      rw [hinit]
      change regular T C (fun _ => 0) _ _
      constructor
      · intro h _ _
        simp [gap]
      · intro t ht
        rw [hC.zero ht]
        simp [gap]
    | succ i ih =>
      rw [hnext, hrec]
      have h := regular_step hC (hs i) le_rfl (hw i) (hu i) ih
      refine ⟨fun x hx hx' => h.1 x hx (hx'.trans ?_), h.2⟩
      rw [hscale]
      exact mul_le_of_le_one_left (hs i).le hr'.le
  refine ⟨fun i => cell q (u i), ?_, ?_⟩
  · intro i j
    dsimp only
    rw [hnext]
    exact cell_local he hC (hs i) (hu i) (hv i) hq j
  have hsum : (∑ i ∈ range n, d i) ≤ (1 + 2 * e) * T / e := corrections hT he hC hs hv hstep n
  have hweighted := weighted_sum hr' hs hscale hL hinit hrec n
  calc
    _ ≤ ∑ i ∈ range n, (2 * (s i * L (i + 1)) + d i) := by
      apply sum_le_sum
      intro i hi
      have ha := cell_sub hq ((hu (i + 1)).shift q) (hu (i + 1)) hm
      have hb := ha.trans ((hreg (i + 1)).1 q hq (hmesh i (mem_range.mp hi)))
      rw [← mul_sum] at hb
      have hc := le_of_mul_le_mul_left hb hq
      have ht := cell_sub hq (hu (i + 1)) (hu i) hm
      rw [hnext] at ht
      have hh := ht.trans (gap_next hT hC (hs i) (hw i) (hu i) (hreg i))
      have hl : L i ≤ L (i + 1) := by
        rw [hrec]
        exact le_add_of_nonneg_right (div_nonneg (by linarith [hd i]) (hs i).le)
      simp only [cell_shift q (u (i + 1)), ← mul_sum]
      rw [← mul_sum] at hh
      change _ ≤ d i + s i * L i at hh
      rw [← hnext] at hh
      linarith [mul_le_mul_of_nonneg_left hc (hs i).le, mul_le_mul_of_nonneg_left hl (hs i).le]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have hden := sub_pos.mpr hr'
      have hw' := hweighted.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 4)) hden.le)
      simp only [div_eq_mul_inv] at hsum hw' ⊢
      linarith only [hw', hsum]

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
