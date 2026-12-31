/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.ContinuumMechanics.ControlVolumes
public import PhyslibExt.Engineering.Process.Streams
public import PhyslibExt.Thermodynamics.ExergyAndLosses

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Material and energy balances for two biomass separation routes

The two routes share a fixed control volume. Indices `0, 1` label the routes A and B on
entry and the products P and C on exit. Rates are in kg/h or MJ/h, molar masses in kg/mol
and specific enthalpies in MJ/kg. The account stipulates complete separation without
reaction or loss. It makes no claim about equipment, yields or a life-cycle assessment.

The result is derived here from the stipulated data and allocation rule.
-/

@[expose] public section

namespace Domains.Chemistry.ProcessBalances.TwoRouteBalance

open Engineering.Process.Streams ControlVolumes ExergyAndLosses

noncomputable section

/-- Total mass per hour of a stream of two species with molar masses `M`. -/
def rate (M : Fin 2 → ℝ) (s : StreamFlow (Fin 2)) : ℝ := ∑ i, s.massFlow M i

/-- The combined molar flows of two streams, before any generation or accumulation. -/
def aggregate (s : Fin 2 → StreamFlow (Fin 2)) : StreamFlow (Fin 2) where
  flow i := ∑ j, (s j).flow i
  nonneg i := Finset.sum_nonneg fun j _ => (s j).nonneg i

/-- A lumped port of positive density `ρ` with specific enthalpy `H`, zero pressure,
speed and elevation. Its energy rate is the sum of the separate component contributions
with specific enthalpies `h`. As in the open first law, area times normal speed is
parametrized by the volume flow, independently of the kinetic term. -/
def IsPort (M h : Fin 2 → ℝ) (s : StreamFlow (Fin 2)) (ρ H : ℝ) : Prop :=
  0 < ρ ∧ portEnergyRate ρ 1 (rate M s / ρ) H 0 1 0 (0 : Fin 1 → ℝ) =
    ∑ i, s.massFlow M i * h i

private theorem port_iff (M h : Fin 2 → ℝ) (s : StreamFlow (Fin 2)) {ρ H : ℝ}
    (hρ : 0 < ρ) : IsPort M h s ρ H ↔ rate M s * H = ∑ i, s.massFlow M i * h i := by
  simp [IsPort, hρ, portEnergyRate_eq_massFlow hρ.ne', specificEnthalpy, mul_div_cancel₀ _ hρ.ne']

private theorem steady_balance (M h a b : Fin 2 → ℝ) (s t : Fin 2 → StreamFlow (Fin 2))
    (u v ρ : ℝ) (hs : ∀ j, IsPort M h (s j) ρ (a j)) (ht : ∀ j, IsPort M h (t j) ρ (b j))
    (hbal : (aggregate s).IsBalance (aggregate t) 0 0) :
    energyResidual ![u, -(u + v)] v (fun j => rate M (s j)) a (fun j => rate M (t j)) b = 0 := by
  have sum_energy (p : Fin 2 → StreamFlow (Fin 2)) (e : Fin 2 → ℝ)
      (hp : ∀ j, IsPort M h (p j) ρ (e j)) :
      ∑ j, rate M (p j) * e j = ∑ i, (aggregate p).flow i * M i * h i := by
    simp_rw [fun j => (port_iff M h (p j) (hp j).1).mp (hp j)]
    rw [Finset.sum_comm]
    simp only [aggregate, Finset.sum_mul, StreamFlow.massFlow]
  have heq : (aggregate s).flow = (aggregate t).flow := by
    funext i
    simpa only [Pi.zero_apply, add_zero, sub_eq_zero] using hbal i
  rw [energyResidual, Fin.sum_univ_two, sum_energy s a hs, sum_energy t b ht, heq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ProcessPorts.workOut]
  ring

/-- Each species supplies half the feed mass `r`. At zero rate the stream is zero and its
mass composition is absent. At a positive rate both mass fractions are one half. -/
def IsFeed (M : Fin 2 → ℝ) (r : ℝ) (s : StreamFlow (Fin 2)) : Prop :=
  (∀ i, s.massFlow M i = r / 2) ∧ rate M s = r ∧
    (r = 0 → s = StreamFlow.zero _ ∧ s.massComposition M = none) ∧
    (0 < r → s.massComposition M = some (fun _ => 1 / 2))

private theorem exists_feed (M h : Fin 2 → ℝ) (hM : ∀ i, 0 < M i) (r : ℝ) (hr : 0 ≤ r) :
    ∃ s, IsFeed M r s ∧ IsPort M h s 1 ((h 0 + h 1) / 2) := by
  let s : StreamFlow (Fin 2) :=
    ⟨fun i => r / 2 / M i, fun i => div_nonneg (div_nonneg hr zero_le_two) (hM i).le⟩
  have hm (i) : s.massFlow M i = r / 2 := div_mul_cancel₀ _ (hM i).ne'
  have hs : rate M s = r := by rw [rate, Fin.sum_univ_two, hm, hm, add_halves]
  refine ⟨s, ⟨hm, hs, ?_, ?_⟩, ?_⟩
  · intro hzero
    refine ⟨?_, s.massComposition_eq_none_of_sum_nonpos M (hs.trans hzero).le⟩
    simp [s, hzero, StreamFlow.zero]
  · intro hpos
    have htotal : 0 < s.total := by
      rw [StreamFlow.total, Fin.sum_univ_two]
      exact add_pos (div_pos (half_pos hpos) (hM 0)) (div_pos (half_pos hpos) (hM 1))
    rw [s.massComposition_eq_massFraction M hM htotal]
    congr 1
    funext i
    change s.massFlow M i / rate M s = 1 / 2
    rw [hm, hs, div_eq_iff hpos.ne']
    ring
  · rw [port_iff M h s zero_lt_one, hs, Fin.sum_univ_two, hm, hm]
    ring

/-- The hourly charge for feed, heat supplied to A and work supplied to B, respectively.
The same coefficient `c ∈ [0,1]` sets both prices. Rejected heat earns no credit. -/
def burden (c : Set.Icc (0 : ℝ) 1) (u v : ℝ) : ℝ := u + v + c.val * u + (1 - c.val) * v

/-- Burden per kg of P when both products have rate `(u + v) / 2` and their shares are
proportional to their masses. The account uses `u + v = 2`. -/
def intensity (c : Set.Icc (0 : ℝ) 1) (u v : ℝ) : ℝ :=
  let p := (u + v) / 2
  p / (p + p) * burden c u v / p

/-- **Balances and resource intensity of two biomass separation routes.** Fix positive molar
masses `M` and arbitrary unchanged component enthalpies `h`. For nonnegative dry feed rates
`u, v` totaling 2 kg/h, there are two feeds with equal component masses in each feed and
no composition at zero rate, two pure products each at `(u + v)/2 = 1` kg/h, and ports
of positive density. They satisfy the
aggregate species balance without generation or accumulation and the steady open first law
without mixing enthalpy, kinetic or potential transport, or moving-boundary work. A receives
`u` MJ/h of heat, B receives `v` MJ/h of shaft work, and the process rejects `u + v` MJ/h
of heat. Net heat in and shaft power out are both `-v` MJ/h.

Charging one unit per kg of feed, `c ∈ [0,1]` per MJ of heat supplied and `1 - c` per MJ
of work supplied, with no credit for heat rejection, gives `(1+c)u + (2-c)v` units per hour.
Under mass allocation the burden per kg of the main product is half this amount, `1+c` for
A alone and `2-c` for B alone. These are consequences of the stipulated account only.

Derived here. The allocation rule and numerical data are stipulations.

Source: ISO 14044:2006, *Environmental management: Life cycle assessment: Requirements and
guidelines*, §4.3.4 (allocation) (not read; unverified). -/
theorem resource_intensity_endpoints (M h : Fin 2 → ℝ) (u v : ℝ) (c : Set.Icc (0 : ℝ) 1)
    (hM : ∀ i, 0 < M i) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 2) :
    (∃ (s t : Fin 2 → StreamFlow (Fin 2)) (ρ : ℝ),
      (∀ j, IsFeed M (![u, v] j) (s j) ∧ IsPort M h (s j) ρ ((h 0 + h 1) / 2)) ∧
      (∀ j, (∀ i, (t j).massFlow M i = if j = i then 1 else 0) ∧
        rate M (t j) = (u + v) / 2 ∧ rate M (t j) = 1 ∧ IsPort M h (t j) ρ (h j)) ∧
      (aggregate s).IsBalance (aggregate t) 0 0 ∧
      energyResidual ![u, -(u + v)] v (fun j => rate M (s j)) (fun _ => (h 0 + h 1) / 2)
        (fun j => rate M (t j)) h = 0) ∧
    u - (u + v) = -v ∧ ProcessPorts.workOut v = -v ∧
    burden c u v = (1 + c.val) * u + (2 - c.val) * v ∧
    intensity c u v = burden c u v / 2 ∧
    intensity c 2 0 = 1 + c.val ∧ intensity c 0 2 = 2 - c.val := by
  have hhalf : (u + v) / 2 = 1 := by rw [huv, div_self two_ne_zero]
  refine ⟨?_, by ring, rfl, by unfold burden; ring, ?_, ?_, ?_⟩
  · have hr : ∀ j, 0 ≤ ![u, v] j := Fin.forall_fin_two.mpr ⟨hu, hv⟩
    obtain ⟨s, hs⟩ := Classical.axiomOfChoice fun j => exists_feed M h hM _ (hr j)
    let t (j : Fin 2) : StreamFlow (Fin 2) :=
      ⟨fun i => (if j = i then 1 else 0) / M i, fun i =>
        div_nonneg (by split <;> simp) (hM i).le⟩
    have ht (j i) : (t j).massFlow M i = if j = i then 1 else 0 :=
      div_mul_cancel₀ _ (hM i).ne'
    have ht1 (j) : rate M (t j) = 1 := by simp [rate, ht]
    have hp (j) : IsPort M h (t j) 1 (h j) := by
      rw [port_iff M h _ zero_lt_one, ht1]
      simp [ht, ite_mul]
    have hbal : (aggregate s).IsBalance (aggregate t) 0 0 := by
      intro i
      simp only [Pi.zero_apply, add_zero, sub_eq_zero]
      apply mul_right_cancel₀ (hM i).ne'
      simp only [aggregate, Finset.sum_mul]
      change ∑ j, (s j).massFlow M i = ∑ j, (t j).massFlow M i
      simp only [fun j => (hs j).1.1 i, ht]
      rw [Fin.sum_univ_two, ← add_div]
      exact hhalf.trans (by simp)
    exact ⟨s, t, 1, hs, fun j => ⟨ht j, (ht1 j).trans hhalf.symm, ht1 j, hp j⟩, hbal,
      steady_balance M h _ h s t u v 1 (fun j => (hs j).2) hp hbal⟩
  · simp only [intensity, hhalf]
    ring
  · norm_num [intensity, burden]
    ring
  · norm_num [intensity, burden]
    ring

end

end Domains.Chemistry.ProcessBalances.TwoRouteBalance
