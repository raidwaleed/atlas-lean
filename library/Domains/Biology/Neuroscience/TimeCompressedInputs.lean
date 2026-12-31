/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ConstantDriveCharge
public import Domains.Biology.Neuroscience.LeakyPulse
public import Domains.Biology.Neuroscience.QuadraticShooting

/-!
# **Time-compressed input pulses and firing threshold**

The compression $I_\varepsilon(t)=I(t/\varepsilon)/\varepsilon$ preserves injected charge.
The leaky voltage fires when it first reaches one; the quadratic voltage fires when it diverges
to positive infinity in finite time. These distinct firing conventions determine whether the
critical compression itself fires.

Source: [C. Börgers, J. Li and N. Kopell, *Approximate, not perfect synchrony maximizes the
downstream effectiveness of excitatory neuronal ensembles* (§§2.1–2.2 and 3.1–3.3,
Lemmas 1–4 and Theorems 1–2)][borgers2014synchrony], as described in the roadmap.
-/

public section

open Set Filter MeasureTheory
open scoped Topology
open Domains.Biology.Neuroscience.ConstantDriveCharge
open Domains.Biology.Neuroscience.QuadraticShooting
open Domains.Biology.Neuroscience.LeakyPulse
open MathlibExt.Biology.Biophysics.IntegrateAndFire.Frequency (lifPeriod)

namespace Domains.Biology.Neuroscience.TimeCompressedInputs

private theorem firstHit_iff {v : ℝ → ℝ} {m : ℝ} (hc : ContinuousOn v (Ici 0))
    (h0 : v 0 = 0) (hm : IsGreatest (v '' Ici 0) m) : (∃ T, FirstUnitHit v T) ↔ 1 ≤ m := by
  constructor
  · rintro ⟨T, ht, heq, _⟩
    exact heq ▸ hm.2 (mem_image_of_mem v ht.le)
  · intro h
    have reach {t : ℝ} (ht : 0 ≤ t) (hvt : 1 ≤ v t) : ∃ r ∈ Icc 0 t, v r = 1 :=
      intermediate_value_Icc ht (hc.mono Icc_subset_Ici_self) ⟨by rw [h0]; norm_num, hvt⟩
    obtain ⟨z, hz, hzm⟩ := hm.1
    obtain ⟨r, hr, hvr⟩ := reach hz (hzm ▸ h)
    set A := Ici 0 ∩ v ⁻¹' {1}
    have hcl : IsClosed A := hc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
    have hmin := hcl.isLeast_csInf ⟨r, hr.1, hvr⟩ ⟨0, fun _ hx => hx.1⟩
    have ht0 : 0 ≤ sInf A := hmin.1.1
    have heq : v (sInf A) = 1 := hmin.1.2
    refine ⟨sInf A, lt_of_le_of_ne ht0 (fun e => by simp [← e, h0] at heq), heq, ?_⟩
    intro t ht
    by_contra! hgt
    obtain ⟨s, hs, hvs⟩ := reach ht.1 hgt
    exact (hs.2.trans_lt ht.2).not_ge (hmin.2 ⟨hs.1, hvs⟩)

end Domains.Biology.Neuroscience.TimeCompressedInputs

namespace WantedExt.Biology.Neuroscience.TimeCompressedInputs

open Domains.Biology.Neuroscience.TimeCompressedInputs (firstHit_iff)

/-- **Time-compressed input pulses and firing threshold.** Let $I$ be continuous and nonnegative
on $[0,\infty)$, with $I(t)\to0$ at infinity, integrable charge $q=\int_0^\infty I(t)\,dt>0$,
and let $I_\varepsilon(t)=\varepsilon^{-1}I(t/\varepsilon)$ for $\varepsilon>0$. Each compressed
pulse has charge $q$. Time constants $\tau$ are strictly positive.

The unreset leaky trajectory starts at zero and satisfies $v'=-v/\tau+I_\varepsilon$ on
$[0,\infty)$, with a right derivative at zero. It scales as
$v_\varepsilon(t,\tau)=v_1(t/\varepsilon,\tau/\varepsilon)$. Its attained maximum over
nonnegative times strictly decreases with $\varepsilon$, tending to $q$ as $\varepsilon\to0^+$
and to zero as $\varepsilon\to\infty$. A spike means the trajectory first reaches $1$, before any
reset. When $q>1$ this happens exactly for $0<\varepsilon\le\varepsilon_0$ for a positive
$\varepsilon_0$; when $q\le1$ it never happens.

The quadratic trajectory starts at zero and satisfies $v'=-v(1-v)/\tau+I_\varepsilon$ on its
maximal forward interval, with a right derivative at zero. Its right endpoint is either infinite,
or a positive real time at which the trajectory tends to $+\infty$ from the left (a spike).
Its extended-real supremum on that interval is $M_\varepsilon$, equal to $+\infty$ exactly
when it blows up. When $q>1$, some positive $\varepsilon_0$ separates $M_\varepsilon=+\infty$
for $0<\varepsilon<\varepsilon_0$, $M_{\varepsilon_0}=1$, and $M_\varepsilon<1$ for
$\varepsilon>\varepsilon_0$. When $q\le1$, $M_\varepsilon<1$ for every positive compression.

For constant drive $1/\Delta$ with $\Delta>0$, the leaky trajectory from zero solves
$v'=-v/\tau+1/\Delta$. Its first threshold hit exists exactly when $\Delta<\tau$, and then
occurs at $T_\Delta=\tau\log((\tau/\Delta)/(\tau/\Delta-1))$. The charge $T_\Delta/\Delta$
equals $\varphi(\tau/\Delta)$, where $\varphi(s)=s\log(s/(s-1))$ decreases strictly on $s>1$;
the charge therefore increases strictly with $\Delta$ on $0<\Delta<\tau$.

Source: C. Börgers, J. Li and N. Kopell, *Approximate, not perfect synchrony maximizes the
downstream effectiveness of excitatory neuronal ensembles*, J. Math. Neurosci. 4 (2014), 10,
[doi:10.1186/2190-8567-4-10](https://doi.org/10.1186/2190-8567-4-10), §§2.1–2.2
(Eqs. (1)–(2), (6)–(8), (14)–(15)) and §§3.1–3.3 (Eqs. (18)–(22), Lemma 2 and Theorems 1–2). -/
public theorem timeCompressedInputFiringThreshold (I : ℝ → ℝ)
    (hcontinuous : ContinuousOn I (Ici 0)) (hnonneg : ∀ t ≥ 0, 0 ≤ I t)
    (hdecay : Tendsto I atTop (𝓝 0)) (hintegrable : IntegrableOn I (Ioi 0))
    (hcharge : 0 < ∫ t in Ioi 0, I t) :
    let q := ∫ t in Ioi 0, I t
    let compressed (ε t : ℝ) := ε⁻¹ * I (t / ε)
    let firstHit (v : ℝ → ℝ) (T : ℝ) :=
      0 < T ∧ v T = 1 ∧ ∀ t ∈ Ico 0 T, v t < 1
    (∀ ε : ℝ, 0 < ε → IntegrableOn (compressed ε) (Ioi 0) ∧
      (∫ t in Ioi 0, compressed ε t) = q) ∧
    (∃ v : ℝ → ℝ → ℝ → ℝ, ∃ peak : ℝ → ℝ → ℝ,
      (∀ ε τ : ℝ, 0 < ε → 0 < τ →
        v ε τ 0 = 0 ∧
        (∀ t ≥ 0, HasDerivWithinAt (v ε τ) (-(v ε τ t) / τ + compressed ε t) (Ici 0) t) ∧
        IsGreatest (v ε τ '' Ici 0) (peak ε τ) ∧
        ∀ t ≥ 0, v ε τ t = v 1 (τ / ε) (t / ε)) ∧
      ∀ τ : ℝ, 0 < τ →
        StrictAntiOn (fun ε => peak ε τ) (Ioi 0) ∧
        Tendsto (fun ε => peak ε τ) (𝓝[>] 0) (𝓝 q) ∧
        Tendsto (fun ε => peak ε τ) atTop (𝓝 0) ∧
        (1 < q → ∃ ε₀ > 0, ∀ ε > 0,
          (∃ T, firstHit (v ε τ) T) ↔ ε ≤ ε₀) ∧
        (q ≤ 1 → ∀ ε > 0, ¬ ∃ T, firstHit (v ε τ) T)) ∧
    (∀ τ : ℝ, 0 < τ → ∃ v : ℝ → ℝ → ℝ, ∃ endTime : ℝ → WithTop ℝ,
      let times (ε : ℝ) : Set ℝ := {t | 0 ≤ t ∧ (t : WithTop ℝ) < endTime ε}
      let peak (ε : ℝ) : EReal := sSup ((fun t => (v ε t : EReal)) '' times ε)
      (∀ ε : ℝ, 0 < ε →
        (0 : WithTop ℝ) < endTime ε ∧ v ε 0 = 0 ∧
        (∀ t ∈ times ε,
          HasDerivWithinAt (v ε) (-(v ε t * (1 - v ε t)) / τ + compressed ε t) (times ε) t) ∧
        (∀ T : ℝ, endTime ε = (T : WithTop ℝ) → Tendsto (v ε) (𝓝[<] T) atTop) ∧
        (peak ε = ⊤ ↔ endTime ε ≠ ⊤)) ∧
      (1 < q → ∃ ε₀ > 0, peak ε₀ = 1 ∧
        (∀ ε ∈ Ioo 0 ε₀, peak ε = ⊤) ∧ ∀ ε > ε₀, peak ε < 1) ∧
      (q ≤ 1 → ∀ ε > 0, peak ε < 1)) ∧
    (let φ (s : ℝ) := s * Real.log (s / (s - 1))
     StrictAntiOn φ (Ioi 1) ∧
     ∀ τ : ℝ, 0 < τ →
       StrictMonoOn (fun Δ => φ (τ / Δ)) (Ioo 0 τ) ∧
       ∀ Δ : ℝ, 0 < Δ →
         let v (t : ℝ) := τ / Δ - (τ / Δ) * Real.exp (-t / τ)
         v 0 = 0 ∧
         (∀ t ≥ 0, HasDerivWithinAt v (-(v t) / τ + 1 / Δ) (Ici 0) t) ∧
         ((∃ T, firstHit v T) ↔ Δ < τ) ∧
         (Δ < τ →
           let T := τ * Real.log ((τ / Δ) / (τ / Δ - 1))
           firstHit v T ∧ T / Δ = φ (τ / Δ))) := by
  refine ⟨fun _ hε => compressed_charge hintegrable hε, ?_, ?_, firingCharge_strictAntiOn, ?_⟩
  · choose M hM using fun (τ : ℝ) (hτ : 0 < τ) =>
      leaky_threshold hcontinuous hnonneg hdecay hintegrable hcharge hτ
    classical
    refine ⟨voltage I, fun ε τ => if hτ : 0 < τ then M τ hτ ε else 0, ?_, ?_⟩
    · intro ε τ hε hτ
      obtain ⟨h0, hsol⟩ := voltage_solution hcontinuous hε hτ
      exact ⟨h0, fun t ht => (hsol t ht).1, by simpa only [dite_eq_left hτ] using (hM τ hτ).1 ε hε,
        fun t ht => (hsol t ht).2⟩
    · intro τ hτ
      simp only [dite_eq_left hτ]
      obtain ⟨hg, ha, hl, hr, hh, hsub⟩ := hM τ hτ
      have hit (ε : ℝ) (hε : 0 < ε) : (∃ T, FirstUnitHit (voltage I ε τ) T) ↔ 1 ≤ M τ hτ ε := by
        obtain ⟨h0, hsol⟩ := voltage_solution hcontinuous hε hτ
        exact firstHit_iff (fun t ht => (hsol t ht).1.continuousWithinAt) h0 (hg ε hε)
      refine ⟨ha, hl, hr, ?_, fun hle ε hε hev => (hsub hle ε hε).not_ge ((hit ε hε).mp hev)⟩
      intro hgt
      obtain ⟨s, ⟨hs, _, hiff⟩, _⟩ := hh hgt
      exact ⟨s, hs, fun ε hε => (hit ε hε).trans (hiff ε hε)⟩
  · intro τ hτ
    obtain ⟨v, E, hv, hh, hsub⟩ := quadratic_threshold hcontinuous hnonneg hdecay hintegrable hτ
    refine ⟨v, E, fun ε hε => ?_, hh, hsub⟩
    obtain ⟨⟨he, h0, hdv, hb⟩, hp⟩ := hv ε hε
    exact ⟨he, h0, hdv, hb, hp⟩
  · intro τ hτ
    refine ⟨driveCharge_strictMonoOn hτ, fun Δ hΔ => ?_⟩
    obtain ⟨h0, hdv, hhit, hT⟩ := constantDrive_threshold hτ hΔ
    delta lifPeriod FirstUnitHit driveVoltage firingCharge at hT
    exact ⟨h0, fun t _ => (hdv t).hasDerivWithinAt, hhit, by simpa only [sub_zero] using hT⟩

end WantedExt.Biology.Neuroscience.TimeCompressedInputs
