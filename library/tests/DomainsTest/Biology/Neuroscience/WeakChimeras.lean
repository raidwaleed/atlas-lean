/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.WeakChimeras
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# Tests: weak chimeras and isotropy of angular frequencies

Three uncoupled oscillators with the angular frequencies `‖z_k‖ ^ 2` and the group of all
permutations: a periodic orbit that is a weak chimera, and the synchronous periodic orbit, which is
not one.
-/

open WantedExt.Biology.WeakChimerasWanted Filter
open scoped Topology

-- Uncoupled oscillators whose angular frequency is the square of the modulus.
private noncomputable def F (z : OscillatorState 3) (k : Fin 3) : ℂ :=
  Complex.I * ((‖(z k : ℂ)‖ ^ 2 : ℝ) : ℂ)

private lemma norm_rot (r t : ℝ) : ‖Complex.exp (Complex.I * ((r : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (r : ℂ) * (t : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

-- The flow that solves `ż_k = z_k F_k(z)`.
private noncomputable def flow : Flow ℝ (OscillatorState 3) where
  toFun t z k := ⟨(z k : ℂ) * Complex.exp (Complex.I * ((‖(z k : ℂ)‖ ^ 2 : ℝ) : ℂ) * (t : ℂ)),
    mul_ne_zero (z k).2 (Complex.exp_ne_zero _)⟩
  cont' := by
    refine continuous_pi fun k => Continuous.subtype_mk ?_ _
    have h : Continuous fun p : ℝ × OscillatorState 3 => (p.2 k : ℂ) :=
      continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd)
    exact h.mul (Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (h.norm.pow 2))).mul
        (Complex.continuous_ofReal.comp continuous_fst)))
  map_add' s t z := by
    funext k
    ext
    simp only [norm_mul, norm_rot, mul_one]
    rw [mul_assoc (z k : ℂ), ← Complex.exp_add]
    push_cast
    ring_nf
  map_zero' z := by
    funext k
    ext
    simp

-- The orbit of the configuration `a` with positive real entries.
private noncomputable def orbit (a : Fin 3 → ℝ) (ha : ∀ k, 0 < a k) (θ : ℝ) : OscillatorState 3 :=
  fun k => ⟨(a k : ℂ) * Complex.exp (Complex.I * ((a k ^ 2 : ℝ) : ℂ) * (θ : ℂ)),
    mul_ne_zero (by exact_mod_cast (ha k).ne') (Complex.exp_ne_zero _)⟩

private lemma norm_orbit (a : Fin 3 → ℝ) (ha : ∀ k, 0 < a k) (θ : ℝ) (k : Fin 3) :
    ‖(orbit a ha θ k : ℂ)‖ = a k := by
  simp only [orbit, norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (ha k)]

private lemma flow_orbit (a : Fin 3 → ℝ) (ha : ∀ k, 0 < a k) (t θ : ℝ) :
    flow t (orbit a ha θ) = orbit a ha (θ + t) := by
  funext k
  ext
  change (orbit a ha θ k : ℂ) * Complex.exp (Complex.I * ((‖(orbit a ha θ k : ℂ)‖ ^ 2 : ℝ) : ℂ) *
    (t : ℂ)) = _
  rw [norm_orbit]
  simp only [orbit]
  rw [mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private lemma frequency_orbit (a : Fin 3 → ℝ) (ha : ∀ k, 0 < a k) (θ : ℝ) (ω : Fin 3 → ℝ) :
    HasAngularFrequency F flow (orbit a ha θ) ω ↔ ω = fun k => a k ^ 2 := by
  have h (t : ℝ) (k : Fin 3) : (F (flow t (orbit a ha θ)) k).im = a k ^ 2 := by
    rw [flow_orbit, F, norm_orbit, Complex.I_mul_im, Complex.ofReal_re]
  have hlim (k : Fin 3) : Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T,
      (F (flow t (orbit a ha θ)) k).im) / T) atTop (𝓝 (a k ^ 2)) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
    simp only [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  constructor
  · exact fun hω => funext fun k => tendsto_nhds_unique (hω.2 k) (hlim k)
  · rintro rfl
    refine ⟨fun k T _ => ?_, hlim⟩
    simp only [h]
    exact intervalIntegrable_const

-- The weak chimeras of this system for the group of all permutations of the three oscillators.
private noncomputable def chimera : Set (OscillatorState 3) → Prop :=
  (weakChimera 3 (by norm_num) ⊤ (fun i j => ⟨⟨Equiv.swap i j, trivial⟩, Equiv.swap_apply_left i j⟩)
    F (continuous_pi fun k => continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_subtype_val.comp (continuous_apply k)).norm.pow 2))) flow
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun z k t => by
      have h1 : ‖(flow t z k : ℂ)‖ = ‖(z k : ℂ)‖ := by
        change ‖(z k : ℂ) * Complex.exp _‖ = _
        rw [norm_mul, norm_rot, mul_one]
      have h2 : HasDerivAt (fun s : ℝ => Complex.I * ((‖(z k : ℂ)‖ ^ 2 : ℝ) : ℂ) * (s : ℂ))
          (Complex.I * ((‖(z k : ℂ)‖ ^ 2 : ℝ) : ℂ) * 1) t :=
        (HasDerivAt.ofReal_comp (hasDerivAt_id t)).const_mul _
      refine (h2.cexp.const_mul (z k : ℂ)).congr_deriv ?_
      rw [F, h1, mul_one, ← mul_assoc]
      rfl)).val

/-- The periodic orbit of `(1, 1, 2)` is a weak chimera. Its angular frequency vector is
`(1, 1, 4)`, which the exchange of the first two oscillators fixes and the exchange of the first and
the third does not. -/
example : chimera (Set.range (orbit ![1, 1, 2] (by intro k; fin_cases k <;> norm_num))) := by
  set a : Fin 3 → ℝ := ![1, 1, 2] with ha'
  have ha : ∀ k, 0 < a k := by
    intro k
    fin_cases k <;> norm_num [a]
  change chimera (Set.range (orbit a ha))
  have hcont : Continuous (orbit a ha) := by
    refine continuous_pi fun k => Continuous.subtype_mk ?_ _
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hper (m : ℕ) (θ : ℝ) : orbit a ha (θ + m * (2 * Real.pi)) = orbit a ha θ := by
    funext k
    ext
    obtain ⟨q, hq⟩ : ∃ q : ℕ, a k ^ 2 = q := by
      fin_cases k
      · exact ⟨1, by norm_num [a]⟩
      · exact ⟨1, by norm_num [a]⟩
      · exact ⟨4, by norm_num [a]⟩
    simp only [orbit, hq]
    rw [← Complex.exp_periodic.nat_mul (q * m) (Complex.I * ((q : ℝ) : ℂ) * (θ : ℂ))]
    congr 2
    push_cast
    ring
  refine ⟨?_, isConnected_range hcont, ?_, ?_, ?_⟩
  · refine Function.Periodic.compact_of_continuous (c := 2 * Real.pi) (fun θ => ?_) (by positivity)
      hcont
    simpa using hper 1 θ
  · rintro _ ⟨θ, rfl⟩ ε hε T hT
    obtain ⟨m, hm⟩ := exists_nat_ge (T / (2 * Real.pi))
    refine ⟨1, one_pos, fun _ => orbit a ha θ, fun _ => m * (2 * Real.pi), rfl, rfl,
      fun _ _ => Set.mem_range_self θ, fun _ _ => ⟨(div_le_iff₀ (by positivity)).1 hm, ?_⟩⟩
    rw [flow_orbit, hper, dist_self]
    exact hε
  · rintro t _ ⟨θ, rfl⟩
    exact ⟨θ + t, (flow_orbit a ha t θ).symm⟩
  · rintro _ ⟨θ, rfl⟩ ω hω
    rw [(frequency_orbit a ha θ ω).1 hω]
    constructor
    · rw [bot_lt_iff_ne_bot, ne_eq, Subgroup.eq_bot_iff_forall]
      intro h
      have h1 := h ⟨Equiv.swap 0 1, trivial⟩ (by
        funext k
        change a ((Equiv.swap (0 : Fin 3) 1).symm k) ^ 2 = a k ^ 2
        have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
        fin_cases k <;> simp [a, h2])
      have h2 := congrArg (fun γ : (⊤ : Subgroup (Equiv.Perm (Fin 3))) =>
        (γ : Equiv.Perm (Fin 3)) 0) h1
      simp at h2
    · rw [lt_top_iff_ne_top, ne_eq, Subgroup.eq_top_iff']
      intro h
      have h1 := congrFun (h ⟨Equiv.swap 0 2, trivial⟩) 0
      change a ((Equiv.swap (0 : Fin 3) 2).symm 0) ^ 2 = a 0 ^ 2 at h1
      norm_num [a] at h1

/-- The synchronous periodic orbit of `(1, 1, 1)` is not a weak chimera, since its angular
frequencies are all equal. -/
example : ¬ chimera (Set.range (orbit (fun _ => 1) fun _ => one_pos)) := by
  intro h
  obtain ⟨-, i, j, hij⟩ := exists_eq_and_exists_ne_of_weakChimera h (Set.mem_range_self 0)
    ((frequency_orbit _ _ 0 _).2 rfl)
  exact hij rfl
