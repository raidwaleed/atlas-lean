/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.PulseCoupledOscillators
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.Fin.Tuple

/-!
# The return map of pulse-coupled oscillators

Sort the distinct phases, giving each oscillator a rank starting at zero. A firing without
absorption adds one to every rank modulo the number of classes. The surviving phases also
determine the pre-firing configuration: the old minimum was zero, so its advanced phase
recovers the common time shift.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.PulseCoupledReturnMapWanted

open WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted

/-- Configurations with precisely the prescribed phase classes, just after class `c₀` fired. -/
def firingSection {N K : ℕ} (part : Fin N → Fin K) (c₀ : Fin K) : Set (Fin N → ℝ) :=
  {φ | (∀ i, part i = c₀ → φ i = 0) ∧
    (∀ i, part i ≠ c₀ → φ i ∈ Set.Ioo 0 1) ∧
    (∀ i j, φ i = φ j ↔ part i = part j)}

/-- Advance the population through `K` firings. -/
noncomputable def returnMap {N : ℕ} (f g : ℝ → ℝ) (s : ℕ → ℝ) (K : ℕ) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  (fire (N := N) f g s)^[K]

/-- The part of the firing section on which all classes remain distinct for `K` firings. -/
def noAbsorptionSet {N K : ℕ} (f g : ℝ → ℝ) (s : ℕ → ℝ)
    (part : Fin N → Fin K) (c₀ : Fin K) : Set (Fin N → ℝ) :=
  {φ ∈ firingSection part c₀ |
    ∀ t : ℕ, 1 ≤ t → t ≤ K →
      Set.ncard (Set.range ((fire (N := N) f g s)^[t] φ)) = K}

private def Profile {n : ℕ} (v : Fin (n + 1) → ℝ) : Prop :=
  StrictMono v ∧ v 0 = 0 ∧ ∀ j, v j < 1

private theorem section_profile {N n : ℕ} {p : Fin N → Fin (n + 1)}
    (hp : Function.Surjective p) {c : Fin (n + 1)} {φ : Fin N → ℝ}
    (hφ : φ ∈ firingSection p c) :
    ∃ (r : Fin N → Fin (n + 1)) (v : Fin (n + 1) → ℝ),
      Function.Surjective r ∧ Profile v ∧ φ = v ∘ r := by
  classical
  obtain ⟨hz, hb, he⟩ := hφ
  let a := Set.rangeFactorization φ ∘ Function.surjInv hp
  have ha (j) : p (Function.surjInv hp j) = j := Function.surjInv_eq hp j
  have hbij : Function.Bijective a := by
    constructor
    · intro i j hij
      simpa only [ha] using (he _ _).mp (congrArg Subtype.val hij)
    · rintro ⟨_, i, rfl⟩
      exact ⟨p i, Subtype.ext ((he _ _).mpr (ha _))⟩
  let e := Fintype.orderIsoFinOfCardEq (Set.range φ)
    ((Fintype.card_congr (Equiv.ofBijective a hbij)).symm.trans (Fintype.card_fin _))
  let v (j) : ℝ := e j
  let r := e.symm ∘ Set.rangeFactorization φ
  have hr : Function.Surjective r := e.symm.surjective.comp Set.rangeFactorization_surjective
  have hv : StrictMono v := fun _ _ h => e.strictMono h
  have hval (i) : v (r i) = φ i := congrArg Subtype.val (e.apply_symm_apply _)
  have hbounds (j) : 0 ≤ v j ∧ v j < 1 := by
    obtain ⟨i, rfl⟩ := hr j
    rw [hval]
    by_cases hi : p i = c
    · simp [hz i hi]
    · exact ⟨(hb i hi).1.le, (hb i hi).2⟩
  obtain ⟨i, hi⟩ := hp c
  refine ⟨r, v, hr, ⟨hv, le_antisymm ?_ (hbounds 0).1, fun j => (hbounds j).2⟩,
    funext fun j => (hval j).symm⟩
  exact (hv.monotone (Fin.zero_le (r i))).trans_eq ((hval i).trans (hz i hi))

private theorem state_mono {f g : ℝ → ℝ} (h : StateFunction f g) :
    StrictMonoOn f (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) h.contDiffOn.continuousOn
  intro x hx
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact h.deriv_pos x (interior_subset hx)

private def groupSize {N n : ℕ} (r : Fin N → Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun i => r i = Fin.last n).card

private noncomputable def afterPulse {n : ℕ} (f g : ℝ → ℝ) (σ : ℝ) (v : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : ℝ :=
  if j = Fin.last n ∨ 1 ≤ f (v j + (1 - v (Fin.last n))) + σ then 0
  else g (f (v j + (1 - v (Fin.last n))) + σ)

private theorem fire_profile {N n : ℕ} [Nonempty (Fin N)] (f g : ℝ → ℝ) (s : ℕ → ℝ)
    {r : Fin N → Fin (n + 1)} (hr : Function.Surjective r) {v : Fin (n + 1) → ℝ}
    (hv : Profile v) : fire f g s (v ∘ r) = afterPulse f g (s (groupSize r)) v ∘ r := by
  classical
  obtain ⟨m, hm⟩ := hr (Fin.last n)
  have hmax : (⨆ i, v (r i)) = v (Fin.last n) := by
    apply le_antisymm (ciSup_le fun i => hv.1.monotone (Fin.le_last (r i)))
    apply le_ciSup_of_le ⟨v (Fin.last n), Set.forall_mem_range.mpr fun i =>
      hv.1.monotone (Fin.le_last (r i))⟩ m
    rw [hm]
  have htop (i) : v (r i) + (1 - v (Fin.last n)) = 1 ↔ r i = Fin.last n := by
    rw [← hv.1.injective.eq_iff]
    constructor <;> intro h <;> linarith
  funext i
  delta fire
  simp only [Function.comp_apply, hmax, htop, afterPulse, groupSize]

private theorem separated_pulses {N n : ℕ} [Nonempty (Fin N)] {f g : ℝ → ℝ} {s : ℕ → ℝ}
    {r : Fin N → Fin (n + 1)} (hr : Function.Surjective r) {v : Fin (n + 1) → ℝ}
    (hv : Profile v) (hc : (Set.range (fire f g s (v ∘ r))).ncard = n + 1) :
    Function.Injective (afterPulse f g (s (groupSize r)) v) := by
  rw [fire_profile f g s hr hv, hr.range_comp, ← Set.image_univ] at hc
  apply Set.injOn_univ.mp ((Set.ncard_image_iff (Set.finite_univ)).mp ?_)
  simpa using hc

private theorem advanced_mem {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : Profile v) (j) :
    v j + (1 - v (Fin.last n)) ∈ Set.Icc 0 1 := by
  have hlo := hv.1.monotone (Fin.zero_le j)
  have hhi := hv.1.monotone (Fin.le_last j)
  rw [hv.2.1] at hlo
  exact ⟨by linarith [hv.2.2 (Fin.last n)], by linarith⟩

private theorem surviving_pulse {n : ℕ} {f g : ℝ → ℝ} (hfg : StateFunction f g)
    {σ : ℝ} (hσ : 0 < σ) {v : Fin (n + 1) → ℝ} (hv : Profile v)
    (hu : Function.Injective (afterPulse f g σ v)) {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    afterPulse f g σ v j ∈ Set.Ioo 0 1 ∧
      f (afterPulse f g σ v j) = f (v j + (1 - v (Fin.last n))) + σ ∧
      g (f (afterPulse f g σ v j) - σ) = v j + (1 - v (Fin.last n)) := by
  have ht : afterPulse f g σ v (Fin.last n) = 0 := by simp [afterPulse]
  have hn : afterPulse f g σ v j ≠ 0 := fun h => hj (hu (h.trans ht.symm))
  have hlt : f (v j + (1 - v (Fin.last n))) + σ < 1 := by
    by_contra! h
    exact hn (by simp [afterPulse, h])
  have ha := advanced_mem hv j
  have hflo := (state_mono hfg).monotoneOn (Set.left_mem_Icc.mpr zero_le_one) ha ha.1
  rw [hfg.map_zero] at hflo
  have hy : f (v j + (1 - v (Fin.last n))) + σ ∈ Set.Icc 0 1 := ⟨by linarith, hlt.le⟩
  have hval : afterPulse f g σ v j = g (f (v j + (1 - v (Fin.last n))) + σ) := by
    simp [afterPulse, hj, hlt.not_ge]
  have hfy := hfg.f_g _ hy
  have hb := hfg.inv_mem _ hy
  rw [hval] at hn ⊢
  refine ⟨⟨lt_of_le_of_ne hb.1 hn.symm, lt_of_le_of_ne hb.2 ?_⟩, hfy, ?_⟩
  · intro he
    rw [he, hfg.map_one] at hfy
    exact hlt.ne' hfy
  · rw [hfy, add_sub_cancel_right, hfg.g_f _ ha]

private theorem profile_step {N n : ℕ} [Nonempty (Fin N)] {f g : ℝ → ℝ}
    (hfg : StateFunction f g) {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    {r : Fin N → Fin (n + 1)} (hr : Function.Surjective r) {v : Fin (n + 1) → ℝ}
    (hv : Profile v) (hc : (Set.range (fire f g s (v ∘ r))).ncard = n + 1) :
    ∃ w, Profile w ∧ fire f g s (v ∘ r) = w ∘ (fun i => r i + 1) ∧
      ∀ j ≠ Fin.last n, g (f (w (j + 1)) - s (groupSize r)) = v j + (1 - v (Fin.last n)) := by
  let u := afterPulse f g (s (groupSize r)) v
  obtain ⟨m, hm⟩ := hr (Fin.last n)
  have hσ := hs (groupSize r)
    (Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩)
  have hsurv {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :=
    surviving_pulse hfg hσ hv (separated_pulses hr hv hc) hj
  let w : Fin (n + 1) → ℝ := Fin.cons 0 (fun j => u j.castSucc)
  have hw (j : Fin (n + 1)) : w (j + 1) = u j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [w, u, afterPulse]
    · simp [w]
  refine ⟨w, ⟨Fin.strictMono_cons.mpr ⟨fun j => (hsurv (Fin.castSucc_lt_last j).ne).1.1,
    ?_⟩, rfl, ?_⟩, ?_, fun j hj => (congrArg (fun x => g (f x - s (groupSize r))) (hw j)).trans
      (hsurv hj).2.2⟩
  · intro i j hij
    have hi := hsurv (Fin.castSucc_lt_last i).ne
    have hj := hsurv (Fin.castSucc_lt_last j).ne
    apply ((state_mono hfg).lt_iff_lt (Set.Ioo_subset_Icc_self hi.1)
      (Set.Ioo_subset_Icc_self hj.1)).mp
    rw [hi.2.1, hj.2.1]
    exact add_lt_add_left ((state_mono hfg) (advanced_mem hv _) (advanced_mem hv _)
      (add_lt_add_left (hv.1 (Fin.castSucc_lt_castSucc_iff.mpr hij)) _)) _
  · intro j
    exact Fin.cases zero_lt_one (fun i => (hsurv (Fin.castSucc_lt_last i).ne).1.2) j
  · rw [fire_profile f g s hr hv]
    exact funext fun i => (hw (r i)).symm

private theorem profile_fire_inj {N n : ℕ} [Nonempty (Fin N)] (hn : 0 < n) {f g : ℝ → ℝ}
    (hfg : StateFunction f g) {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    {r q : Fin N → Fin (n + 1)} (hr : Function.Surjective r) (hq : Function.Surjective q)
    {v z : Fin (n + 1) → ℝ} (hv : Profile v) (hz : Profile z)
    (hc : (Set.range (fire f g s (v ∘ r))).ncard = n + 1)
    (he : fire f g s (v ∘ r) = fire f g s (z ∘ q)) : v ∘ r = z ∘ q := by
  obtain ⟨w, hw, h1, hrec⟩ := profile_step hfg hs hr hv hc
  obtain ⟨u, hu, h2, hrec'⟩ := profile_step hfg hs hq hz (he ▸ hc)
  have hcomp := h1.symm.trans (he.trans h2)
  have hrr := (Equiv.addRight (1 : Fin (n + 1))).surjective.comp hr
  have hqq := (Equiv.addRight (1 : Fin (n + 1))).surjective.comp hq
  have hwu : w = u := (hw.1.range_inj_of_wellFoundedLT hu.1).mp
    ((hrr.range_comp w).symm.trans ((congrArg Set.range hcomp).trans (hqq.range_comp u)))
  subst u
  have hrq : r = q := funext fun i => add_right_cancel (hw.1.injective (congrFun hcomp i))
  subst q
  have hshift (j) (hj : j ≠ Fin.last n) := (hrec j hj).symm.trans (hrec' j hj)
  have hzero : (0 : Fin (n + 1)) ≠ Fin.last n :=
    fun h => (Nat.ne_of_gt hn) (congrArg Fin.val h).symm
  have hmax := hshift 0 hzero
  rw [hv.2.1, hz.2.1] at hmax
  have hval : v = z := by
    funext j
    by_cases hj : j = Fin.last n
    · rw [hj]
      linarith
    · linarith [hshift j hj]
  rw [hval]

open Fin.NatCast

private theorem orbit_profile {N n : ℕ} [Nonempty (Fin N)] {f g : ℝ → ℝ}
    (hfg : StateFunction f g) {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    {r : Fin N → Fin (n + 1)} (hr : Function.Surjective r) {v : Fin (n + 1) → ℝ}
    (hv : Profile v) (t : ℕ)
    (hc : ∀ k, 1 ≤ k → k ≤ t → (Set.range ((fire f g s)^[k] (v ∘ r))).ncard = n + 1) :
    ∃ w, Profile w ∧ (fire f g s)^[t] (v ∘ r) = w ∘ (fun i => r i + (t : Fin (n + 1))) := by
  induction t with
  | zero => exact ⟨v, hv, by simp⟩
  | succ t ih =>
    obtain ⟨u, hu, he⟩ := ih (fun k hk hkt => hc k hk (by omega))
    have hcard := hc (t + 1) (by omega) le_rfl
    rw [Function.iterate_succ_apply', he] at hcard ⊢
    have hrot : Function.Surjective (fun i => r i + (t : Fin (n + 1))) :=
      (Equiv.addRight (t : Fin (n + 1))).surjective.comp hr
    obtain ⟨w, hw, hstep, _⟩ := profile_step hfg hs hrot hu hcard
    exact ⟨w, hw, by simpa [add_assoc] using hstep⟩

private theorem section_replace {N n : ℕ} {p r : Fin N → Fin (n + 1)} {c : Fin (n + 1)}
    {v w : Fin (n + 1) → ℝ} (hv : Profile v) (hw : Profile w)
    (hz : v ∘ r ∈ firingSection p c) : w ∘ r ∈ firingSection p c := by
  obtain ⟨h0, hb, he⟩ := hz
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j => ?_⟩
  · exact (congrArg w (hv.1.injective ((h0 i hi).trans hv.2.1.symm))).trans hw.2.1
  · have hpos : v 0 < v (r i) := hv.2.1.symm ▸ (hb i hi).1
    exact ⟨hw.2.1 ▸ hw.1 (hv.1.lt_iff_lt.mp hpos), hw.2.2 _⟩
  · exact hw.1.injective.eq_iff.trans (hv.1.injective.eq_iff.symm.trans (he i j))

private theorem orbit_inj {N n : ℕ} [Nonempty (Fin N)] (hn : 0 < n) {f g : ℝ → ℝ}
    (hfg : StateFunction f g) {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    {p : Fin N → Fin (n + 1)} (hp : Function.Surjective p) {c : Fin (n + 1)}
    {x y : Fin N → ℝ} (hx : x ∈ noAbsorptionSet f g s p c) (hy : y ∈ noAbsorptionSet f g s p c)
    (t : ℕ) (ht : t ≤ n + 1) (he : (fire f g s)^[t] x = (fire f g s)^[t] y) : x = y := by
  induction t with
  | zero => exact he
  | succ t ih =>
    have ranked {φ} (hφ : φ ∈ noAbsorptionSet f g s p c) :
        ∃ r v, Function.Surjective r ∧ Profile (n := n) v ∧ (fire f g s)^[t] φ = v ∘ r := by
      obtain ⟨r, v, hr, hv, rfl⟩ := section_profile hp hφ.1
      obtain ⟨w, hw, hstep⟩ := orbit_profile hfg hs hr hv t (fun k hk hkt => hφ.2 k hk (by omega))
      exact ⟨_, w, (Equiv.addRight (t : Fin (n + 1))).surjective.comp hr, hw, hstep⟩
    obtain ⟨r, v, hr, hv, h1⟩ := ranked hx
    obtain ⟨q, z, hq, hz, h2⟩ := ranked hy
    have hc := hx.2 (t + 1) (by omega) ht
    rw [Function.iterate_succ_apply', h1] at hc he
    rw [Function.iterate_succ_apply', h2] at he
    apply ih (by omega)
    rw [h1, h2]
    exact profile_fire_inj hn hfg hs hr hq hv hz hc he

/-- **The return map is injective.** Let `N ≥ 2`, let `f` and `g` satisfy the state-function
hypotheses (`StateFunction`), and let the group pulse strengths satisfy `s k > 0` for every
group size `k ≥ 1`. Fix a partition of the `N` oscillators into `K ≥ 2` classes, given by a
surjective `part : Fin N → Fin K` (surjectivity says every class is nonempty), and one class
`c₀` of it. Let `Z = firingSection part c₀` be the set of configurations in which the
oscillators of `c₀` have phase `0`, the other oscillators have phases in `(0, 1)`, and two
oscillators have the same phase exactly when they are in the same class. Let
`D = noAbsorptionSet f g s part c₀` be the set of `φ ∈ Z` such that each of `fire^[1] φ`, …,
`fire^[K] φ` takes exactly `K` distinct phase values. Then the return map
`R = returnMap f g s K = fire^[K]` maps `D` into `Z`, and `R` is injective on `D`.

Source: R. E. Mirollo and S. H. Strogatz, "Synchronization of pulse-coupled biological
oscillators", SIAM J. Appl. Math. 50 (1990) 1645–1662. -/
theorem mapsTo_injOn_returnMap {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (f g : ℝ → ℝ) (hfg : StateFunction f g)
    (s : ℕ → ℝ) (hs : ∀ k, 1 ≤ k → 0 < s k)
    (part : Fin N → Fin K) (hsurj : Function.Surjective part) (c₀ : Fin K) :
    Set.MapsTo (returnMap (N := N) f g s K)
      (noAbsorptionSet f g s part c₀) (firingSection part c₀) ∧
    Set.InjOn (returnMap (N := N) f g s K)
      (noAbsorptionSet f g s part c₀) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  have hpop : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro φ hφ
    obtain ⟨r, v, hr, hv, rfl⟩ := section_profile hsurj hφ.1
    obtain ⟨w, hw, he⟩ := orbit_profile hfg hs hr hv (n + 1) hφ.2
    have hreturn : returnMap f g s (n + 1) (v ∘ r) = w ∘ r := by
      delta returnMap
      simpa only [Fin.natCast_self, add_zero] using he
    rw [hreturn]
    exact section_replace hv hw hφ.1
  · intro x hx y hy he
    exact orbit_inj (by omega) hfg hs hsurj hx hy (n + 1) le_rfl he

end WantedExt.Biology.Neuroscience.PulseCoupledReturnMapWanted
