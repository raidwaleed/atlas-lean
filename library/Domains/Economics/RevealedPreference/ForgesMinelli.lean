/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.RevealedPreference.Afriat
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# Afriat inequalities for nonlinear budgets

Each budget function vanishes at the bundle observed for it, so the matrix of budget values at the
observed bundles has zero diagonal. Use its rows as prices and the standard basis as artificial
bundles in the finite Afriat certificate theorem. These prices need not be positive. Construct
the utility on the original nonnegative orthant.

Source: F. Forges and E. Minelli, *Afriat's theorem for general budget sets* (2009), Journal
of Economic Theory 144, 135–145 (not read; unverified).
-/

namespace MathlibExt.Economics.RevealedPreference

open Filter Topology NNReal

variable {T G : Type*} [Fintype T] [Nonempty T] [Nonempty G]

private theorem nonsatiated {u : (G → ℝ≥0) → ℝ} (hm : StrictMono u) (y : G → ℝ≥0) :
    ∃ᶠ z in 𝓝 y, u y < u z := by
  have ht : Tendsto (fun a : ℝ≥0 => fun i => y i + a) (𝓝[>] 0) (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa using (tendsto_const_nhds (x := y i) |>.add
      (show Tendsto (fun a : ℝ≥0 => a) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds))
  intro h
  obtain ⟨a, ha, he⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ≥0), 0 < a from self_mem_nhdsWithin).and
    (ht.eventually h)).exists
  exact he (hm (Pi.lt_def.mpr ⟨fun _ => le_add_of_nonneg_right ha.le,
    Classical.arbitrary G, lt_add_of_pos_right _ ha⟩))

/-- **Forges–Minelli rationalizability.** For a nonempty finite set of observations and
a nonempty set of goods, let $x_t$ be nonnegative bundles and $g_t$ continuous strictly increasing
budget functions on the nonnegative orthant with the product topology, and $g_t(x_t)=0$.
The set of goods may be infinite, with the product topology on bundles; the page takes finitely
many goods. Rationalization means that $x_t$ maximizes utility where $g_t\le 0$. The following
are equivalent:

* Rationalization by a locally nonsatiated utility (strict improvements in every neighbourhood).
* No positive-length chain of affordable observed bundles has a strictly affordable reverse step.
* There are real $U_t$ and positive $\lambda_t$ with $U_s\le U_t+\lambda_t g_t(x_s)$ for all
  observations $s,t$.
* For some real $U_t$ and positive $\lambda_t$, the minimum of $U_t+\lambda_t g_t$ over $t$ is
  a continuous strictly increasing rationalization taking the values $U_s$ at the observations.

Source: Forges and Minelli (2009), Journal of Economic Theory 144, 135–145
(not read; unverified). -/
public theorem forges_minelli (x : T → G → ℝ≥0) (g : T → (G → ℝ≥0) → ℝ)
    (hc : ∀ t, Continuous (g t)) (hm : ∀ t, StrictMono (g t)) (hz : ∀ t, g t (x t) = 0) :
    let Rat := fun u : (G → ℝ≥0) → ℝ => ∀ t y, g t y ≤ 0 → u y ≤ u (x t)
    let I := ∃ u, Rat u ∧ ∀ y, ∃ᶠ z in 𝓝 y, u y < u z
    let II := ∀ t s, Relation.TransGen (fun i j => g i (x j) ≤ 0) t s → 0 ≤ g s (x t)
    let III := ∃ U l : T → ℝ, (∀ t, 0 < l t) ∧ ∀ s t, U s ≤ U t + l t * g t (x s)
    let IV := ∃ U l : T → ℝ, (∀ t, 0 < l t) ∧
      let u := fun y => Finset.univ.inf' Finset.univ_nonempty (fun t => U t + l t * g t y)
      Continuous u ∧ StrictMono u ∧ (∀ s, u (x s) = U s) ∧ Rat u
    (I ↔ II) ∧ (II ↔ III) ∧ (III ↔ IV) := by
  classical
  intro Rat I II III IV
  have h12 : I → II := by
    rintro ⟨u, rat, ns⟩ t s h
    have le : u (x s) ≤ u (x t) := by
      induction h with
      | single h => exact rat _ _ h
      | tail _ h ih => exact (rat _ _ h).trans ih
    by_contra! hn
    obtain ⟨y, hy, hgy⟩ := ((ns (x t)).and_eventually
      ((hc s).continuousAt.eventually (gt_mem_nhds hn))).exists
    exact hy.not_ge ((rat s y hgy.le).trans le)
  have h23 : II → III := by
    intro h
    let D : DemandData T T := ⟨fun t s => g t (x s), fun s => Pi.single s 1⟩
    have dot (t s : T) : D.price t ⬝ᵥ D.bundle s = g t (x s) := by
      simp [D, dotProduct, Pi.single_apply]
    have garp : D.GARP := by
      intro t s ts
      have path : Relation.TransGen (fun i j => g i (x j) ≤ 0) t s := by
        unfold DemandData.RevealedPreferred DemandData.DirectlyRevealedPreferred at ts
        simpa only [dot, hz] using ts
      unfold DemandData.StrictlyDirectlyRevealedPreferred
      rw [dot, dot, hz]
      exact (h t s path).not_gt
    obtain ⟨U, l, hl, cert⟩ := DemandData.exists_isAfriatCertificate_of_garp garp
    exact ⟨U, l, hl, fun s t => by simpa only [dotProduct_sub, dot, hz, sub_zero] using cert s t⟩
  have h34 : III → IV := by
    rintro ⟨U, l, hl, cert⟩
    let f := fun t y => U t + l t * g t y
    let u := fun y => Finset.univ.inf' Finset.univ_nonempty fun t => f t y
    have le (y) (t) : u y ≤ f t y := Finset.inf'_le _ (Finset.mem_univ t)
    have val (s) : u (x s) = U s := by
      refine le_antisymm (by simpa [f, hz] using le (x s) s) ?_
      apply Finset.le_inf'
      exact fun t _ => cert s t
    refine ⟨U, l, hl, Continuous.finset_inf'_apply (f := f) Finset.univ_nonempty
      (fun i _ => continuous_const.add (continuous_const.mul (hc i))), ?_, val, ?_⟩
    · intro a b hab
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun t => f t b)
      change u a < u b
      rw [show u b = f i b from hi]
      exact (le a i).trans_lt (add_lt_add_right (mul_lt_mul_of_pos_left (hm i hab) (hl i)) _)
    · intro t y hy
      change u y ≤ u (x t)
      rw [val]
      exact (le y t).trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hl t).le hy))
  have h41 : IV → I := by
    rintro ⟨U, l, _, _, hmono, _, rat⟩
    exact ⟨_, rat, nonsatiated hmono⟩
  exact ⟨⟨h12, h41 ∘ h34 ∘ h23⟩, ⟨h23, h12 ∘ h41 ∘ h34⟩, ⟨h34, h23 ∘ h12 ∘ h41⟩⟩

end MathlibExt.Economics.RevealedPreference
