/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.Interval.Set.Defs
public import MathlibExt.Dynamics.Periodic.LiYorke
public import MathlibExt.Dynamics.SharkovskyOrder

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharkovsky forcing theorem

This module proves Sharkovsky's forcing theorem (1964) following the natural direct
Markov-graph proof of Burns and Hasselblatt (*American Mathematical Monthly* 118 (2011),
229–244):

* If $I \subseteq \mathbb{R}$ is an interval (`I.OrdConnected`) and $f : I \to I$ is continuous,
  every closed interval cover loop $J_0 \to J_1 \to \cdots \to J_{n-1} \to J_0$ produces a point
  $z \in J_0$ with $f^{[n]}(z) = z$ and $f^{[t]}(z) \in J_{t \bmod n}$.
* For a periodic orbit $O = \{x_0 < \cdots < x_{m-1}\}$ of minimal period $m \ge 3$, every basic
  interval $I_j = [x_j, x_{j+1}]$ is reachable from the pivot interval $I_k = [x_k, x_{k+1}]$
  where $f(x_k) \ge x_{k+1}$ and $f(x_{k+1}) \le x_k$.
* When $m \ge 3$ is the least odd minimal period $\ge 3$ of $f$, the shortest non-trivial cycle
  in the Markov graph from $I_k$ to $I_k$ has length $m - 1$ (a Štefan cycle), yielding all even
  periods $n \ge 2$ and all odd periods $n \ge m$.
* Any period $m \ge 2$ forces period $2$ (and period $1$), and passing to iterates $f^{[2^a]}$
  reduces all remaining cases of the Sharkovsky order $m \succ_S n$ to these core results.

## Main results

* `WantedExt.Dynamics.SharkovskyForcingWanted.sharkovsky_forcing`: Sharkovsky's forcing theorem.
-/

@[expose] public section

namespace WantedExt.Dynamics.SharkovskyForcingWanted

open WantedExt.Dynamics.SharkovskyOrder

/-! ### Section 1: Interval covering and periodic points from cover loops -/

/-- Closed interval covering for a map `f : I → I`: `u ≤ v`, `a ≤ b`, and
`Set.Icc a b ⊆ f '' Set.Icc u v`. -/
private def Covers {I : Set ℝ} (f : I → I) (u v a b : I) : Prop :=
  u ≤ v ∧ a ≤ b ∧ Set.Icc a b ⊆ f '' Set.Icc u v

private noncomputable def extF {I : Set ℝ} (f : I → I) (t : ℝ) : ℝ :=
  by classical exact if ht : t ∈ I then (f ⟨t, ht⟩ : ℝ) else 0

private lemma extF_eq {I : Set ℝ} (f : I → I) {t : ℝ} (ht : t ∈ I) :
    extF f t = (f ⟨t, ht⟩ : ℝ) := by
  classical simp [extF, ht]

private lemma extF_val {I : Set ℝ} (f : I → I) (x : I) : extF f (x : ℝ) = (f x : ℝ) :=
  extF_eq f x.2

private lemma continuousOn_val_on_Icc {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) (u v : I) :
    ContinuousOn (extF f) (Set.Icc (u : ℝ) (v : ℝ)) := by
  have hsub : Set.Icc (u : ℝ) (v : ℝ) ⊆ I := hI.out u.2 v.2
  have hcont_sub : Continuous (fun x : I => (f x : ℝ)) := continuous_subtype_val.comp hf
  rw [continuousOn_iff_continuous_domRestrict]
  let g : Set.Icc (u : ℝ) (v : ℝ) → I := fun x => ⟨x.1, hsub x.2⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  exact (hcont_sub.comp hg).congr fun x => (extF_eq f (hsub x.2)).symm

private lemma covers_of_endpoints {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) {u v a b : I} (huv : u ≤ v) (hab : a ≤ b)
    (hmin : min (f u) (f v) ≤ a) (hmax : b ≤ max (f u) (f v)) :
    Covers f u v a b := by
  refine ⟨huv, hab, ?_⟩
  intro y hy
  let F : ℝ → ℝ := extF f
  have hF : ContinuousOn F (Set.Icc (u : ℝ) (v : ℝ)) := continuousOn_val_on_Icc hI hf u v
  have hFu : F u = f u := extF_val f u
  have hFv : F v = f v := extF_val f v
  have hsub : Set.Icc (u : ℝ) (v : ℝ) ⊆ I := hI.out u.2 v.2
  rcases le_total (f u) (f v) with hle | hle
  · have hmem : (y : ℝ) ∈ Set.Icc (F u) (F v) := by
      rw [hFu, hFv]
      exact ⟨(le_of_eq (min_eq_left hle).symm |>.trans hmin).trans hy.1,
        hy.2.trans (hmax.trans (le_of_eq (max_eq_right hle)))⟩
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc huv hF hmem
    refine ⟨⟨t, hsub ht⟩, ht, Subtype.ext ?_⟩
    simpa [F, extF_eq f (hsub ht)] using hFt
  · have hmem : (y : ℝ) ∈ Set.Icc (F v) (F u) := by
      rw [hFu, hFv]
      exact ⟨(le_of_eq (min_eq_right hle).symm |>.trans hmin).trans hy.1,
        hy.2.trans (hmax.trans (le_of_eq (max_eq_left hle)))⟩
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' huv hF hmem
    refine ⟨⟨t, hsub ht⟩, ht, Subtype.ext ?_⟩
    simpa [F, extF_eq f (hsub ht)] using hFt

private lemma exists_fixed_of_covers {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) {u v : I} (hcov : Covers f u v u v) :
    ∃ z ∈ Set.Icc u v, f z = z := by
  obtain ⟨huv, _, hsub_img⟩ := hcov
  obtain ⟨x₁, hx₁, hfx₁⟩ := hsub_img ⟨le_rfl, huv⟩
  obtain ⟨x₂, hx₂, hfx₂⟩ := hsub_img ⟨huv, le_rfl⟩
  let F : ℝ → ℝ := fun t => extF f t - t
  have hF : ContinuousOn F (Set.Icc (u : ℝ) (v : ℝ)) :=
    (continuousOn_val_on_Icc hI hf u v).sub continuousOn_id
  have hsub : Set.Icc (u : ℝ) (v : ℝ) ⊆ I := hI.out u.2 v.2
  have h1 : F x₁ ≤ 0 := by
    simp only [F, extF_val, hfx₁]
    linarith [show (u : ℝ) ≤ (x₁ : ℝ) from hx₁.1]
  have h2 : 0 ≤ F x₂ := by
    simp only [F, extF_val, hfx₂]
    linarith [show (x₂ : ℝ) ≤ (v : ℝ) from hx₂.2]
  rcases le_total x₁ x₂ with hle | hle
  · have hsub12 : Set.Icc (x₁ : ℝ) (x₂ : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
      fun t ht => ⟨le_trans (show (u : ℝ) ≤ x₁ from hx₁.1) ht.1,
        le_trans ht.2 (show (x₂ : ℝ) ≤ v from hx₂.2)⟩
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hle (hF.mono hsub12) ⟨h1, h2⟩
    refine ⟨⟨t, hsub (hsub12 ht)⟩, hsub12 ht, Subtype.ext ?_⟩
    have : (f ⟨t, hsub (hsub12 ht)⟩ : ℝ) - t = 0 := by
      simpa [F, extF_eq f (hsub (hsub12 ht))] using hFt
    linarith
  · have hsub21 : Set.Icc (x₂ : ℝ) (x₁ : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
      fun t ht => ⟨le_trans (show (u : ℝ) ≤ x₂ from hx₂.1) ht.1,
        le_trans ht.2 (show (x₁ : ℝ) ≤ v from hx₁.2)⟩
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' hle (hF.mono hsub21) ⟨h1, h2⟩
    refine ⟨⟨t, hsub (hsub21 ht)⟩, hsub21 ht, Subtype.ext ?_⟩
    have : (f ⟨t, hsub (hsub21 ht)⟩ : ℝ) - t = 0 := by
      simpa [F, extF_eq f (hsub (hsub21 ht))] using hFt
    linarith

private lemma pullback_covers {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) {u v a b : I} (hcov : Covers f u v a b) :
    ∃ u' v' : I, u ≤ u' ∧ u' ≤ v' ∧ v' ≤ v ∧ Covers f u' v' a b ∧
      ∀ x ∈ Set.Icc u' v', f x ∈ Set.Icc a b := by
  obtain ⟨huv, hab, hsub_img⟩ := hcov
  obtain ⟨xa, hxa, hfxa⟩ := hsub_img ⟨le_rfl, hab⟩
  obtain ⟨xb, hxb, hfxb⟩ := hsub_img ⟨hab, le_rfl⟩
  let F : ℝ → ℝ := extF f
  have hF : ContinuousOn F (Set.Icc (u : ℝ) (v : ℝ)) := continuousOn_val_on_Icc hI hf u v
  have hsub : Set.Icc (u : ℝ) (v : ℝ) ⊆ I := hI.out u.2 v.2
  rcases le_total xa xb with hle | hle
  · have hsub_ab : Set.Icc (xa : ℝ) (xb : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
      fun t ht => ⟨le_trans (show (u : ℝ) ≤ xa from hxa.1) ht.1,
        le_trans ht.2 (show (xb : ℝ) ≤ v from hxb.2)⟩
    let S₁ : Set ℝ := {t ∈ Set.Icc (xa : ℝ) (xb : ℝ) | F t = a}
    have hS₁_ne : S₁.Nonempty := ⟨xa, ⟨le_rfl, hle⟩, by simp [F, extF_val, hfxa]⟩
    have hS₁_comp : IsCompact S₁ := by
      have hcl : IsClosed {t : Set.Icc (xa : ℝ) (xb : ℝ) | F t.1 = a} :=
        isClosed_eq (hF.mono hsub_ab).domRestrict continuous_const
      have : S₁ = Subtype.val '' {t : Set.Icc (xa : ℝ) (xb : ℝ) | F t.1 = a} := by
        ext t; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨t, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, rfl⟩ => ⟨h1, h2⟩⟩
      rw [this]
      exact (isCompact_iff_compactSpace.mp isCompact_Icc |>.isCompact_univ.of_isClosed_subset
        hcl (Set.subset_univ _)).image continuous_subtype_val
    have hu'_mem : sSup S₁ ∈ S₁ := hS₁_comp.sSup_mem hS₁_ne
    let u' : I := ⟨sSup S₁, hsub (hsub_ab hu'_mem.1)⟩
    have hfu' : f u' = a := Subtype.ext (by rw [← extF_val f u']; exact hu'_mem.2)
    have hsub_u'b : Set.Icc (u' : ℝ) (xb : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
      fun t ht => ⟨le_trans (le_trans (show (u : ℝ) ≤ xa from hxa.1) hu'_mem.1.1) ht.1,
        le_trans ht.2 (show (xb : ℝ) ≤ v from hxb.2)⟩
    let S₂ : Set ℝ := {t ∈ Set.Icc (u' : ℝ) (xb : ℝ) | F t = b}
    have hS₂_ne : S₂.Nonempty := ⟨xb, ⟨hu'_mem.1.2, le_rfl⟩, by simp [F, extF_val, hfxb]⟩
    have hS₂_comp : IsCompact S₂ := by
      have hcl : IsClosed {t : Set.Icc (u' : ℝ) (xb : ℝ) | F t.1 = b} :=
        isClosed_eq (hF.mono hsub_u'b).domRestrict continuous_const
      have : S₂ = Subtype.val '' {t : Set.Icc (u' : ℝ) (xb : ℝ) | F t.1 = b} := by
        ext t; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨t, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, rfl⟩ => ⟨h1, h2⟩⟩
      rw [this]
      exact (isCompact_iff_compactSpace.mp isCompact_Icc |>.isCompact_univ.of_isClosed_subset
        hcl (Set.subset_univ _)).image continuous_subtype_val
    have hv'_mem : sInf S₂ ∈ S₂ := hS₂_comp.sInf_mem hS₂_ne
    let v' : I := ⟨sInf S₂, hsub (hsub_u'b hv'_mem.1)⟩
    have hfv' : f v' = b := Subtype.ext (by rw [← extF_val f v']; exact hv'_mem.2)
    have hu'v' : u' ≤ v' := hv'_mem.1.1
    refine ⟨u', v', le_trans (show (u : ℝ) ≤ xa from hxa.1) hu'_mem.1.1, hu'v',
      le_trans hv'_mem.1.2 (show (xb : ℝ) ≤ v from hxb.2), ?_, ?_⟩
    · exact covers_of_endpoints hI hf hu'v' hab (by rw [hfu', hfv', min_eq_left hab])
        (by rw [hfu', hfv', max_eq_right hab])
    · intro x hx
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hx_gt : (u' : ℝ) < (x : ℝ) := lt_of_le_of_ne hx.1 fun heq => by
          have : x = u' := Subtype.ext heq.symm
          rw [this, hfu'] at hlt
          exact lt_irrefl _ hlt
        have hsub_xv' : Set.Icc (x : ℝ) (v' : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
          fun t ht => ⟨le_trans (le_trans (show (u : ℝ) ≤ xa from hxa.1) hu'_mem.1.1)
            (le_trans (show (u' : ℝ) ≤ x from hx.1) ht.1),
            le_trans ht.2 (le_trans hv'_mem.1.2 (show (xb : ℝ) ≤ v from hxb.2))⟩
        have hmem_a : (a : ℝ) ∈ Set.Icc (F x) (F v') := by
          rw [show F x = f x from extF_val f x, show F v' = f v' from extF_val f v', hfv']
          exact ⟨hlt.le, hab⟩
        obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hx.2 (hF.mono hsub_xv') hmem_a
        have htS₁ : t ∈ S₁ :=
          ⟨⟨le_trans hu'_mem.1.1 (le_trans (show (u' : ℝ) ≤ x from hx.1) ht.1),
            le_trans ht.2 hv'_mem.1.2⟩, hFt⟩
        have hle_sup : t ≤ sSup S₁ := le_csSup hS₁_comp.bddAbove htS₁
        linarith [show (u' : ℝ) = sSup S₁ from rfl, ht.1]
      · by_contra hgt
        push Not at hgt
        have hx_lt : (x : ℝ) < (v' : ℝ) := lt_of_le_of_ne hx.2 fun heq => by
          have : x = v' := Subtype.ext heq
          rw [this, hfv'] at hgt
          exact lt_irrefl _ hgt
        have hsub_u'x : Set.Icc (u' : ℝ) (x : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
          fun t ht => ⟨le_trans (le_trans (show (u : ℝ) ≤ xa from hxa.1) hu'_mem.1.1) ht.1,
            le_trans (le_trans ht.2 (show (x : ℝ) ≤ v' from hx.2))
              (le_trans hv'_mem.1.2 (show (xb : ℝ) ≤ v from hxb.2))⟩
        have hmem_b : (b : ℝ) ∈ Set.Icc (F u') (F x) := by
          rw [show F u' = f u' from extF_val f u', show F x = f x from extF_val f x, hfu']
          exact ⟨hab, hgt.le⟩
        obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hx.1 (hF.mono hsub_u'x) hmem_b
        have htS₂ : t ∈ S₂ :=
          ⟨⟨ht.1, le_trans (le_trans ht.2 (show (x : ℝ) ≤ v' from hx.2)) hv'_mem.1.2⟩, hFt⟩
        have hge_inf : sInf S₂ ≤ t := csInf_le hS₂_comp.bddBelow htS₂
        linarith [show (v' : ℝ) = sInf S₂ from rfl, ht.2]
  · have hsub_ba : Set.Icc (xb : ℝ) (xa : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
      fun t ht => ⟨le_trans (show (u : ℝ) ≤ xb from hxb.1) ht.1,
        le_trans ht.2 (show (xa : ℝ) ≤ v from hxa.2)⟩
    let S₁ : Set ℝ := {t ∈ Set.Icc (xb : ℝ) (xa : ℝ) | F t = b}
    have hS₁_ne : S₁.Nonempty := ⟨xb, ⟨le_rfl, hle⟩, by simp [F, extF_val, hfxb]⟩
    have hS₁_comp : IsCompact S₁ := by
      have hcl : IsClosed {t : Set.Icc (xb : ℝ) (xa : ℝ) | F t.1 = b} :=
        isClosed_eq (hF.mono hsub_ba).domRestrict continuous_const
      have : S₁ = Subtype.val '' {t : Set.Icc (xb : ℝ) (xa : ℝ) | F t.1 = b} := by
        ext t; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨t, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, rfl⟩ => ⟨h1, h2⟩⟩
      rw [this]
      exact (isCompact_iff_compactSpace.mp isCompact_Icc |>.isCompact_univ.of_isClosed_subset
        hcl (Set.subset_univ _)).image continuous_subtype_val
    have hu'_mem : sSup S₁ ∈ S₁ := hS₁_comp.sSup_mem hS₁_ne
    let u' : I := ⟨sSup S₁, hsub (hsub_ba hu'_mem.1)⟩
    have hfu' : f u' = b := Subtype.ext (by rw [← extF_val f u']; exact hu'_mem.2)
    have hsub_u'a : Set.Icc (u' : ℝ) (xa : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
      fun t ht => ⟨le_trans (le_trans (show (u : ℝ) ≤ xb from hxb.1) hu'_mem.1.1) ht.1,
        le_trans ht.2 (show (xa : ℝ) ≤ v from hxa.2)⟩
    let S₂ : Set ℝ := {t ∈ Set.Icc (u' : ℝ) (xa : ℝ) | F t = a}
    have hS₂_ne : S₂.Nonempty := ⟨xa, ⟨hu'_mem.1.2, le_rfl⟩, by simp [F, extF_val, hfxa]⟩
    have hS₂_comp : IsCompact S₂ := by
      have hcl : IsClosed {t : Set.Icc (u' : ℝ) (xa : ℝ) | F t.1 = a} :=
        isClosed_eq (hF.mono hsub_u'a).domRestrict continuous_const
      have : S₂ = Subtype.val '' {t : Set.Icc (u' : ℝ) (xa : ℝ) | F t.1 = a} := by
        ext t; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨t, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, rfl⟩ => ⟨h1, h2⟩⟩
      rw [this]
      exact (isCompact_iff_compactSpace.mp isCompact_Icc |>.isCompact_univ.of_isClosed_subset
        hcl (Set.subset_univ _)).image continuous_subtype_val
    have hv'_mem : sInf S₂ ∈ S₂ := hS₂_comp.sInf_mem hS₂_ne
    let v' : I := ⟨sInf S₂, hsub (hsub_u'a hv'_mem.1)⟩
    have hfv' : f v' = a := Subtype.ext (by rw [← extF_val f v']; exact hv'_mem.2)
    have hu'v' : u' ≤ v' := hv'_mem.1.1
    refine ⟨u', v', le_trans (show (u : ℝ) ≤ xb from hxb.1) hu'_mem.1.1, hu'v',
      le_trans hv'_mem.1.2 (show (xa : ℝ) ≤ v from hxa.2), ?_, ?_⟩
    · exact covers_of_endpoints hI hf hu'v' hab (by rw [hfu', hfv', min_eq_right hab])
        (by rw [hfu', hfv', max_eq_left hab])
    · intro x hx
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hx_lt : (x : ℝ) < (v' : ℝ) := lt_of_le_of_ne hx.2 fun heq => by
          have : x = v' := Subtype.ext heq
          rw [this, hfv'] at hlt
          exact lt_irrefl _ hlt
        have hsub_u'x : Set.Icc (u' : ℝ) (x : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
          fun t ht => ⟨le_trans (le_trans (show (u : ℝ) ≤ xb from hxb.1) hu'_mem.1.1) ht.1,
            le_trans (le_trans ht.2 (show (x : ℝ) ≤ v' from hx.2))
              (le_trans hv'_mem.1.2 (show (xa : ℝ) ≤ v from hxa.2))⟩
        have hmem_a : (a : ℝ) ∈ Set.Icc (F x) (F u') := by
          rw [show F u' = f u' from extF_val f u', show F x = f x from extF_val f x, hfu']
          exact ⟨hlt.le, hab⟩
        obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' hx.1 (hF.mono hsub_u'x) hmem_a
        have htS₂ : t ∈ S₂ :=
          ⟨⟨ht.1, le_trans (le_trans ht.2 (show (x : ℝ) ≤ v' from hx.2)) hv'_mem.1.2⟩, hFt⟩
        have hge_inf : sInf S₂ ≤ t := csInf_le hS₂_comp.bddBelow htS₂
        linarith [show (v' : ℝ) = sInf S₂ from rfl, ht.2]
      · by_contra hgt
        push Not at hgt
        have hx_gt : (u' : ℝ) < (x : ℝ) := lt_of_le_of_ne hx.1 fun heq => by
          have : x = u' := Subtype.ext heq.symm
          rw [this, hfu'] at hgt
          exact lt_irrefl _ hgt
        have hsub_xv' : Set.Icc (x : ℝ) (v' : ℝ) ⊆ Set.Icc (u : ℝ) (v : ℝ) :=
          fun t ht => ⟨le_trans (le_trans (show (u : ℝ) ≤ xb from hxb.1) hu'_mem.1.1)
            (le_trans (show (u' : ℝ) ≤ x from hx.1) ht.1),
            le_trans ht.2 (le_trans hv'_mem.1.2 (show (xa : ℝ) ≤ v from hxa.2))⟩
        have hmem_b : (b : ℝ) ∈ Set.Icc (F v') (F x) := by
          rw [show F x = f x from extF_val f x, show F v' = f v' from extF_val f v', hfv']
          exact ⟨hab, hgt.le⟩
        obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' hx.2 (hF.mono hsub_xv') hmem_b
        have htS₁ : t ∈ S₁ :=
          ⟨⟨le_trans hu'_mem.1.1 (le_trans (show (u' : ℝ) ≤ x from hx.1) ht.1),
            le_trans ht.2 hv'_mem.1.2⟩, hFt⟩
        have hle_sup : t ≤ sSup S₁ := le_csSup hS₁_comp.bddAbove htS₁
        linarith [show (u' : ℝ) = sSup S₁ from rfl, ht.1]

private lemma chain_pullback {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) :
    ∀ (L : ℕ) (u v : ℕ → I),
      (∀ t < L, Covers f (u t) (v t) (u (t + 1)) (v (t + 1))) → u L ≤ v L →
      ∃ u' v' : I, u 0 ≤ u' ∧ u' ≤ v' ∧ v' ≤ v 0 ∧
        Covers (f^[L]) u' v' (u L) (v L) ∧
        ∀ t ≤ L, ∀ x ∈ Set.Icc u' v', f^[t] x ∈ Set.Icc (u t) (v t) := by
  intro L
  induction L with
  | zero =>
    intro u v _ hle
    refine ⟨u 0, v 0, le_rfl, hle, le_rfl, ⟨hle, hle, by simp⟩, ?_⟩
    intro t ht x hx
    have ht0 : t = 0 := by omega
    subst ht0
    simpa using hx
  | succ L ih =>
    intro u v hcov hle
    obtain ⟨u₁, v₁, hu₁, hu₁v₁, hv₁, hcov₁, hstay₁⟩ :=
      ih (fun t => u (t + 1)) (fun t => v (t + 1))
        (fun t ht => hcov (t + 1) (by omega)) hle
    have hcov0 : Covers f (u 0) (v 0) u₁ v₁ := by
      obtain ⟨h0, _, hsub0⟩ := hcov 0 (by omega)
      refine ⟨h0, hu₁v₁, fun y hy => hsub0 ⟨hu₁.trans hy.1, hy.2.trans hv₁⟩⟩
    obtain ⟨u', v', hu', hu'v', hv', hcov', hstay'⟩ := pullback_covers hI hf hcov0
    refine ⟨u', v', hu', hu'v', hv', ?_, ?_⟩
    · refine ⟨hu'v', hle, ?_⟩
      intro y hy
      obtain ⟨w, hw, hfw⟩ := hcov₁.2.2 hy
      obtain ⟨x, hx, hfx⟩ := hcov'.2.2 hw
      refine ⟨x, hx, ?_⟩
      rw [Function.iterate_succ_apply, hfx, hfw]
    · intro t ht x hx
      cases t with
      | zero => exact ⟨hu'.trans hx.1, hx.2.trans hv'⟩
      | succ t =>
        rw [Function.iterate_succ_apply]
        exact hstay₁ t (by omega) (f x) (hstay' x hx)

private lemma exists_periodic_of_cover_loop {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) {n : ℕ} (hn : 1 ≤ n) (u v : ℕ → I)
    (hper_u : ∀ t, u (t + n) = u t) (hper_v : ∀ t, v (t + n) = v t)
    (hcov : ∀ t, Covers f (u t) (v t) (u (t + 1)) (v (t + 1))) :
    ∃ z : I, f^[n] z = z ∧ ∀ t, f^[t] z ∈ Set.Icc (u t) (v t) := by
  have hle : u n ≤ v n := (hcov n).1
  obtain ⟨u', v', hu', hu'v', hv', hcovn, hstay⟩ :=
    chain_pullback hI hf n u v (fun t _ => hcov t) hle
  have hself : Covers (f^[n]) u' v' u' v' := by
    refine ⟨hu'v', hu'v', fun y hy => hcovn.2.2 ?_⟩
    have hu0 : u n = u 0 := by simpa using hper_u 0
    have hv0 : v n = v 0 := by simpa using hper_v 0
    rw [hu0, hv0]
    exact ⟨hu'.trans hy.1, hy.2.trans hv'⟩
  obtain ⟨z, hz, hfix⟩ := exists_fixed_of_covers hI (hf.iterate n) hself
  refine ⟨z, hfix, ?_⟩
  intro t
  have hmod : f^[t] z = f^[t % n] z := by
    have hdiv := (Nat.div_add_mod t n).symm
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
    have hiter : ∀ q, f^[n * q] z = z := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq, hfix]
    rw [hiter (t / n)]
  have humod : ∀ q r, u (r + n * q) = u r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ihq =>
      intro r
      rw [Nat.mul_succ, ← add_assoc, hper_u, ihq]
  have hvmod : ∀ q r, v (r + n * q) = v r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ihq =>
      intro r
      rw [Nat.mul_succ, ← add_assoc, hper_v, ihq]
  have hu_eq : u t = u (t % n) := by
    conv_lhs => rw [← Nat.div_add_mod t n, add_comm]
    exact humod (t / n) (t % n)
  have hv_eq : v t = v (t % n) := by
    conv_lhs => rw [← Nat.div_add_mod t n, add_comm]
    exact hvmod (t / n) (t % n)
  rw [hmod, hu_eq, hv_eq]
  exact hstay (t % n) (Nat.mod_lt t (by omega)).le z hz

/-! ### Section 2: Combinatorial Markov graph of a cyclic permutation -/

private def markovEdge {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin (m - 1)) : Prop :=
  min (σ ⟨i.1, by omega⟩).1 (σ ⟨i.1 + 1, by omega⟩).1 ≤ j.1 ∧
    j.1 + 1 ≤ max (σ ⟨i.1, by omega⟩).1 (σ ⟨i.1 + 1, by omega⟩).1

private lemma markovEdge_congr {m : ℕ} {σ : Equiv.Perm (Fin m)} {i i' j j' : Fin (m - 1)}
    (hi : i = i') (hj : j = j') (h : markovEdge σ i j) : markovEdge σ i' j' := by
  subst hi; subst hj; exact h

private lemma exists_pivot {m : ℕ} (hm : 2 ≤ m) (σ : Equiv.Perm (Fin m))
    (hnofix : ∀ i : Fin m, σ i ≠ i) :
    ∃ k : Fin (m - 1),
      k.1 + 1 ≤ (σ ⟨k.1, by omega⟩).1 ∧ (σ ⟨k.1 + 1, by omega⟩).1 ≤ k.1 := by
  let S : Finset (Fin m) := Finset.univ.filter fun i => i < σ i
  have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne := hnofix ⟨0, by omega⟩
    exact lt_of_le_of_ne (Nat.zero_le _) (fun h => hne h.symm)
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := S.exists_max_image id ⟨⟨0, by omega⟩, h0_mem⟩
  have hk₀_gt : k₀ < σ k₀ := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_lt : k₀.1 < m - 1 := by
    have hlt : k₀.1 < (σ k₀).1 := hk₀_gt
    have hbd : (σ k₀).1 < m := (σ k₀).2
    omega
  refine ⟨⟨k₀.1, hk₀_lt⟩, by exact hk₀_gt, ?_⟩
  let k₁ : Fin m := ⟨k₀.1 + 1, by omega⟩
  have hk₁_not : k₁ ∉ S := by
    intro hmem
    have hle := hk₀_max k₁ hmem
    change k₁ ≤ k₀ at hle
    have : k₀.1 + 1 ≤ k₀.1 := hle
    omega
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk₁_not
  have hne := hnofix k₁
  have hlt : σ k₁ < k₁ := lt_of_le_of_ne hk₁_not hne
  exact Nat.lt_succ_iff.mp hlt

private lemma all_reachable_from_pivot {m : ℕ} (hm : 2 ≤ m) (σ : Equiv.Perm (Fin m))
    (hcyc : ∀ i : Fin m, Function.minimalPeriod σ i = m)
    {k : Fin (m - 1)} (hk1 : k.1 + 1 ≤ (σ ⟨k.1, by omega⟩).1)
    (hk2 : (σ ⟨k.1 + 1, by omega⟩).1 ≤ k.1) :
    ∀ j : Fin (m - 1), Relation.ReflTransGen (markovEdge σ) k j := by
  -- Consider the maximal contiguous block `[a, b]` containing `k` of basic intervals
  -- all reachable from `k`.
  let R : Fin (m - 1) → Prop := fun j => Relation.ReflTransGen (markovEdge σ) k j
  have hRk : R k := Relation.ReflTransGen.refl
  -- Helper: discrete IVT along consecutive integers `[a, b]`.
  have hdisc_hi : ∀ (a b : ℕ) (hab : a ≤ b) (hbm : b < m),
      (∀ i : ℕ, (hi : a ≤ i ∧ i < b) → R ⟨i, by omega⟩) →
      ∀ (r s : ℕ) (har : a ≤ r) (hrb : r ≤ b) (has : a ≤ s) (hsb : s ≤ b),
      (σ ⟨r, by omega⟩).1 ≤ b → (hs : b + 1 ≤ (σ ⟨s, by omega⟩).1) →
      R ⟨b, by have := (σ ⟨s, by omega⟩).2; omega⟩ := by
    intro a b hab hbm hblock r s har hrb has hsb hr hs
    have hb_lt : b < m - 1 := by have := (σ ⟨s, by omega⟩).2; omega
    have hex : ∃ i : Fin (m - 1), a ≤ i.1 ∧ i.1 < b ∧
        markovEdge σ i ⟨b, hb_lt⟩ := by
      rcases le_total r s with hrs | hsr
      · have hP : ∃ i : Fin (m - 1), r ≤ i.1 ∧ i.1 < s ∧
            (σ ⟨i.1, by omega⟩).1 ≤ b ∧ b + 1 ≤ (σ ⟨i.1 + 1, by omega⟩).1 := by
          clear hblock
          induction s, hrs using Nat.le_induction with
          | base => omega
          | succ s hrs ih =>
            by_cases hmid : (σ ⟨s, by omega⟩).1 ≤ b
            · exact ⟨⟨s, by omega⟩, hrs, Nat.lt_succ_self s, hmid, hs⟩
            · obtain ⟨i, hri, his, h1, h2⟩ := ih (by omega) (by omega) (by omega) (by omega)
              exact ⟨i, hri, by omega, h1, h2⟩
        obtain ⟨i, hri, his, h1, h2⟩ := hP
        exact ⟨i, by omega, by omega,
          ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩⟩
      · have hP : ∃ i : Fin (m - 1), s ≤ i.1 ∧ i.1 < r ∧
            (σ ⟨i.1 + 1, by omega⟩).1 ≤ b ∧ b + 1 ≤ (σ ⟨i.1, by omega⟩).1 := by
          clear hblock
          induction r, hsr using Nat.le_induction with
          | base => omega
          | succ r hsr ih =>
            by_cases hmid : b + 1 ≤ (σ ⟨r, by omega⟩).1
            · exact ⟨⟨r, by omega⟩, hsr, Nat.lt_succ_self r, hr, hmid⟩
            · obtain ⟨i, hsi, hir, h1, h2⟩ := ih (by omega) (by omega) (by omega) (by omega)
              exact ⟨i, hsi, by omega, h1, h2⟩
        obtain ⟨i, hsi, hir, h1, h2⟩ := hP
        exact ⟨i, by omega, by omega,
          ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩⟩
    obtain ⟨i, hai, hib, hedge⟩ := hex
    exact Relation.ReflTransGen.tail (hblock i.1 ⟨hai, hib⟩) hedge
  have hdisc_lo : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbm : b < m),
      (∀ i : ℕ, (hi : a ≤ i ∧ i < b) → R ⟨i, by omega⟩) →
      ∀ (r s : ℕ) (har : a ≤ r) (hrb : r ≤ b) (has : a ≤ s) (hsb : s ≤ b),
      (σ ⟨r, by omega⟩).1 ≤ a - 1 → a ≤ (σ ⟨s, by omega⟩).1 →
      R ⟨a - 1, by omega⟩ := by
    intro a b ha1 hab hbm hblock r s har hrb has hsb hr hs
    have hex : ∃ i : Fin (m - 1), a ≤ i.1 ∧ i.1 < b ∧
        markovEdge σ i ⟨a - 1, by omega⟩ := by
      rcases le_total r s with hrs | hsr
      · have hP : ∃ i : Fin (m - 1), r ≤ i.1 ∧ i.1 < s ∧
            (σ ⟨i.1, by omega⟩).1 ≤ a - 1 ∧ a ≤ (σ ⟨i.1 + 1, by omega⟩).1 := by
          clear hblock
          induction s, hrs using Nat.le_induction with
          | base => omega
          | succ s hrs ih =>
            by_cases hmid : (σ ⟨s, by omega⟩).1 ≤ a - 1
            · exact ⟨⟨s, by omega⟩, hrs, Nat.lt_succ_self s, hmid, hs⟩
            · obtain ⟨i, hri, his, h1, h2⟩ := ih (by omega) (by omega) (by omega) (by omega)
              exact ⟨i, hri, by omega, h1, h2⟩
        obtain ⟨i, hri, his, h1, h2⟩ := hP
        exact ⟨i, by omega, by omega,
          ⟨le_trans (min_le_left _ _) h1, by
            have h3 : a ≤ max (σ ⟨i.1, by omega⟩).1 (σ ⟨i.1 + 1, by omega⟩).1 :=
              le_trans h2 (le_max_right _ _)
            dsimp only; omega⟩⟩
      · have hP : ∃ i : Fin (m - 1), s ≤ i.1 ∧ i.1 < r ∧
            (σ ⟨i.1 + 1, by omega⟩).1 ≤ a - 1 ∧ a ≤ (σ ⟨i.1, by omega⟩).1 := by
          clear hblock
          induction r, hsr using Nat.le_induction with
          | base => omega
          | succ r hsr ih =>
            by_cases hmid : a ≤ (σ ⟨r, by omega⟩).1
            · exact ⟨⟨r, by omega⟩, hsr, Nat.lt_succ_self r, hr, hmid⟩
            · obtain ⟨i, hsi, hir, h1, h2⟩ := ih (by omega) (by omega) (by omega) (by omega)
              exact ⟨i, hsi, by omega, h1, h2⟩
        obtain ⟨i, hsi, hir, h1, h2⟩ := hP
        exact ⟨i, by omega, by omega,
          ⟨le_trans (min_le_right _ _) h1, by
            have h3 : a ≤ max (σ ⟨i.1, by omega⟩).1 (σ ⟨i.1 + 1, by omega⟩).1 :=
              le_trans h2 (le_max_left _ _)
            dsimp only; omega⟩⟩
    obtain ⟨i, hai, hib, hedge⟩ := hex
    exact Relation.ReflTransGen.tail (hblock i.1 ⟨hai, hib⟩) hedge
  -- Pick minimal `a ≤ k` and maximal `b ≥ k + 1` such that `[a, b)` is in `R`.
  classical
  let Aset : Finset ℕ := (Finset.range (k.1 + 1)).filter fun a =>
    ∀ i : ℕ, (hi : a ≤ i ∧ i ≤ k.1) → R ⟨i, by omega⟩
  have hk_in_A : k.1 ∈ Aset := by
    simp only [Aset, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_self _, fun i hi => by
      have : i = k.1 := by omega
      subst this; exact hRk⟩
  obtain ⟨a, ha_mem, ha_min⟩ := Aset.exists_min_image id ⟨k.1, hk_in_A⟩
  have ha_le : a ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1)
  have ha_R : ∀ i : ℕ, (hi : a ≤ i ∧ i ≤ k.1) → R ⟨i, by omega⟩ :=
    (Finset.mem_filter.mp ha_mem).2
  let Bset : Finset ℕ := (Finset.range m).filter fun b =>
    ∃ _ : b < m, k.1 + 1 ≤ b ∧ ∀ i : ℕ, (hi : k.1 ≤ i ∧ i < b) → R ⟨i, by omega⟩
  have hk1_in_B : k.1 + 1 ∈ Bset := by
    simp only [Bset, Finset.mem_filter, Finset.mem_range]
    refine ⟨by have := k.2; omega, by have := k.2; omega, le_rfl, fun i hi => ?_⟩
    have : i = k.1 := by omega
    subst this; exact hRk
  obtain ⟨b, hb_mem, hb_max⟩ := Bset.exists_max_image id ⟨k.1 + 1, hk1_in_B⟩
  have hb_lt : b < m := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
  have hkb : k.1 + 1 ≤ b := (Finset.mem_filter.mp hb_mem).2.2.1
  have hb_R : ∀ i : ℕ, (hi : k.1 ≤ i ∧ i < b) → R ⟨i, by omega⟩ :=
    (Finset.mem_filter.mp hb_mem).2.2.2
  have hblock : ∀ i : ℕ, (hi : a ≤ i ∧ i < b) → R ⟨i, by omega⟩ := by
    intro i hi
    by_cases hik : i ≤ k.1
    · exact ha_R i ⟨hi.1, hik⟩
    · exact hb_R i ⟨by omega, hi.2⟩
  -- Show `{x : Fin m | a ≤ x.1 ∧ x.1 ≤ b}` is `σ`-invariant!
  have hinv : ∀ x : Fin m, a ≤ x.1 ∧ x.1 ≤ b → a ≤ (σ x).1 ∧ (σ x).1 ≤ b := by
    intro x hx
    have hk_lt : k.1 < m - 1 := k.2
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have ha1 : 1 ≤ a := by omega
      have hx_eq : (⟨x.1, by omega⟩ : Fin m) = x := Fin.ext rfl
      have hRa1 : R ⟨a - 1, by omega⟩ :=
        hdisc_lo a b ha1 (by omega) hb_lt hblock x.1 k.1 hx.1 hx.2 ha_le (by omega)
          (by rw [hx_eq]; omega) (by omega)
      have ha1_in_A : a - 1 ∈ Aset := by
        simp only [Aset, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, fun i hi => ?_⟩
        by_cases hia : i = a - 1
        · subst hia; exact hRa1
        · exact ha_R i ⟨by omega, hi.2⟩
      have hle := ha_min (a - 1) ha1_in_A
      change a ≤ a - 1 at hle
      omega
    · by_contra hgt
      push Not at hgt
      have hσx_lt : (σ x).1 < m := (σ x).2
      have hx_eq : (⟨x.1, by omega⟩ : Fin m) = x := Fin.ext rfl
      have hRb : R ⟨b, by omega⟩ :=
        hdisc_hi a b (by omega) hb_lt hblock (k.1 + 1) x.1 (by omega) hkb hx.1 hx.2
          (by omega) (by rw [hx_eq]; omega)
      have hb1_in_B : b + 1 ∈ Bset := by
        simp only [Bset, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, by omega, fun i hi => ?_⟩
        by_cases hib : i = b
        · subst hib; exact hRb
        · exact hb_R i ⟨hi.1, by omega⟩
      have hle := hb_max (b + 1) hb1_in_B
      change b + 1 ≤ b at hle
      omega
  -- Since `σ` is a single cycle of length `m`, the invariant block must be all of `Fin m`.
  have hall_in : ∀ t : ℕ, a ≤ (σ^[t] ⟨k.1, by omega⟩).1 ∧ (σ^[t] ⟨k.1, by omega⟩).1 ≤ b := by
    intro t
    induction t with
    | zero => simp only [Function.iterate_zero, id_eq]; exact ⟨ha_le, by omega⟩
    | succ t iht =>
      rw [Function.iterate_succ_apply']
      exact hinv _ iht
  have hsurj : ∀ y : Fin m, ∃ t < m, σ^[t] ⟨k.1, by omega⟩ = y := by
    intro y
    let S : Finset (Fin m) := (Finset.range m).image fun t => σ^[t] ⟨k.1, by omega⟩
    have hinj : Set.InjOn (fun t => σ^[t] ⟨k.1, by omega⟩) (Finset.range m : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
      have hmp := hcyc ⟨k.1, by omega⟩
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exfalso
        have hper : Function.IsPeriodicPt σ (t₂ - t₁) ⟨k.1, by omega⟩ := by
          have : σ^[t₁] (σ^[t₂ - t₁] ⟨k.1, by omega⟩) = σ^[t₁] ⟨k.1, by omega⟩ := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq]
          exact (σ.injective.iterate t₁) this
        have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hper
        rw [hmp] at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      · rfl
      · exfalso
        have hper : Function.IsPeriodicPt σ (t₁ - t₂) ⟨k.1, by omega⟩ := by
          have : σ^[t₂] (σ^[t₁ - t₂] ⟨k.1, by omega⟩) = σ^[t₂] ⟨k.1, by omega⟩ := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq.symm]
          exact (σ.injective.iterate t₂) this
        have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hper
        rw [hmp] at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
    have hcard : S.card = m := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    have hy : y ∈ S := by rw [hSuniv]; exact Finset.mem_univ y
    obtain ⟨t, ht, hty⟩ := Finset.mem_image.mp hy
    exact ⟨t, Finset.mem_range.mp ht, hty⟩
  have ha0 : a = 0 := by
    obtain ⟨t, _, ht⟩ := hsurj ⟨0, by omega⟩
    have h1 := (hall_in t).1
    rw [ht] at h1
    exact Nat.eq_zero_of_le_zero h1
  have hbm1 : b = m - 1 := by
    obtain ⟨t, _, ht⟩ := hsurj ⟨m - 1, by omega⟩
    have h1 := (hall_in t).2
    rw [ht] at h1
    have h2 : m - 1 ≤ b := h1
    omega
  intro j
  exact hblock j.1 ⟨by omega, by omega⟩

private lemma exists_other_edge_to_pivot {m : ℕ} (hm : 3 ≤ m) (σ : Equiv.Perm (Fin m))
    {k : Fin (m - 1)} (hk1 : k.1 + 1 ≤ (σ ⟨k.1, by omega⟩).1)
    (hk2 : (σ ⟨k.1 + 1, by omega⟩).1 ≤ k.1)
    (hnotswap : (∃ i : Fin m, i.1 ≤ k.1 ∧ (σ i).1 ≤ k.1) ∨
      (∃ i : Fin m, k.1 + 1 ≤ i.1 ∧ k.1 + 1 ≤ (σ i).1)) :
    ∃ j : Fin (m - 1), j ≠ k ∧ markovEdge σ j k := by
  classical
  rcases hnotswap with ⟨i₀, hi₀_le, hσi₀⟩ | ⟨i₀, hi₀_ge, hσi₀⟩
  · -- Largest `i ≤ k` with `σ i ≤ k` must satisfy `i < k` and `σ (i + 1) ≥ k + 1`.
    let S : Finset ℕ := (Finset.range (k.1 + 1)).filter fun i =>
      ∃ hi : i < m, (σ ⟨i, hi⟩).1 ≤ k.1
    have hi₀_mem : i₀.1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, i₀.2, hσi₀⟩
    obtain ⟨j, hj_mem, hj_max⟩ := S.exists_max_image id ⟨i₀.1, hi₀_mem⟩
    have hj_le : j ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
    have hj_σ : (σ ⟨j, by omega⟩).1 ≤ k.1 := by
      obtain ⟨_, h⟩ := (Finset.mem_filter.mp hj_mem).2; exact h
    have hj_lt : j < k.1 := by
      by_contra hge
      have hjk : j = k.1 := by omega
      subst hjk; omega
    have hj1_not : j + 1 ∉ S := by
      intro hmem
      have hle := hj_max (j + 1) hmem
      change j + 1 ≤ j at hle; omega
    have hj1_σ : k.1 + 1 ≤ (σ ⟨j + 1, by omega⟩).1 := by
      by_contra hlt
      push Not at hlt
      apply hj1_not
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega⟩
    refine ⟨⟨j, by omega⟩, fun h => by have : j = k.1 := congrArg Fin.val h; omega, ?_⟩
    exact ⟨le_trans (min_le_left _ _) hj_σ, le_trans hj1_σ (le_max_right _ _)⟩
  · -- Smallest `i ≥ k + 1` with `σ i ≥ k + 1` must satisfy `i ≥ k + 2` and `σ (i - 1) ≤ k`.
    let S : Finset ℕ := (Finset.range m).filter fun i =>
      k.1 + 1 ≤ i ∧ ∃ hi : i < m, k.1 + 1 ≤ (σ ⟨i, hi⟩).1
    have hi₀_mem : i₀.1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨i₀.2, hi₀_ge, i₀.2, hσi₀⟩
    obtain ⟨j, hj_mem, hj_min⟩ := S.exists_min_image id ⟨i₀.1, hi₀_mem⟩
    have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_ge : k.1 + 1 ≤ j := (Finset.mem_filter.mp hj_mem).2.1
    have hj_σ : k.1 + 1 ≤ (σ ⟨j, hj_lt⟩).1 := by
      obtain ⟨_, h⟩ := (Finset.mem_filter.mp hj_mem).2.2; exact h
    have hj_gt : k.1 + 1 < j := by
      by_contra hle
      have hjk : j = k.1 + 1 := by omega
      subst hjk; omega
    have hj1_not : j - 1 ∉ S := by
      intro hmem
      have hle := hj_min (j - 1) hmem
      change j ≤ j - 1 at hle; omega
    have hj1_σ : (σ ⟨j - 1, by omega⟩).1 ≤ k.1 := by
      by_contra hgt
      push Not at hgt
      apply hj1_not
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega, by omega⟩
    refine ⟨⟨j - 1, by omega⟩, fun h => by have : j - 1 = k.1 := congrArg Fin.val h; omega, ?_⟩
    have hsub1 : j - 1 + 1 = j := by omega
    refine ⟨?_, ?_⟩
    · exact le_trans (min_le_left _ _) hj1_σ
    · refine le_trans ?_ (le_max_right _ _)
      have hfin : (⟨j - 1 + 1, by omega⟩ : Fin m) = ⟨j, hj_lt⟩ := Fin.ext hsub1
      rw [hfin]; exact hj_σ

private lemma exists_shortest_nontrivial_cycle {m : ℕ} (hm : 3 ≤ m) (σ : Equiv.Perm (Fin m))
    (hcyc : ∀ i : Fin m, Function.minimalPeriod σ i = m)
    {k : Fin (m - 1)} (hk1 : k.1 + 1 ≤ (σ ⟨k.1, by omega⟩).1)
    (hk2 : (σ ⟨k.1 + 1, by omega⟩).1 ≤ k.1)
    (hnotswap : (∃ i : Fin m, i.1 ≤ k.1 ∧ (σ i).1 ≤ k.1) ∨
      (∃ i : Fin m, k.1 + 1 ≤ i.1 ∧ k.1 + 1 ≤ (σ i).1)) :
    ∃ (r : ℕ) (hr2 : 2 ≤ r) (_ : r ≤ m - 1) (J : Fin r → Fin (m - 1)),
      J ⟨0, by omega⟩ = k ∧
      Function.Injective J ∧
      (∀ t : Fin r, markovEdge σ (J t) (J ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ a b : Fin r, markovEdge σ (J a) (J b) → b.1 ≤ a.1 + 1) ∧
      (∀ a : Fin r, 1 ≤ a.1 → a.1 + 1 < r → ¬ markovEdge σ (J a) (J ⟨0, by omega⟩)) := by
  -- A non-trivial cycle of length `r ≥ 2` from `k` to `k` exists because some `j ≠ k` has
  -- `markovEdge σ j k` and `j` is reachable from `k`.
  have hvalid : ∃ r : ℕ, ∃ (hr2 : 2 ≤ r), ∃ J : Fin r → Fin (m - 1),
      J ⟨0, by omega⟩ = k ∧
      (∀ t : Fin r, 1 ≤ t.1 → J t ≠ k) ∧
      (∀ t : Fin r, markovEdge σ (J t) (J ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩)) := by
    obtain ⟨j₀, hj₀_ne, hj₀_edge⟩ := exists_other_edge_to_pivot hm σ hk1 hk2 hnotswap
    have hreach := all_reachable_from_pivot (by omega) σ hcyc hk1 hk2 j₀
    -- Extract a path `p : Fin (L + 1) → Fin (m - 1)` from `k` to `j₀`.
    have hex_path : ∀ y : Fin (m - 1), Relation.ReflTransGen (markovEdge σ) k y →
        ∃ (L : ℕ) (p : Fin (L + 1) → Fin (m - 1)),
          p ⟨0, by omega⟩ = k ∧ p ⟨L, by omega⟩ = y ∧
          ∀ t : Fin L, markovEdge σ (p ⟨t.1, by omega⟩) (p ⟨t.1 + 1, by omega⟩) := by
      intro y hxy
      induction hxy with
      | refl => exact ⟨0, fun _ => k, rfl, rfl, fun t => Fin.elim0 t⟩
      | @tail _ z _ hedge ih =>
        obtain ⟨L, p, hp0, hpL, hpe⟩ := ih
        refine ⟨L + 1, fun t => if ht : t.1 ≤ L then p ⟨t.1, by omega⟩ else z, ?_, ?_, ?_⟩
        · simp only [Nat.zero_le, ↓reduceDIte]; exact hp0
        · simp only [show ¬ L + 1 ≤ L by omega, ↓reduceDIte]
        · intro t
          by_cases htL : t.1 < L
          · simp only [show t.1 ≤ L by omega, show t.1 + 1 ≤ L by omega, ↓reduceDIte]
            exact hpe ⟨t.1, htL⟩
          · have ht_eq : t.1 = L := by omega
            simp only [show t.1 ≤ L by omega, show ¬ (t.1 + 1 ≤ L) by omega, ↓reduceDIte]
            have : p ⟨t.1, by omega⟩ = p ⟨L, by omega⟩ := by congr 1; exact Fin.ext ht_eq
            rw [this, hpL]
            exact hedge
    obtain ⟨L, p, hp0, hpL, hpe⟩ := hex_path j₀ hreach
    -- Trim to the last visit to `k` along `p`.
    classical
    let Kset : Finset ℕ := (Finset.range (L + 1)).filter fun t =>
      ∃ ht : t < L + 1, p ⟨t, ht⟩ = k
    have h0K : 0 ∈ Kset := by
      simp only [Kset, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, hp0⟩
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := Kset.exists_max_image id ⟨0, h0K⟩
    have ht₀_le : t₀ ≤ L :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1)
    have ht₀_eq : p ⟨t₀, by omega⟩ = k := by
      obtain ⟨_, h⟩ := (Finset.mem_filter.mp ht₀_mem).2; exact h
    have ht₀_lt : t₀ < L := by
      by_contra hge
      have : t₀ = L := by omega
      subst this; exact hj₀_ne (hpL.symm.trans ht₀_eq)
    let r := L - t₀ + 1
    refine ⟨r, by omega, fun t => p ⟨t₀ + t.1, by omega⟩, ?_, ?_, ?_⟩
    · simpa using ht₀_eq
    · intro t ht1 heq
      have hmem : t₀ + t.1 ∈ Kset := by
        simp only [Kset, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega, heq⟩
      have hle := ht₀_max (t₀ + t.1) hmem
      change t₀ + t.1 ≤ t₀ at hle; omega
    · intro t
      by_cases hlast : t.1 + 1 < r
      · have hmod : (t.1 + 1) % r = t.1 + 1 := Nat.mod_eq_of_lt hlast
        have hstep := hpe ⟨t₀ + t.1, by omega⟩
        exact markovEdge_congr rfl (by congr 1; apply Fin.ext; dsimp only; rw [hmod]; omega) hstep
      · have hteq : t.1 + 1 = r := by omega
        have hmod : (t.1 + 1) % r = 0 := by rw [hteq, Nat.mod_self]
        have h1 : p ⟨t₀ + t.1, by omega⟩ = j₀ := by
          rw [← hpL]; congr 1; apply Fin.ext; dsimp only; omega
        have h2 : p ⟨t₀ + (t.1 + 1) % r, by omega⟩ = k :=
          (congrArg p (by apply Fin.ext; dsimp only; rw [hmod, add_zero])).trans ht₀_eq
        exact markovEdge_congr h1.symm h2.symm hj₀_edge
  -- Pick the minimal `r ≥ 2` admitting such a cycle.
  classical
  let P : ℕ → Prop := fun r => ∃ (hr2 : 2 ≤ r), ∃ J : Fin r → Fin (m - 1),
    J ⟨0, by omega⟩ = k ∧
    (∀ t : Fin r, 1 ≤ t.1 → J t ≠ k) ∧
    (∀ t : Fin r, markovEdge σ (J t) (J ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩))
  let r := Nat.find hvalid
  have hr_spec : P r := Nat.find_spec hvalid
  have hr_min : ∀ r', r' < r → ¬ P r' := fun r' hr' => Nat.find_min hvalid hr'
  obtain ⟨hr2, J, hJ0, hJne, hJedge⟩ := hr_spec
  -- Injectivity of `J` follows from minimality of `r`.
  have hJinj : Function.Injective J := by
    intro a b hab
    have ha_lt : a.1 < r := a.2
    have hb_lt : b.1 < r := b.2
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · -- Shortcut from `a` to `b` removes `b - a ≥ 1` vertices.
      have ha1 : 1 ≤ a.1 := by
        by_contra ha0
        have : a.1 = 0 := by omega
        have hJa : J a = k := by convert hJ0 using 2; exact Fin.ext this
        exact hJne b (by omega) (hab.symm.trans hJa)
      let r' := r - (b.1 - a.1)
      have hr'_eq : r' = r - (b.1 - a.1) := rfl
      have hr'2 : 2 ≤ r' := by omega
      have hr'_lt : r' < r := by omega
      apply hr_min r' hr'_lt
      refine ⟨hr'2, fun t => if ht : t.1 < a.1 then J ⟨t.1, by omega⟩
        else J ⟨t.1 + (b.1 - a.1), by omega⟩, ?_, ?_, ?_⟩
      · simp only [show 0 < a.1 by omega, ↓reduceDIte]; exact hJ0
      · intro t ht1
        have ht_lt : t.1 < r' := t.2
        by_cases ht : t.1 < a.1
        · simp only [ht, ↓reduceDIte]; exact hJne ⟨t.1, by omega⟩ ht1
        · simp only [ht, ↓reduceDIte]
          exact hJne ⟨t.1 + (b.1 - a.1), by omega⟩ (by dsimp only; omega)
      · intro t
        have ht_lt : t.1 < r' := t.2
        by_cases h1 : t.1 + 1 < a.1
        · have hmod : (t.1 + 1) % r' = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [show t.1 < a.1 by omega, hmod, h1, ↓reduceDIte]
          have he := hJedge ⟨t.1, by omega⟩
          exact markovEdge_congr rfl (by
            congr 1; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)) he
        · by_cases h2 : t.1 + 1 = a.1
          · have hmod : (t.1 + 1) % r' = a.1 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
            simp only [show t.1 < a.1 by omega, hmod, lt_irrefl, ↓reduceDIte]
            have he := hJedge ⟨t.1, by omega⟩
            have hJa : J ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ = J a := by
              congr 1; apply Fin.ext; dsimp only
              rw [Nat.mod_eq_of_lt (by omega)]; exact h2
            rw [hJa, hab] at he
            exact markovEdge_congr rfl (by congr 1; apply Fin.ext; dsimp only; omega) he
          · by_cases h3 : t.1 + 1 < r'
            · have hmod : (t.1 + 1) % r' = t.1 + 1 := Nat.mod_eq_of_lt h3
              simp only [show ¬ t.1 < a.1 by omega, hmod,
                show ¬ t.1 + 1 < a.1 by omega, ↓reduceDIte]
              have he := hJedge ⟨t.1 + (b.1 - a.1), by omega⟩
              exact markovEdge_congr rfl (by
                congr 1; apply Fin.ext; dsimp only
                rw [Nat.mod_eq_of_lt (by omega)]; omega) he
            · have htlast : t.1 + 1 = r' := by omega
              have hmod : (t.1 + 1) % r' = 0 := by rw [htlast, Nat.mod_self]
              simp only [show ¬ t.1 < a.1 by omega, hmod, show 0 < a.1 by omega, ↓reduceDIte]
              have he := hJedge ⟨r - 1, by omega⟩
              have hrm : (r - 1 + 1) % r = 0 := by
                rw [show r - 1 + 1 = r by omega, Nat.mod_self]
              exact markovEdge_congr (by congr 1; apply Fin.ext; dsimp only; omega)
                (by congr 1; apply Fin.ext; dsimp only; exact hrm) he
    · exact hne (Fin.ext (by
        have hba : J b = J a := hab.symm
        exfalso
        have hb1 : 1 ≤ b.1 := by
          by_contra hb0
          have : b.1 = 0 := by omega
          have hJb : J b = k := by convert hJ0 using 2; exact Fin.ext this
          exact hJne a (by omega) (hab.trans hJb)
        let r' := r - (a.1 - b.1)
        have hr'_eq : r' = r - (a.1 - b.1) := rfl
        apply hr_min r' (by omega)
        refine ⟨by omega, fun t => if ht : t.1 < b.1 then J ⟨t.1, by omega⟩
          else J ⟨t.1 + (a.1 - b.1), by omega⟩, ?_, ?_, ?_⟩
        · simp only [show 0 < b.1 by omega, ↓reduceDIte]; exact hJ0
        · intro t ht1
          have ht_lt : t.1 < r' := t.2
          by_cases ht : t.1 < b.1
          · simp only [ht, ↓reduceDIte]; exact hJne ⟨t.1, by omega⟩ ht1
          · simp only [ht, ↓reduceDIte]
            exact hJne ⟨t.1 + (a.1 - b.1), by omega⟩ (by dsimp only; omega)
        · intro t
          have ht_lt : t.1 < r' := t.2
          by_cases h1 : t.1 + 1 < b.1
          · have hmod : (t.1 + 1) % r' = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [show t.1 < b.1 by omega, hmod, h1, ↓reduceDIte]
            have he := hJedge ⟨t.1, by omega⟩
            exact markovEdge_congr rfl (by
              congr 1; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)) he
          · by_cases h2 : t.1 + 1 = b.1
            · have hmod : (t.1 + 1) % r' = b.1 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
              simp only [show t.1 < b.1 by omega, hmod, lt_irrefl, ↓reduceDIte]
              have he := hJedge ⟨t.1, by omega⟩
              have hJb : J ⟨(t.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ = J b := by
                congr 1; apply Fin.ext; dsimp only
                rw [Nat.mod_eq_of_lt (by omega)]; exact h2
              rw [hJb, hba] at he
              exact markovEdge_congr rfl (by congr 1; apply Fin.ext; dsimp only; omega) he
            · by_cases h3 : t.1 + 1 < r'
              · have hmod : (t.1 + 1) % r' = t.1 + 1 := Nat.mod_eq_of_lt h3
                simp only [show ¬ t.1 < b.1 by omega, hmod,
                  show ¬ t.1 + 1 < b.1 by omega, ↓reduceDIte]
                have he := hJedge ⟨t.1 + (a.1 - b.1), by omega⟩
                exact markovEdge_congr rfl (by
                  congr 1; apply Fin.ext; dsimp only
                  rw [Nat.mod_eq_of_lt (by omega)]; omega) he
              · have htlast : t.1 + 1 = r' := by omega
                have hmod : (t.1 + 1) % r' = 0 := by rw [htlast, Nat.mod_self]
                simp only [show ¬ t.1 < b.1 by omega, hmod, show 0 < b.1 by omega, ↓reduceDIte]
                have he := hJedge ⟨r - 1, by omega⟩
                have hrm : (r - 1 + 1) % r = 0 := by
                  rw [show r - 1 + 1 = r by omega, Nat.mod_self]
                exact markovEdge_congr (by congr 1; apply Fin.ext; dsimp only; omega)
                  (by congr 1; apply Fin.ext; dsimp only; exact hrm) he))
  have hr_le : r ≤ m - 1 := by
    have hcard := Fintype.card_le_of_injective J hJinj
    simpa using hcard
  -- No forward chords: `markovEdge σ (J a) (J b) → b.1 ≤ a.1 + 1`.
  have hnochord : ∀ a b : Fin r, markovEdge σ (J a) (J b) → b.1 ≤ a.1 + 1 := by
    intro a b hab
    have ha_lt : a.1 < r := a.2
    have hb_lt : b.1 < r := b.2
    by_contra hgt
    push Not at hgt
    let r' := r - (b.1 - a.1 - 1)
    have hr'_eq : r' = r - (b.1 - a.1 - 1) := rfl
    apply hr_min r' (by omega)
    refine ⟨by omega, fun t => if ht : t.1 ≤ a.1 then J ⟨t.1, by omega⟩
      else J ⟨t.1 + (b.1 - a.1 - 1), by omega⟩, ?_, ?_, ?_⟩
    · simp only [Nat.zero_le, ↓reduceDIte]; exact hJ0
    · intro t ht1
      have ht_lt : t.1 < r' := t.2
      by_cases ht : t.1 ≤ a.1
      · simp only [ht, ↓reduceDIte]; exact hJne ⟨t.1, by omega⟩ ht1
      · simp only [ht, ↓reduceDIte]
        exact hJne ⟨t.1 + (b.1 - a.1 - 1), by omega⟩ (by dsimp only; omega)
    · intro t
      have ht_lt : t.1 < r' := t.2
      by_cases h1 : t.1 < a.1
      · have hmod : (t.1 + 1) % r' = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [show t.1 ≤ a.1 by omega, hmod, show t.1 + 1 ≤ a.1 by omega, ↓reduceDIte]
        have he := hJedge ⟨t.1, by omega⟩
        exact markovEdge_congr rfl (by
          congr 1; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)) he
      · by_cases h2 : t.1 = a.1
        · have hmod : (t.1 + 1) % r' = a.1 + 1 := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
          simp only [show t.1 ≤ a.1 by omega, hmod, show ¬ a.1 + 1 ≤ a.1 by omega, ↓reduceDIte]
          exact markovEdge_congr (by congr 1; exact Fin.ext h2.symm)
            (by congr 1; apply Fin.ext; dsimp only; omega) hab
        · by_cases h3 : t.1 + 1 < r'
          · have hmod : (t.1 + 1) % r' = t.1 + 1 := Nat.mod_eq_of_lt h3
            simp only [show ¬ t.1 ≤ a.1 by omega, hmod,
              show ¬ t.1 + 1 ≤ a.1 by omega, ↓reduceDIte]
            have he := hJedge ⟨t.1 + (b.1 - a.1 - 1), by omega⟩
            exact markovEdge_congr rfl (by
              congr 1; apply Fin.ext; dsimp only
              rw [Nat.mod_eq_of_lt (by omega)]; omega) he
          · have htlast : t.1 + 1 = r' := by omega
            have hmod : (t.1 + 1) % r' = 0 := by rw [htlast, Nat.mod_self]
            simp only [show ¬ t.1 ≤ a.1 by omega, hmod, Nat.zero_le, ↓reduceDIte]
            have he := hJedge ⟨r - 1, by omega⟩
            have hrm : (r - 1 + 1) % r = 0 := by
              rw [show r - 1 + 1 = r by omega, Nat.mod_self]
            exact markovEdge_congr (by congr 1; apply Fin.ext; dsimp only; omega)
              (by congr 1; apply Fin.ext; dsimp only; exact hrm) he
  -- No early return to `J 0`: `1 ≤ a.1 → a.1 + 1 < r → ¬ markovEdge σ (J a) (J 0)`.
  have hnoreturn : ∀ a : Fin r, 1 ≤ a.1 → a.1 + 1 < r →
      ¬ markovEdge σ (J a) (J ⟨0, by omega⟩) := by
    intro a ha1 halt hret
    let r' := a.1 + 1
    apply hr_min r' (by omega)
    refine ⟨by omega, fun t => J ⟨t.1, by omega⟩, hJ0,
      fun t ht1 => hJne ⟨t.1, by omega⟩ ht1, ?_⟩
    intro t
    have ht_lt : t.1 < r' := t.2
    by_cases hlast : t.1 + 1 < r'
    · have hmod : (t.1 + 1) % r' = t.1 + 1 := Nat.mod_eq_of_lt hlast
      have he := hJedge ⟨t.1, by omega⟩
      exact markovEdge_congr rfl (by
        congr 1; apply Fin.ext; dsimp only
        rw [hmod, Nat.mod_eq_of_lt (by omega)]) he
    · have hteq : t.1 = a.1 := by omega
      have hmod : (t.1 + 1) % r' = 0 := by rw [show t.1 + 1 = r' by omega, Nat.mod_self]
      exact markovEdge_congr (by congr 1; exact Fin.ext hteq.symm)
        (by congr 1; exact Fin.ext hmod.symm) hret
  exact ⟨r, hr2, hr_le, J, hJ0, hJinj, hJedge, hnochord, hnoreturn⟩

/-- Inductive invariant for a Štefan cycle in the positive orientation (`J 1 = k - 1`). -/
private def StefanInv {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : Fin (m - 1))
    (J : Fin (m - 1) → Fin (m - 1)) (t : ℕ) : Prop :=
  ∀ ht : t < m - 1,
    (t % 2 = 0 →
      (J ⟨t, ht⟩).1 = k.1 + t / 2 ∧
      t / 2 + 1 ≤ k.1 ∧
      ∃ hbd : k.1 + t / 2 + 1 < m, (σ ⟨k.1 + t / 2 + 1, hbd⟩).1 = k.1 - t / 2 - 1) ∧
    (t % 2 = 1 →
      t / 2 + 1 ≤ k.1 ∧
      (J ⟨t, ht⟩).1 = k.1 - t / 2 - 1 ∧
      (t + 1 < m - 1 →
        ∃ hbd : k.1 - t / 2 - 1 < m,
          k.1 + t / 2 + 2 < m ∧ (σ ⟨k.1 - t / 2 - 1, hbd⟩).1 = k.1 + t / 2 + 2))

private lemma stefan_even_step {m : ℕ} (hm : 5 ≤ m) (hodd : Odd m)
    (σ : Equiv.Perm (Fin m)) {k : Fin (m - 1)}
    (hσk : (σ ⟨k.1, by omega⟩).1 = k.1 + 1)
    (hσk1 : (σ ⟨k.1 + 1, by omega⟩).1 = k.1 - 1) (hkpos : 1 ≤ k.1)
    (J : Fin (m - 1) → Fin (m - 1)) (hJ0 : J ⟨0, by omega⟩ = k)
    (hJinj : Function.Injective J)
    (hJedge : ∀ t : Fin (m - 1),
      markovEdge σ (J t) (J ⟨(t.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩))
    (hnochord : ∀ a b : Fin (m - 1), markovEdge σ (J a) (J b) → b.1 ≤ a.1 + 1)
    (hnoreturn : ∀ a : Fin (m - 1), 1 ≤ a.1 → a.1 + 1 < m - 1 →
      ¬ markovEdge σ (J a) (J ⟨0, by omega⟩))
    {t : ℕ} (ht : t < m - 1) (heven : t % 2 = 0)
    (ih : ∀ u < t, StefanInv σ k J u) :
    (J ⟨t, ht⟩).1 = k.1 + t / 2 ∧ t / 2 + 1 ≤ k.1 ∧
      ∃ hbd : k.1 + t / 2 + 1 < m, (σ ⟨k.1 + t / 2 + 1, hbd⟩).1 = k.1 - t / 2 - 1 := by
  have hk_lt : k.1 < m - 1 := k.2
  by_cases ht0 : t = 0
  · subst ht0
    exact ⟨by simpa using congrArg Fin.val hJ0, hkpos, by omega, by simpa using hσk1⟩
  have hJbij : Function.Bijective J := (Finite.injective_iff_bijective).mp hJinj
  have hprev := (ih (t - 1) (by omega) (by omega)).2 (by omega)
  obtain ⟨hs_le, hJprev, hprev_σ⟩ := hprev
  obtain ⟨_, hbound, hσ_val⟩ := hprev_σ (by omega)
  have hσ_right : (σ ⟨k.1 - (t - 1) / 2, by omega⟩).1 = k.1 + t / 2 := by
    by_cases hs1 : t = 2
    · have heq : (⟨k.1 - (t - 1) / 2, by omega⟩ : Fin m) = ⟨k.1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [heq, hσk]; omega
    · obtain ⟨_, _, h2⟩ := (ih (t - 3) (by omega) (by omega)).2 (by omega)
      obtain ⟨_, _, h2σ⟩ := h2 (by omega)
      have heq : (⟨k.1 - (t - 1) / 2, by omega⟩ : Fin m) =
          ⟨k.1 - (t - 3) / 2 - 1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [heq, h2σ]; omega
  have hedge' : markovEdge σ (J ⟨t - 1, by omega⟩) (J ⟨t, ht⟩) := by
    have he := hJedge ⟨t - 1, by omega⟩
    have hmod : (t - 1 + 1) % (m - 1) = t := by
      rw [show t - 1 + 1 = t by omega]; exact Nat.mod_eq_of_lt ht
    exact markovEdge_congr rfl (by congr 1; exact Fin.ext hmod) he
  have hL0 : (⟨(J ⟨t - 1, by omega⟩).1, by omega⟩ : Fin m) =
      ⟨k.1 - (t - 1) / 2 - 1, by omega⟩ := Fin.ext hJprev
  have hR0 : (⟨(J ⟨t - 1, by omega⟩).1 + 1, by omega⟩ : Fin m) =
      ⟨k.1 - (t - 1) / 2, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  have hJt_eq : (J ⟨t, ht⟩).1 = k.1 + t / 2 := by
    have h1 := hedge'.1; have h2 := hedge'.2
    rw [hL0, hR0, hσ_val, hσ_right] at h1 h2
    rw [min_eq_right (by omega)] at h1
    rw [max_eq_left (by omega)] at h2
    omega
  have ht1_lt : t + 1 < m - 1 := by obtain ⟨q, rfl⟩ := hodd; omega
  have hσ_left : (σ ⟨k.1 + t / 2, by omega⟩).1 = k.1 - t / 2 := by
    obtain ⟨_, _, _, h2σ⟩ := (ih (t - 2) (by omega) (by omega)).1 (by omega)
    have heq : (⟨k.1 + t / 2, by omega⟩ : Fin m) =
        ⟨k.1 + (t - 2) / 2 + 1, by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [heq, h2σ]; omega
  have hL : (⟨(J ⟨t, ht⟩).1, by omega⟩ : Fin m) = ⟨k.1 + t / 2, by omega⟩ := Fin.ext hJt_eq
  have hR : (⟨(J ⟨t, ht⟩).1 + 1, by omega⟩ : Fin m) = ⟨k.1 + t / 2 + 1, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  have hσ_le_k : (σ ⟨k.1 + t / 2 + 1, by omega⟩).1 ≤ k.1 := by
    by_contra hgt; push Not at hgt
    apply hnoreturn ⟨t, ht⟩ (by dsimp only; omega) (by dsimp only; omega)
    refine ⟨?_, ?_⟩
    · rw [hL, hR, hσ_left, hJ0, min_eq_left (by omega)]; omega
    · rw [hL, hR, hσ_left, hJ0, max_eq_right (by omega)]; omega
  have hseen : ∀ j : Fin (m - 1), k.1 - t / 2 ≤ j.1 → j.1 ≤ k.1 + t / 2 →
      ∃ u : Fin (m - 1), u.1 ≤ t ∧ J u = j := by
    intro j hj1 hj2
    by_cases hjk : k.1 ≤ j.1
    · let u := 2 * (j.1 - k.1)
      refine ⟨⟨u, by omega⟩, by dsimp only; omega, Fin.ext ?_⟩
      by_cases hut : u = t
      · rw [show (⟨u, by omega⟩ : Fin (m - 1)) = ⟨t, ht⟩ from Fin.ext hut, hJt_eq]; omega
      · rw [((ih u (by omega) (by omega)).1 (by omega)).1]; omega
    · let u := 2 * (k.1 - j.1) - 1
      refine ⟨⟨u, by omega⟩, by dsimp only; omega, Fin.ext ?_⟩
      rw [((ih u (by omega) (by omega)).2 (by omega)).2.1]; omega
  have hJt1_out : (J ⟨t + 1, ht1_lt⟩).1 < k.1 - t / 2 ∨
      k.1 + t / 2 < (J ⟨t + 1, ht1_lt⟩).1 := by
    by_contra hmid; push Not at hmid
    obtain ⟨u, hu_le, hu_eq⟩ := hseen (J ⟨t + 1, ht1_lt⟩) hmid.1 hmid.2
    have hval := congrArg Fin.val (hJinj hu_eq)
    dsimp only at hval; omega
  have hedge_t' : markovEdge σ (J ⟨t, ht⟩) (J ⟨t + 1, ht1_lt⟩) := by
    have he := hJedge ⟨t, ht⟩
    exact markovEdge_congr rfl (by congr 1; exact Fin.ext (Nat.mod_eq_of_lt ht1_lt)) he
  have hσ_lt : (σ ⟨k.1 + t / 2 + 1, by omega⟩).1 < k.1 - t / 2 := by
    have h1 := hedge_t'.1; have h2 := hedge_t'.2
    rw [hL, hR, hσ_left] at h1 h2
    rcases le_total (k.1 - t / 2) (σ ⟨k.1 + t / 2 + 1, by omega⟩).1 with hle | hle
    · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
      rcases hJt1_out with hlo | hhi <;> omega
    · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
      rcases hJt1_out with hlo | hhi <;> omega
  have hσ_ge : k.1 - t / 2 - 1 ≤ (σ ⟨k.1 + t / 2 + 1, by omega⟩).1 := by
    by_contra htoo_lo; push Not at htoo_lo
    let j₁ : Fin (m - 1) := ⟨k.1 - t / 2 - 1, by omega⟩
    let j₂ : Fin (m - 1) := ⟨k.1 - t / 2 - 2, by omega⟩
    have hj₁_edge : markovEdge σ (J ⟨t, ht⟩) j₁ := by
      refine ⟨?_, ?_⟩
      · rw [hL, hR, hσ_left, min_eq_right (by omega)]; dsimp only [j₁]; omega
      · rw [hL, hR, hσ_left, max_eq_left (by omega)]; dsimp only [j₁]; omega
    have hj₂_edge : markovEdge σ (J ⟨t, ht⟩) j₂ := by
      refine ⟨?_, ?_⟩
      · rw [hL, hR, hσ_left, min_eq_right (by omega)]; dsimp only [j₂]; omega
      · rw [hL, hR, hσ_left, max_eq_left (by omega)]; dsimp only [j₂]; omega
    obtain ⟨b₁, hb₁⟩ := hJbij.2 j₁
    obtain ⟨b₂, hb₂⟩ := hJbij.2 j₂
    have hb₁_le : b₁.1 ≤ t + 1 := hnochord ⟨t, ht⟩ b₁ (by rwa [hb₁])
    have hb₂_le : b₂.1 ≤ t + 1 := hnochord ⟨t, ht⟩ b₂ (by rwa [hb₂])
    have hb_gt : ∀ b : Fin (m - 1), (J b).1 < k.1 - t / 2 → t < b.1 := by
      intro b hb_lt
      by_contra hle; push Not at hle
      by_cases hbe : b.1 % 2 = 0
      · by_cases hbt : b.1 = t
        · rw [show J b = J ⟨t, ht⟩ from by congr 1; exact Fin.ext hbt, hJt_eq] at hb_lt; omega
        · have := ((ih b.1 (by omega) b.2).1 hbe).1
          rw [show (⟨b.1, b.2⟩ : Fin (m - 1)) = b from rfl] at this; omega
      · have := ((ih b.1 (by omega) b.2).2 (by omega)).2.1
        rw [show (⟨b.1, b.2⟩ : Fin (m - 1)) = b from rfl] at this; omega
    have hb₁_gt := hb_gt b₁ (by rw [hb₁]; dsimp only [j₁]; omega)
    have hb₂_gt := hb_gt b₂ (by rw [hb₂]; dsimp only [j₂]; omega)
    have hbeq : b₁ = b₂ := Fin.ext (by omega)
    rw [hbeq] at hb₁
    have := congrArg Fin.val (hb₁.symm.trans hb₂)
    dsimp only [j₁, j₂] at this; omega
  exact ⟨hJt_eq, by omega, by omega, by omega⟩

private lemma stefan_odd_step {m : ℕ} (hm : 5 ≤ m)
    (σ : Equiv.Perm (Fin m)) {k : Fin (m - 1)}
    (hσk : (σ ⟨k.1, by omega⟩).1 = k.1 + 1)
    (J : Fin (m - 1) → Fin (m - 1)) (hJ0 : J ⟨0, by omega⟩ = k)
    (hJ1 : J ⟨1, by omega⟩ = ⟨k.1 - 1, by omega⟩)
    (hJinj : Function.Injective J)
    (hJedge : ∀ t : Fin (m - 1),
      markovEdge σ (J t) (J ⟨(t.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩))
    (hnochord : ∀ a b : Fin (m - 1), markovEdge σ (J a) (J b) → b.1 ≤ a.1 + 1)
    (hnoreturn : ∀ a : Fin (m - 1), 1 ≤ a.1 → a.1 + 1 < m - 1 →
      ¬ markovEdge σ (J a) (J ⟨0, by omega⟩))
    {t : ℕ} (ht : t < m - 1) (hodd_t : t % 2 = 1)
    (ih : ∀ u < t, StefanInv σ k J u) :
    t / 2 + 1 ≤ k.1 ∧ (J ⟨t, ht⟩).1 = k.1 - t / 2 - 1 ∧
      (t + 1 < m - 1 →
        ∃ hbd : k.1 - t / 2 - 1 < m,
          k.1 + t / 2 + 2 < m ∧ (σ ⟨k.1 - t / 2 - 1, hbd⟩).1 = k.1 + t / 2 + 2) := by
  have hk_lt : k.1 < m - 1 := k.2
  have hJbij : Function.Bijective J := (Finite.injective_iff_bijective).mp hJinj
  obtain ⟨hJprev, hs_le, hbd_prev, hσ_prev⟩ := (ih (t - 1) (by omega) (by omega)).1 (by omega)
  have hJt_eq : (J ⟨t, ht⟩).1 = k.1 - t / 2 - 1 := by
    by_cases ht1 : t = 1
    · subst ht1; simpa using congrArg Fin.val hJ1
    · obtain ⟨_, _, _, h2σ⟩ := (ih (t - 3) (by omega) (by omega)).1 (by omega)
      have hσ_left : (σ ⟨k.1 + (t - 1) / 2, by omega⟩).1 = k.1 - (t - 1) / 2 := by
        have heq : (⟨k.1 + (t - 1) / 2, by omega⟩ : Fin m) =
            ⟨k.1 + (t - 3) / 2 + 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [heq, h2σ]; omega
      have hedge' : markovEdge σ (J ⟨t - 1, by omega⟩) (J ⟨t, ht⟩) := by
        have he := hJedge ⟨t - 1, by omega⟩
        have hmod : (t - 1 + 1) % (m - 1) = t := by
          rw [show t - 1 + 1 = t by omega]; exact Nat.mod_eq_of_lt ht
        exact markovEdge_congr rfl (by congr 1; exact Fin.ext hmod) he
      have hL : (⟨(J ⟨t - 1, by omega⟩).1, by omega⟩ : Fin m) =
          ⟨k.1 + (t - 1) / 2, by omega⟩ := Fin.ext hJprev
      have hR : (⟨(J ⟨t - 1, by omega⟩).1 + 1, by omega⟩ : Fin m) =
          ⟨k.1 + (t - 1) / 2 + 1, hbd_prev⟩ := by
        apply Fin.ext; dsimp only; omega
      have h1 := hedge'.1; have h2 := hedge'.2
      rw [hL, hR, hσ_left, hσ_prev] at h1 h2
      rw [min_eq_right (by omega)] at h1
      rw [max_eq_left (by omega)] at h2
      omega
  refine ⟨by omega, hJt_eq, fun ht1_lt => ?_⟩
  have hσ_right : (σ ⟨k.1 - t / 2, by omega⟩).1 = k.1 + t / 2 + 1 := by
    by_cases ht1 : t = 1
    · have heq : (⟨k.1 - t / 2, by omega⟩ : Fin m) = ⟨k.1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [heq, hσk]; omega
    · obtain ⟨_, _, h2⟩ := (ih (t - 2) (by omega) (by omega)).2 (by omega)
      obtain ⟨_, _, h2σ⟩ := h2 (by omega)
      have heq : (⟨k.1 - t / 2, by omega⟩ : Fin m) =
          ⟨k.1 - (t - 2) / 2 - 1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [heq, h2σ]; omega
  have hL : (⟨(J ⟨t, ht⟩).1, by omega⟩ : Fin m) = ⟨k.1 - t / 2 - 1, by omega⟩ := Fin.ext hJt_eq
  have hR : (⟨(J ⟨t, ht⟩).1 + 1, by omega⟩ : Fin m) = ⟨k.1 - t / 2, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  have hσ_ge_k1 : k.1 + 1 ≤ (σ ⟨k.1 - t / 2 - 1, by omega⟩).1 := by
    by_contra hlt; push Not at hlt
    apply hnoreturn ⟨t, ht⟩ (by dsimp only; omega) (by dsimp only; omega)
    refine ⟨?_, ?_⟩
    · rw [hL, hR, hσ_right, hJ0, min_eq_left (by omega)]; omega
    · rw [hL, hR, hσ_right, hJ0, max_eq_right (by omega)]; omega
  have hseen : ∀ j : Fin (m - 1), k.1 - t / 2 - 1 ≤ j.1 → j.1 ≤ k.1 + t / 2 →
      ∃ u : Fin (m - 1), u.1 ≤ t ∧ J u = j := by
    intro j hj1 hj2
    by_cases hjk : k.1 ≤ j.1
    · let u := 2 * (j.1 - k.1)
      refine ⟨⟨u, by omega⟩, by dsimp only; omega, Fin.ext ?_⟩
      rw [((ih u (by omega) (by omega)).1 (by omega)).1]; omega
    · let u := 2 * (k.1 - j.1) - 1
      refine ⟨⟨u, by omega⟩, by dsimp only; omega, Fin.ext ?_⟩
      by_cases hut : u = t
      · rw [show (⟨u, by omega⟩ : Fin (m - 1)) = ⟨t, ht⟩ from Fin.ext hut, hJt_eq]; omega
      · rw [((ih u (by omega) (by omega)).2 (by omega)).2.1]; omega
  have hJt1_out : (J ⟨t + 1, ht1_lt⟩).1 < k.1 - t / 2 - 1 ∨
      k.1 + t / 2 < (J ⟨t + 1, ht1_lt⟩).1 := by
    by_contra hmid; push Not at hmid
    obtain ⟨u, hu_le, hu_eq⟩ := hseen (J ⟨t + 1, ht1_lt⟩) hmid.1 hmid.2
    have hval := congrArg Fin.val (hJinj hu_eq)
    dsimp only at hval; omega
  have hedge_t' : markovEdge σ (J ⟨t, ht⟩) (J ⟨t + 1, ht1_lt⟩) := by
    have he := hJedge ⟨t, ht⟩
    exact markovEdge_congr rfl (by congr 1; exact Fin.ext (Nat.mod_eq_of_lt ht1_lt)) he
  have hσ_gt : k.1 + t / 2 + 1 < (σ ⟨k.1 - t / 2 - 1, by omega⟩).1 := by
    have h1 := hedge_t'.1; have h2 := hedge_t'.2
    rw [hL, hR, hσ_right] at h1 h2
    rcases le_total (σ ⟨k.1 - t / 2 - 1, by omega⟩).1 (k.1 + t / 2 + 1) with hle | hle
    · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
      rcases hJt1_out with hlo | hhi <;> omega
    · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
      rcases hJt1_out with hlo | hhi <;> omega
  have hbd_m : k.1 + t / 2 + 2 < m := by
    have := (σ ⟨k.1 - t / 2 - 1, by omega⟩).2; omega
  have hσ_le : (σ ⟨k.1 - t / 2 - 1, by omega⟩).1 ≤ k.1 + t / 2 + 2 := by
    by_contra htoo_hi; push Not at htoo_hi
    have hbd_m2 : k.1 + t / 2 + 2 < m - 1 := by
      have := (σ ⟨k.1 - t / 2 - 1, by omega⟩).2; omega
    let j₁ : Fin (m - 1) := ⟨k.1 + t / 2 + 1, by omega⟩
    let j₂ : Fin (m - 1) := ⟨k.1 + t / 2 + 2, hbd_m2⟩
    have hj₁_edge : markovEdge σ (J ⟨t, ht⟩) j₁ := by
      refine ⟨?_, ?_⟩
      · rw [hL, hR, hσ_right, min_eq_right (by omega)]
      · rw [hL, hR, hσ_right, max_eq_left (by omega)]; dsimp only [j₁]; omega
    have hj₂_edge : markovEdge σ (J ⟨t, ht⟩) j₂ := by
      refine ⟨?_, ?_⟩
      · rw [hL, hR, hσ_right, min_eq_right (by omega)]; dsimp only [j₂]; omega
      · rw [hL, hR, hσ_right, max_eq_left (by omega)]; dsimp only [j₂]; omega
    obtain ⟨b₁, hb₁⟩ := hJbij.2 j₁
    obtain ⟨b₂, hb₂⟩ := hJbij.2 j₂
    have hb₁_le : b₁.1 ≤ t + 1 := hnochord ⟨t, ht⟩ b₁ (by rwa [hb₁])
    have hb₂_le : b₂.1 ≤ t + 1 := hnochord ⟨t, ht⟩ b₂ (by rwa [hb₂])
    have hb_gt : ∀ b : Fin (m - 1), k.1 + t / 2 < (J b).1 → t < b.1 := by
      intro b hb_hi
      by_contra hle; push Not at hle
      by_cases hbe : b.1 % 2 = 0
      · have := ((ih b.1 (by omega) b.2).1 hbe).1
        rw [show (⟨b.1, b.2⟩ : Fin (m - 1)) = b from rfl] at this; omega
      · by_cases hbt : b.1 = t
        · rw [show J b = J ⟨t, ht⟩ from by congr 1; exact Fin.ext hbt, hJt_eq] at hb_hi; omega
        · have := ((ih b.1 (by omega) b.2).2 (by omega)).2.1
          rw [show (⟨b.1, b.2⟩ : Fin (m - 1)) = b from rfl] at this; omega
    have hb₁_gt := hb_gt b₁ (by rw [hb₁]; dsimp only [j₁]; omega)
    have hb₂_gt := hb_gt b₂ (by rw [hb₂]; dsimp only [j₂]; omega)
    have hbeq : b₁ = b₂ := Fin.ext (by omega)
    rw [hbeq] at hb₁
    have := congrArg Fin.val (hb₁.symm.trans hb₂)
    dsimp only [j₁, j₂] at this; omega
  exact ⟨by omega, hbd_m, by omega⟩

/-- Štefan back-edges for a Hamiltonian chordless cycle of odd period $m \ge 5$ in the
positive orientation (`J 1 = k - 1`): the last interval $J_{m-2}$ covers every even-indexed
interval $J_{2s}$ ($2s < m - 1$). -/
private lemma stefan_back_edges_pos {m : ℕ} (hm : 5 ≤ m) (hodd : Odd m)
    (σ : Equiv.Perm (Fin m)) {k : Fin (m - 1)}
    (hσk : (σ ⟨k.1, by omega⟩).1 = k.1 + 1)
    (hσk1 : (σ ⟨k.1 + 1, by omega⟩).1 = k.1 - 1) (hkpos : 1 ≤ k.1)
    (J : Fin (m - 1) → Fin (m - 1))
    (hJ0 : J ⟨0, by omega⟩ = k)
    (hJ1 : J ⟨1, by omega⟩ = ⟨k.1 - 1, by omega⟩)
    (hJinj : Function.Injective J)
    (hJedge : ∀ t : Fin (m - 1),
      markovEdge σ (J t) (J ⟨(t.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩))
    (hnochord : ∀ a b : Fin (m - 1), markovEdge σ (J a) (J b) → b.1 ≤ a.1 + 1)
    (hnoreturn : ∀ a : Fin (m - 1), 1 ≤ a.1 → a.1 + 1 < m - 1 →
      ¬ markovEdge σ (J a) (J ⟨0, by omega⟩)) :
    ∀ s : ℕ, (hs : 2 * s < m - 1) →
      markovEdge σ (J ⟨m - 2, by omega⟩) (J ⟨2 * s, hs⟩) := by
  have hinv : ∀ t : ℕ, StefanInv σ k J t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      exact ⟨fun hev => stefan_even_step hm hodd σ hσk hσk1 hkpos J hJ0 hJinj hJedge
          hnochord hnoreturn ht hev ih,
        fun hod => stefan_odd_step hm σ hσk J hJ0 hJ1 hJinj hJedge
          hnochord hnoreturn ht hod ih⟩
  obtain ⟨q, rfl⟩ := hodd
  have hlast := (hinv (2 * q - 1) (by omega)).2 (by omega)
  have hprev_last := (hinv (2 * q - 2) (by omega)).1 (by omega)
  have hprev2 := (hinv (2 * q - 3) (by omega)).2 (by omega)
  have hk_eq : k.1 = q := by
    have h1 := hlast.1
    have h2 : (J ⟨2 * q - 2, by omega⟩).1 < 2 * q := (J ⟨2 * q - 2, by omega⟩).2
    have h3 := hprev_last.1
    omega
  have hJlast : (J ⟨2 * q - 1, by omega⟩).1 = 0 := by
    have := hlast.2.1; omega
  have hσ1 : (σ ⟨1, by omega⟩).1 = 2 * q := by
    obtain ⟨_, _, h2σ⟩ := hprev2.2.2 (by omega)
    have heq : (⟨1, by omega⟩ : Fin (2 * q + 1)) =
        ⟨k.1 - (2 * q - 3) / 2 - 1, by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [heq, h2σ]; omega
  have hret' : markovEdge σ (J ⟨2 * q - 1, by omega⟩) k := by
    have hret := hJedge ⟨2 * q - 1, by omega⟩
    have hmod0 : (2 * q - 1 + 1) % (2 * q + 1 - 1) = 0 := by
      have heq : 2 * q - 1 + 1 = 2 * q + 1 - 1 :=
        (Nat.sub_add_cancel (by omega : 1 ≤ 2 * q)).trans (Nat.add_sub_cancel (2 * q) 1).symm
      rw [heq, Nat.mod_self]
    exact markovEdge_congr rfl
      ((congrArg J (by apply Fin.ext; dsimp only; exact hmod0)).trans hJ0) hret
  have hL0 : (⟨(J ⟨2 * q - 1, by omega⟩).1, by omega⟩ : Fin (2 * q + 1)) = ⟨0, by omega⟩ :=
    Fin.ext hJlast
  have hR1 : (⟨(J ⟨2 * q - 1, by omega⟩).1 + 1, by omega⟩ : Fin (2 * q + 1)) = ⟨1, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  have hσ0_le : (σ ⟨0, by omega⟩).1 ≤ q := by
    have h1 := hret'.1
    have h0lt := (σ ⟨0, by omega⟩).2
    rw [hL0, hR1, hσ1, min_eq_left (by omega)] at h1
    omega
  intro s hs
  have hJ2s := ((hinv (2 * s) hs).1 (by omega)).1
  have hJ2s_val : (J ⟨2 * s, hs⟩).1 = q + s := by omega
  have hJeqlast : J ⟨2 * q + 1 - 2, by omega⟩ = J ⟨2 * q - 1, by omega⟩ := by
    congr 1
  rw [hJeqlast]
  refine ⟨?_, ?_⟩
  · rw [hL0, hR1, hσ1, hJ2s_val, min_eq_left (by omega)]; omega
  · rw [hL0, hR1, hσ1, hJ2s_val, max_eq_right (by omega)]; omega

/-- Štefan back-edges for ANY orientation: for a chordless Hamiltonian cycle of odd period
$m \ge 3$, $J_{m-2}$ covers $J_{2s}$ for every $2s < m - 1$. -/
private lemma stefan_back_edges {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (σ : Equiv.Perm (Fin m)) {k : Fin (m - 1)}
    (hk1 : k.1 + 1 ≤ (σ ⟨k.1, by omega⟩).1)
    (hk2 : (σ ⟨k.1 + 1, by omega⟩).1 ≤ k.1)
    (J : Fin (m - 1) → Fin (m - 1))
    (hJ0 : J ⟨0, by omega⟩ = k)
    (hJinj : Function.Injective J)
    (hJedge : ∀ t : Fin (m - 1),
      markovEdge σ (J t) (J ⟨(t.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩))
    (hnochord : ∀ a b : Fin (m - 1), markovEdge σ (J a) (J b) → b.1 ≤ a.1 + 1)
    (hnoreturn : ∀ a : Fin (m - 1), 1 ≤ a.1 → a.1 + 1 < m - 1 →
      ¬ markovEdge σ (J a) (J ⟨0, by omega⟩)) :
    ∀ s : ℕ, (hs : 2 * s < m - 1) →
      markovEdge σ (J ⟨m - 2, by omega⟩) (J ⟨2 * s, hs⟩) := by
  by_cases hm3 : m = 3
  · subst hm3
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    have he := hJedge ⟨1, by omega⟩
    exact markovEdge_congr rfl (by congr 1; exact Fin.ext (by simp)) he
  · have hm5 : 5 ≤ m := by obtain ⟨q, rfl⟩ := hodd; omega
    have hJbij : Function.Bijective J := (Finite.injective_iff_bijective).mp hJinj
    have hk_only : ∀ j : Fin (m - 1), markovEdge σ k j →
        j = k ∨ j = J ⟨1, by omega⟩ := by
      intro j hj
      obtain ⟨b, rfl⟩ := hJbij.2 j
      have hble := hnochord ⟨0, by omega⟩ b (by rwa [hJ0])
      dsimp only at hble
      rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb0 | hb1
      · left; rw [← hJ0]; congr 1; exact Fin.ext hb0
      · right; congr 1; exact Fin.ext hb1
    have hJ1_ne : J ⟨1, by omega⟩ ≠ k := fun h => by
      have : (⟨1, by omega⟩ : Fin (m - 1)) = ⟨0, by omega⟩ := hJinj (h.trans hJ0.symm)
      have : (1 : ℕ) = 0 := congrArg Fin.val this; omega
    have hJ1_cov : markovEdge σ k (J ⟨1, by omega⟩) := by
      have he := hJedge ⟨0, by omega⟩
      have h1eq : J ⟨(0 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩ = J ⟨1, by omega⟩ := by
        congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rwa [hJ0, h1eq] at he
    have hmin_k : min (σ ⟨k.1, by omega⟩).1 (σ ⟨k.1 + 1, by omega⟩).1 =
        (σ ⟨k.1 + 1, by omega⟩).1 := min_eq_right (by omega)
    have hmax_k : max (σ ⟨k.1, by omega⟩).1 (σ ⟨k.1 + 1, by omega⟩).1 =
        (σ ⟨k.1, by omega⟩).1 := max_eq_left (by omega)
    have hspan : (σ ⟨k.1, by omega⟩).1 - (σ ⟨k.1 + 1, by omega⟩).1 = 2 := by
      have hge2 : 2 ≤ (σ ⟨k.1, by omega⟩).1 - (σ ⟨k.1 + 1, by omega⟩).1 := by
        have h1 := hJ1_cov.1; have h2 := hJ1_cov.2
        rw [hmin_k] at h1; rw [hmax_k] at h2
        have hne : (J ⟨1, by omega⟩).1 ≠ k.1 := fun h => hJ1_ne (Fin.ext h)
        omega
      have hle2 : (σ ⟨k.1, by omega⟩).1 - (σ ⟨k.1 + 1, by omega⟩).1 ≤ 2 := by
        by_contra hgt; push Not at hgt
        let a := (σ ⟨k.1 + 1, by omega⟩).1
        have hbd_σk : (σ ⟨k.1, by omega⟩).1 < m := (σ ⟨k.1, by omega⟩).2
        have h1 : markovEdge σ k ⟨a, by omega⟩ :=
          ⟨by rw [hmin_k], by rw [hmax_k]; dsimp only; omega⟩
        have h2 : markovEdge σ k ⟨a + 1, by omega⟩ :=
          ⟨by rw [hmin_k]; dsimp only; omega,
           by rw [hmax_k]; dsimp only; omega⟩
        have h3 : markovEdge σ k ⟨a + 2, by omega⟩ :=
          ⟨by rw [hmin_k]; dsimp only; omega,
           by rw [hmax_k]; dsimp only; omega⟩
        rcases hk_only ⟨a, by omega⟩ h1 with e1 | e1 <;>
        rcases hk_only ⟨a + 1, by omega⟩ h2 with e2 | e2 <;>
        rcases hk_only ⟨a + 2, by omega⟩ h3 with e3 | e3
        all_goals
          have he1 := congrArg Fin.val e1
          have he2 := congrArg Fin.val e2
          have he3 := congrArg Fin.val e3
          dsimp only at he1 he2 he3
          omega
      omega
    have hbd_σk : (σ ⟨k.1, by omega⟩).1 < m := (σ ⟨k.1, by omega⟩).2
    rcases (by omega : ((σ ⟨k.1, by omega⟩).1 = k.1 + 1 ∧ (σ ⟨k.1 + 1, by omega⟩).1 = k.1 - 1 ∧
        1 ≤ k.1) ∨
        ((σ ⟨k.1, by omega⟩).1 = k.1 + 2 ∧ (σ ⟨k.1 + 1, by omega⟩).1 = k.1 ∧
        k.1 + 2 < m)) with ⟨hσk, hσk1, hkpos⟩ | ⟨hσk, hσk1, hkbd⟩
    · have hJ1_eq : J ⟨1, by omega⟩ = ⟨k.1 - 1, by omega⟩ := by
        have h1 := hJ1_cov.1; have h2 := hJ1_cov.2
        rw [hmin_k, hσk1] at h1; rw [hmax_k, hσk] at h2
        have hne : (J ⟨1, by omega⟩).1 ≠ k.1 := fun h => hJ1_ne (Fin.ext h)
        apply Fin.ext; dsimp only; omega
      exact stefan_back_edges_pos hm5 hodd σ hσk hσk1 hkpos J hJ0 hJ1_eq hJinj hJedge
        hnochord hnoreturn
    · let σ' : Equiv.Perm (Fin m) := (Fin.revPerm.trans σ).trans Fin.revPerm
      let k' : Fin (m - 1) := Fin.rev k
      let J' : Fin (m - 1) → Fin (m - 1) := fun t => Fin.rev (J t)
      have hedge_rev : ∀ i j : Fin (m - 1),
          markovEdge σ' (Fin.rev i) (Fin.rev j) ↔ markovEdge σ i j := by
        intro i j
        have hi_lt : i.1 < m - 1 := i.2
        have hj_lt : j.1 < m - 1 := j.2
        have h1 : (σ' ⟨(Fin.rev i).1, by omega⟩).1 = m - 1 - (σ ⟨i.1 + 1, by omega⟩).1 := by
          have harg : (⟨(Fin.rev i).1, by omega⟩ : Fin m).rev = ⟨i.1 + 1, by omega⟩ := by
            apply Fin.ext; simp only [Fin.val_rev]; omega
          simp only [σ', Equiv.trans_apply, Fin.revPerm_apply]
          rw [harg]
          simp only [Fin.val_rev]
          have := (σ ⟨i.1 + 1, by omega⟩).2; omega
        have h2 : (σ' ⟨(Fin.rev i).1 + 1, by omega⟩).1 = m - 1 - (σ ⟨i.1, by omega⟩).1 := by
          have harg : (⟨(Fin.rev i).1 + 1, by omega⟩ : Fin m).rev = ⟨i.1, by omega⟩ := by
            apply Fin.ext; simp only [Fin.val_rev]; omega
          simp only [σ', Equiv.trans_apply, Fin.revPerm_apply]
          rw [harg]
          simp only [Fin.val_rev]
          have := (σ ⟨i.1, by omega⟩).2; omega
        have hi0 := (σ ⟨i.1, by omega⟩).2
        have hi1 := (σ ⟨i.1 + 1, by omega⟩).2
        dsimp only [markovEdge]
        rw [h1, h2]
        simp only [Fin.val_rev, min_le_iff, le_max_iff]
        constructor <;> intro h <;> omega
      have hk_lt : k.1 < m - 1 := k.2
      have hσ'k : (σ' ⟨k'.1, by omega⟩).1 = k'.1 + 1 := by
        have harg : (⟨k'.1, by omega⟩ : Fin m).rev = ⟨k.1 + 1, by omega⟩ := by
          apply Fin.ext; simp only [k', Fin.val_rev]; omega
        simp only [σ', Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, harg, hσk1]
        simp only [k', Fin.val_rev]; omega
      have hσ'k1 : (σ' ⟨k'.1 + 1, by omega⟩).1 = k'.1 - 1 := by
        have harg : (⟨k'.1 + 1, by omega⟩ : Fin m).rev = ⟨k.1, by omega⟩ := by
          apply Fin.ext; simp only [k', Fin.val_rev]; omega
        simp only [σ', Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, harg, hσk]
        simp only [k', Fin.val_rev]; omega
      have hJ1_eq : J ⟨1, by omega⟩ = ⟨k.1 + 1, by omega⟩ := by
        have h1 := hJ1_cov.1; have h2 := hJ1_cov.2
        rw [hmin_k, hσk1] at h1; rw [hmax_k, hσk] at h2
        have hne : (J ⟨1, by omega⟩).1 ≠ k.1 := fun h => hJ1_ne (Fin.ext h)
        apply Fin.ext; dsimp only; omega
      have hJ'1_eq : J' ⟨1, by omega⟩ = ⟨k'.1 - 1, by omega⟩ := by
        simp only [J', k', hJ1_eq, Fin.ext_iff, Fin.val_rev]; omega
      have hback' := stefan_back_edges_pos hm5 hodd σ' hσ'k hσ'k1
        (by simp only [k', Fin.val_rev]; omega) J'
        (by simp [J', k', hJ0]) hJ'1_eq
        (Fin.rev_injective.comp hJinj)
        (fun t => (hedge_rev _ _).mpr (hJedge t))
        (fun a b hab => hnochord a b ((hedge_rev _ _).mp hab))
        (fun a ha1 halt hret => hnoreturn a ha1 halt ((hedge_rev _ _).mp hret))
      intro s hs
      exact (hedge_rev _ _).mp (hback' s hs)

/-! ### Section 3: Orbit sorting and minimal-period extraction from Markov cycles -/

private lemma sorted_orbit {I : Set ℝ} {f : I → I} {m : ℕ} (hm : 1 ≤ m)
    {x₀ : I} (hx₀ : Function.minimalPeriod f x₀ = m) :
    ∃ (x : Fin m → I) (σ : Equiv.Perm (Fin m)),
      StrictMono x ∧
      (∀ i : Fin m, f (x i) = x (σ i)) ∧
      (∀ i : Fin m, Function.minimalPeriod σ i = m) ∧
      (∀ y : I, (∃ i : Fin m, x i = y) → Function.minimalPeriod f y = m) := by
  classical
  let O : Finset I := (Finset.range m).image fun t => f^[t] x₀
  have hinj : Set.InjOn (fun t => f^[t] x₀) (Finset.range m : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    exact Function.iterate_injOn_Iio_minimalPeriod
      (by rwa [hx₀]) (by rwa [hx₀]) heq
  have hcard : O.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  let e : Fin m ≃o O := O.orderIsoOfFin hcard
  let x : Fin m → I := fun i => (e i).1
  have hx_mono : StrictMono x := fun i j hij => e.strictMono hij
  have hx_mem : ∀ i : Fin m, x i ∈ O := fun i => (e i).2
  have hf_mem : ∀ y ∈ O, f y ∈ O := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at ht
    rw [← Function.iterate_succ_apply' f t x₀]
    by_cases hlast : t + 1 < m
    · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr hlast, rfl⟩
    · have ht1 : t + 1 = m := by omega
      rw [show t.succ = m from ht1, show f^[m] x₀ = x₀ from hx₀ ▸ Function.iterate_minimalPeriod]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  let σ_fun : Fin m → Fin m := fun i => e.symm ⟨f (x i), hf_mem (x i) (hx_mem i)⟩
  have hfx : ∀ i : Fin m, f (x i) = x (σ_fun i) := fun i => by
    simp only [x, σ_fun, OrderIso.apply_symm_apply]
  have hiter : ∀ t : ℕ, ∀ i : Fin m, f^[t] (x i) = x (σ_fun^[t] i) := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t iht =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht, hfx]
  have hmp_x : ∀ i : Fin m, Function.minimalPeriod f (x i) = m := by
    intro i
    obtain ⟨t, _, htx⟩ := Finset.mem_image.mp (hx_mem i)
    rw [← htx, Function.minimalPeriod_apply_iterate (hx := by
      rw [← Function.minimalPeriod_pos_iff_mem_periodicPts, hx₀]; omega), hx₀]
  have hmp_σ : ∀ i : Fin m, Function.minimalPeriod σ_fun i = m := by
    intro i
    have hiff : ∀ t, Function.IsPeriodicPt σ_fun t i ↔ Function.IsPeriodicPt f t (x i) := by
      intro t
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
      exact ⟨fun h => by rw [h], fun h => hx_mono.injective h⟩
    have h1 : Function.minimalPeriod σ_fun i = Function.minimalPeriod f (x i) := by
      apply le_antisymm
      · apply Nat.le_of_dvd (by rw [hmp_x i]; omega)
        exact Function.IsPeriodicPt.minimalPeriod_dvd
          ((hiff _).mpr (Function.isPeriodicPt_minimalPeriod f (x i)))
      · apply Nat.le_of_dvd (by
          rw [Function.minimalPeriod_pos_iff_mem_periodicPts]
          exact ⟨m, by omega, (hiff m).mpr
            (by rw [← hmp_x i]; exact Function.isPeriodicPt_minimalPeriod f (x i))⟩)
        refine Function.IsPeriodicPt.minimalPeriod_dvd ((hiff _).mp ?_)
        exact Function.isPeriodicPt_minimalPeriod σ_fun i
    rw [h1, hmp_x i]
  have hσ_inj : Function.Injective σ_fun := by
    intro i j hij
    have h1 : σ_fun^[m] i = i := by
      simpa [hmp_σ i] using Function.iterate_minimalPeriod (f := σ_fun) (x := i)
    have h2 : σ_fun^[m] j = j := by
      simpa [hmp_σ j] using Function.iterate_minimalPeriod (f := σ_fun) (x := j)
    have hm1 : m = (m - 1) + 1 := by omega
    have h1' : σ_fun^[(m - 1) + 1] i = i := hm1 ▸ h1
    have h2' : σ_fun^[(m - 1) + 1] j = j := hm1 ▸ h2
    rw [Function.iterate_succ_apply] at h1' h2'
    rw [← h1', ← h2', hij]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨x, σ, hx_mono, hfx, hmp_σ, ?_⟩
  rintro y ⟨i, rfl⟩
  exact hmp_x i

/-- Master minimal-period extraction from a Markov cycle `j : ℕ → Fin (m - 1)` of period `n`:
if `j` is primitive of period `n` and either `n < m` or `j` visits some interval 3 times
consecutively (ruling out orbit points when `m ≥ 3`), then `f` has a point of minimal period `n`. -/
private lemma exists_minimalPeriod_of_markov_cycle {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) {m : ℕ} (hm : 3 ≤ m)
    {x : Fin m → I} {σ : Equiv.Perm (Fin m)} (hx_mono : StrictMono x)
    (hfx : ∀ i : Fin m, f (x i) = x (σ i))
    (hmp_x : ∀ i : Fin m, Function.minimalPeriod f (x i) = m)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ → Fin (m - 1))
    (hj_per : ∀ t, j (t + n) = j t)
    (hj_edge : ∀ t, markovEdge σ (j t) (j (t + 1)))
    (hj_prim : ∀ d : ℕ, 0 < d → d < n → d ∣ n → ∃ t, j t ≠ j (t + d))
    (hno_orbit : n < m ∨ ∃ t₀, j t₀ = j (t₀ + 1) ∧ j t₀ = j (t₀ + 2)) :
    ∃ z : I, Function.minimalPeriod f z = n := by
  let u : ℕ → I := fun t => x ⟨(j t).1, by omega⟩
  let v : ℕ → I := fun t => x ⟨(j t).1 + 1, by omega⟩
  have hcov : ∀ t, Covers f (u t) (v t) (u (t + 1)) (v (t + 1)) := by
    intro t
    have he := hj_edge t
    have hlt1 : (⟨(j t).1, by omega⟩ : Fin m) < ⟨(j t).1 + 1, by omega⟩ := by simp
    have hlt2 : (⟨(j (t + 1)).1, by omega⟩ : Fin m) < ⟨(j (t + 1)).1 + 1, by omega⟩ := by simp
    refine covers_of_endpoints hI hf (hx_mono hlt1).le (hx_mono hlt2).le ?_ ?_
    · rw [show f (u t) = x (σ ⟨(j t).1, by omega⟩) from hfx _,
          show f (v t) = x (σ ⟨(j t).1 + 1, by omega⟩) from hfx _,
          ← hx_mono.monotone.map_min]
      exact hx_mono.monotone (show min (σ ⟨(j t).1, by omega⟩) (σ ⟨(j t).1 + 1, by omega⟩) ≤
        ⟨(j (t + 1)).1, by omega⟩ from he.1)
    · rw [show f (u t) = x (σ ⟨(j t).1, by omega⟩) from hfx _,
          show f (v t) = x (σ ⟨(j t).1 + 1, by omega⟩) from hfx _,
          ← hx_mono.monotone.map_max]
      exact hx_mono.monotone (show (⟨(j (t + 1)).1 + 1, by omega⟩ : Fin m) ≤
        max (σ ⟨(j t).1, by omega⟩) (σ ⟨(j t).1 + 1, by omega⟩) from he.2)
  obtain ⟨z, hz_fix, hz_stay⟩ := exists_periodic_of_cover_loop hI hf hn u v
    (fun t => by simp [u, hj_per t]) (fun t => by simp [v, hj_per t]) hcov
  refine ⟨z, ?_⟩
  let d := Function.minimalPeriod f z
  have hd_pos : 0 < d := by
    rw [Function.minimalPeriod_pos_iff_mem_periodicPts]
    exact ⟨n, by omega, hz_fix⟩
  have hd_dvd : d ∣ n := Function.IsPeriodicPt.minimalPeriod_dvd hz_fix
  have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
  by_contra hne
  have hd_lt : d < n := lt_of_le_of_ne hd_le hne
  obtain ⟨t, ht_ne⟩ := hj_prim d hd_pos hd_lt hd_dvd
  have h1 := hz_stay t
  have h2 := hz_stay (t + d)
  have heq_f : f^[t + d] z = f^[t] z := by
    rw [Function.iterate_add_apply, show f^[d] z = z from Function.iterate_minimalPeriod]
  rw [heq_f] at h2
  -- Since `f^[t] z ∈ I_{j t} ∩ I_{j (t + d)}` with `j t ≠ j (t + d)`, `f^[t] z` is an endpoint.
  have h_in_O : ∃ i : Fin m, f^[t] z = x i := by
    rcases lt_or_gt_of_ne (fun h => ht_ne (Fin.ext h)) with hlt | hgt
    · have hle : (j t).1 + 1 ≤ (j (t + d)).1 := hlt
      have hv_le_u : v t ≤ u (t + d) := hx_mono.monotone hle
      have hge : v t ≤ f^[t] z := hv_le_u.trans h2.1
      exact ⟨⟨(j t).1 + 1, by omega⟩, le_antisymm h1.2 hge⟩
    · have hle : (j (t + d)).1 + 1 ≤ (j t).1 := hgt
      have hv_le_u : v (t + d) ≤ u t := hx_mono.monotone hle
      have hge : v (t + d) ≤ f^[t] z := hv_le_u.trans h1.1
      exact ⟨⟨(j (t + d)).1 + 1, by omega⟩, le_antisymm h2.2 hge⟩
  obtain ⟨i, hi⟩ := h_in_O
  have hmp_ftz : Function.minimalPeriod f (f^[t] z) = m := by rw [hi]; exact hmp_x i
  have hz_perpts : z ∈ Function.periodicPts f := ⟨n, by omega, hz_fix⟩
  have hmp_z : d = m := by
    have := Function.minimalPeriod_apply_iterate (f := f) (n := t) (x := z) hz_perpts
    dsimp only [d]; linarith
  rcases hno_orbit with hlt_m | ⟨t₀, heq1, heq2⟩
  · omega
  · -- Three consecutive visits to the same basic interval `I_a` is impossible for an orbit point
    -- of period `m ≥ 3`, since `I_a` contains only 2 orbit points (`x a` and `x (a + 1)`).
    have h_is_x : ∀ s, ∃ r : Fin m, f^[s] z = x r := by
      -- Since `f^[t] z = x i` and `f^[m] z = z`, `z = f^[m - t % m] (f^[t] z)` is also in `O`.
      have hz_in : ∃ r₀ : Fin m, z = x r₀ := by
        have htm : ∃ q, f^[q] (f^[t] z) = z := by
          refine ⟨(m - t % m) % m, ?_⟩
          rw [← Function.iterate_add_apply]
          have hdiv : m ∣ (m - t % m) % m + t := by
            have h1 : ((m - t % m) % m + t) % m = 0 := by
              have hlt : t % m < m := Nat.mod_lt t (by omega)
              rw [Nat.add_mod, Nat.mod_mod]
              rcases eq_or_lt_of_le (Nat.zero_le (t % m)) with ht0 | htpos
              · rw [← ht0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.zero_mod]
              · rw [Nat.mod_eq_of_lt (by omega : m - t % m < m), Nat.sub_add_cancel hlt.le,
                  Nat.mod_self]
            exact Nat.dvd_of_mod_eq_zero h1
          obtain ⟨c, hc⟩ := hdiv
          rw [hc]
          have hiter_m : ∀ c', f^[m * c'] z = z := by
            intro c'
            induction c' with
            | zero => simp
            | succ c' ihc =>
              rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihc,
                show f^[m] z = z from hmp_z ▸ Function.iterate_minimalPeriod]
          exact hiter_m c
        obtain ⟨q, hq⟩ := htm
        rw [hi] at hq
        have hiter_x : ∀ q', f^[q'] (x i) = x (σ^[q'] i) := by
          intro q'
          induction q' with
          | zero => simp
          | succ q' ihq =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihq, hfx]
        exact ⟨σ^[q] i, hq.symm.trans (hiter_x q)⟩
      obtain ⟨r₀, hr₀⟩ := hz_in
      intro s
      have hiter_x : ∀ q', f^[q'] (x r₀) = x (σ^[q'] r₀) := by
        intro q'
        induction q' with
        | zero => simp
        | succ q' ihq =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihq, hfx]
      exact ⟨σ^[s] r₀, by rw [hr₀, hiter_x s]⟩
    obtain ⟨r₀, hr₀⟩ := h_is_x t₀
    obtain ⟨r₁, hr₁⟩ := h_is_x (t₀ + 1)
    obtain ⟨r₂, hr₂⟩ := h_is_x (t₀ + 2)
    have hstay0 := hz_stay t₀
    have hstay1 := hz_stay (t₀ + 1)
    have hstay2 := hz_stay (t₀ + 2)
    rw [hr₀] at hstay0; rw [hr₁] at hstay1; rw [hr₂] at hstay2
    have ha0 : (j t₀).1 ≤ r₀.1 ∧ r₀.1 ≤ (j t₀).1 + 1 :=
      ⟨hx_mono.le_iff_le.mp hstay0.1, hx_mono.le_iff_le.mp hstay0.2⟩
    have ha1 : (j t₀).1 ≤ r₁.1 ∧ r₁.1 ≤ (j t₀).1 + 1 := by
      have h1 : (j (t₀ + 1)).1 ≤ r₁.1 := hx_mono.le_iff_le.mp hstay1.1
      have h2 : r₁.1 ≤ (j (t₀ + 1)).1 + 1 := hx_mono.le_iff_le.mp hstay1.2
      rw [← heq1] at h1 h2; exact ⟨h1, h2⟩
    have ha2 : (j t₀).1 ≤ r₂.1 ∧ r₂.1 ≤ (j t₀).1 + 1 := by
      have h1 : (j (t₀ + 2)).1 ≤ r₂.1 := hx_mono.le_iff_le.mp hstay2.1
      have h2 : r₂.1 ≤ (j (t₀ + 2)).1 + 1 := hx_mono.le_iff_le.mp hstay2.2
      rw [← heq2] at h1 h2; exact ⟨h1, h2⟩
    -- Pigeonhole on `r₀, r₁, r₂ ∈ {j t₀, j t₀ + 1}`!
    have hmp0 : Function.minimalPeriod f (f^[t₀] z) = m := by
      rw [Function.minimalPeriod_apply_iterate hz_perpts]; exact hmp_z
    have hmp1 : Function.minimalPeriod f (f^[t₀ + 1] z) = m := by
      rw [Function.minimalPeriod_apply_iterate hz_perpts]; exact hmp_z
    have h12 : f^[t₀ + 1] z ≠ f^[t₀] z := fun heq => by
      have hper : Function.IsPeriodicPt f 1 (f^[t₀] z) := by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply'] using heq
      have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hper
      rw [hmp0] at hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
    have h23 : f^[t₀ + 2] z ≠ f^[t₀ + 1] z := fun heq => by
      have hper : Function.IsPeriodicPt f 1 (f^[t₀ + 1] z) := by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply'] using heq
      have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hper
      rw [hmp1] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have h13 : f^[t₀ + 2] z ≠ f^[t₀] z := fun heq => by
      have hper : Function.IsPeriodicPt f 2 (f^[t₀] z) := by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
          add_comm] using heq
      have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hper
      rw [hmp0] at hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
    have hr01 : r₀.1 ≠ r₁.1 := fun h => h12 (by rw [hr₀, hr₁, Fin.ext h])
    have hr12 : r₁.1 ≠ r₂.1 := fun h => h23 (by rw [hr₁, hr₂, Fin.ext h])
    have hr02 : r₀.1 ≠ r₂.1 := fun h => h13 (by rw [hr₀, hr₂, Fin.ext h])
    omega

/-! ### Section 4: Core forcing theorems (period 1, odd periods, period 2) -/

/-- Any periodic point of `f : I → I` forces a fixed point (minimal period 1). -/
private lemma exists_fixed_of_periodic {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) {m : ℕ} (hm : 1 ≤ m) {x₀ : I}
    (hx₀ : Function.minimalPeriod f x₀ = m) :
    ∃ z : I, Function.minimalPeriod f z = 1 := by
  obtain ⟨x, σ, hx_mono, hfx, _, _⟩ := sorted_orbit hm hx₀
  let u : I := x ⟨0, by omega⟩
  let v : I := x ⟨m - 1, by omega⟩
  have huv : u ≤ v := hx_mono.monotone (Nat.zero_le _)
  let F : ℝ → ℝ := fun t => extF f t - t
  have hF : ContinuousOn F (Set.Icc (u : ℝ) (v : ℝ)) :=
    (continuousOn_val_on_Icc hI hf u v).sub continuousOn_id
  have hFu : 0 ≤ F u := by
    simp only [F, extF_val, sub_nonneg]
    rw [show f u = x (σ ⟨0, by omega⟩) from hfx _]
    exact hx_mono.monotone (Nat.zero_le _)
  have hFv : F v ≤ 0 := by
    simp only [F, extF_val, sub_nonpos]
    rw [show f v = x (σ ⟨m - 1, by omega⟩) from hfx _]
    exact hx_mono.monotone (Nat.le_sub_one_of_lt (σ ⟨m - 1, by omega⟩).2)
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc' huv hF ⟨hFv, hFu⟩
  have htI : t ∈ I := hI.out u.2 v.2 ht
  refine ⟨⟨t, htI⟩, ?_⟩
  rw [Function.minimalPeriod_eq_one_iff_isFixedPt]
  apply Subtype.ext
  have : (f ⟨t, htI⟩ : ℝ) - t = 0 := by simpa [F, extF_eq f htI] using hFt
  linarith

/-- From a Hamiltonian cycle `J` of length `m - 1` based at the pivot `k` (with self-loop
`k → k`), every period `n ≥ m + 1` is realized by taking `n - (m - 1) ≥ 2` self-loops at `k`
followed by `J`. -/
private lemma stefan_ge_m1 {I : Set ℝ} (hI : I.OrdConnected) {f : I → I} (hf : Continuous f)
    {m : ℕ} (hm3 : 3 ≤ m) {x : Fin m → I} {σ : Equiv.Perm (Fin m)} (hx_mono : StrictMono x)
    (hfx : ∀ i : Fin m, f (x i) = x (σ i))
    (hmp_x : ∀ i : Fin m, Function.minimalPeriod f (x i) = m)
    {k : Fin (m - 1)} (hkk : markovEdge σ k k)
    {J : Fin (m - 1) → Fin (m - 1)} (hJ0 : J ⟨0, by omega⟩ = k)
    (hJinj : Function.Injective J)
    (hJedge : ∀ t : Fin (m - 1),
      markovEdge σ (J t) (J ⟨(t.1 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩))
    {n : ℕ} (hn_gt : m + 1 ≤ n) :
    ∃ y : I, Function.minimalPeriod f y = n := by
  let c := n - (m - 1)
  have hc_def : c = n - (m - 1) := rfl
  have hc2 : 2 ≤ c := by omega
  let j : ℕ → Fin (m - 1) := fun t =>
    if hs : t % n < c then k else J ⟨t % n - c, by
      have := Nat.mod_lt t (by omega : 0 < n); omega⟩
  exact exists_minimalPeriod_of_markov_cycle hI hf hm3 hx_mono hfx hmp_x (by omega : 1 ≤ n) j
    (fun t => by simp [j, Nat.add_mod_right])
    (fun t => by
      dsimp only [j]
      have hlt : t % n < n := Nat.mod_lt _ (by omega)
      by_cases h1 : t % n + 1 < c
      · have hm1 : (t + 1) % n = t % n + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
        simp only [show t % n < c by omega, hm1, h1, ↓reduceDIte]
        exact hkk
      · by_cases h2 : t % n + 1 = c
        · have hm1 : (t + 1) % n = c := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n),
              Nat.mod_eq_of_lt (by omega)]; exact h2
          simp only [show t % n < c by omega, hm1, lt_irrefl, ↓reduceDIte]
          have h0eq : J ⟨c - c, by omega⟩ = k :=
            (congrArg J (by apply Fin.ext; dsimp only; omega)).trans hJ0
          exact markovEdge_congr rfl h0eq.symm hkk
        · by_cases h3 : t % n + 1 < n
          · have hm1 : (t + 1) % n = t % n + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt h3]
            simp only [show ¬ t % n < c by omega, hm1, show ¬ t % n + 1 < c by omega, ↓reduceDIte]
            have he := hJedge ⟨t % n - c, by omega⟩
            exact markovEdge_congr rfl (by
              congr 1; apply Fin.ext; dsimp only
              rw [Nat.mod_eq_of_lt (by omega)]; omega) he
          · have hteq : t % n = n - 1 := by omega
            have hm1 : (t + 1) % n = 0 := by
              rw [Nat.add_mod, hteq, Nat.mod_eq_of_lt (by omega : 1 < n),
                show n - 1 + 1 = n by omega, Nat.mod_self]
            simp only [show ¬ t % n < c by omega, hm1, show 0 < c by omega, ↓reduceDIte]
            have he := hJedge ⟨m - 2, by omega⟩
            have hrm : (m - 2 + 1) % (m - 1) = 0 := by
              have heq : m - 2 + 1 = m - 1 := by omega
              rw [heq, Nat.mod_self]
            have h0eq : J ⟨(m - 2 + 1) % (m - 1), Nat.mod_lt _ (by omega)⟩ = k :=
              (congrArg J (by apply Fin.ext; dsimp only; exact hrm)).trans hJ0
            exact markovEdge_congr (by congr 1; apply Fin.ext; dsimp only; omega) h0eq he)
    (fun d hd0 hdlt _ => by
      refine ⟨n - 1, fun heq => ?_⟩
      dsimp only [j] at heq
      have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (n - 1 + d) % n = d - 1 := by
        have : n - 1 + d = (d - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h1, h2, show ¬ n - 1 < c by omega, ↓reduceDIte] at heq
      by_cases hdc : d - 1 < c
      · simp only [hdc, ↓reduceDIte] at heq
        have hval := congrArg Fin.val (hJinj (heq.trans hJ0.symm))
        dsimp only at hval; omega
      · simp only [hdc, ↓reduceDIte] at heq
        have hval := congrArg Fin.val (hJinj heq)
        dsimp only at hval; omega)
    (Or.inr ⟨0, by
      dsimp only [j]
      have h0 : 0 % n = 0 := Nat.zero_mod n
      have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : 2 % n = 2 := Nat.mod_eq_of_lt (by omega)
      simp only [h0, h1, h2, show 0 < c by omega, show 1 < c by omega, ↓reduceDIte, true_and]
      by_cases hc2' : 2 < c
      · simp [hc2']
      · simp only [hc2', ↓reduceDIte]
        have h0eq : J ⟨2 - c, by omega⟩ = k :=
          (congrArg J (by apply Fin.ext; dsimp only; omega)).trans hJ0
        exact h0eq.symm⟩)

/-- If `m ≥ 3` is the **least odd minimal period ≥ 3** of `f`, then `f` has a point of
minimal period `n` for every even `n ≥ 2` and every `n ≥ m`. -/
private lemma odd_least_forces {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m)
    (hm_ex : ∃ x : I, Function.minimalPeriod f x = m)
    (hleast : ∀ m' : ℕ, 3 ≤ m' → Odd m' → m' < m → ¬ ∃ x : I, Function.minimalPeriod f x = m') :
    ∀ n : ℕ, ((2 ≤ n ∧ Even n) ∨ m ≤ n) → ∃ y : I, Function.minimalPeriod f y = n := by
  obtain ⟨x₀, hx₀⟩ := hm_ex
  obtain ⟨x, σ, hx_mono, hfx, hmp_σ, hmp_x⟩ := sorted_orbit (by omega) hx₀
  have hnofix : ∀ i : Fin m, σ i ≠ i := fun i hi => by
    have h1 := hmp_σ i
    have h2 : Function.minimalPeriod σ i = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hi
    omega
  obtain ⟨k, hk1, hk2⟩ := exists_pivot (by omega) σ hnofix
  -- Since `m` is odd, `σ` cannot swap `{i ≤ k}` and `{i ≥ k + 1}`.
  have hnotswap : (∃ i : Fin m, i.1 ≤ k.1 ∧ (σ i).1 ≤ k.1) ∨
      (∃ i : Fin m, k.1 + 1 ≤ i.1 ∧ k.1 + 1 ≤ (σ i).1) := by
    by_contra h
    push Not at h
    obtain ⟨hL, hR⟩ := h
    let L : Finset (Fin m) := Finset.univ.filter fun i => i.1 ≤ k.1
    let R : Finset (Fin m) := Finset.univ.filter fun i => k.1 + 1 ≤ i.1
    have hLR : L.card ≤ R.card := by
      have himg : L.image σ ⊆ R := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hL i hi; omega
      calc L.card = (L.image σ).card := (Finset.card_image_of_injective L σ.injective).symm
        _ ≤ R.card := Finset.card_le_card himg
    have hRL : R.card ≤ L.card := by
      have himg : R.image σ ⊆ L := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hR i hi; omega
      calc R.card = (R.image σ).card := (Finset.card_image_of_injective R σ.injective).symm
        _ ≤ L.card := Finset.card_le_card himg
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro i hiL hiR
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hiL hiR; omega
    have hunion : L ∪ R = Finset.univ := by
      ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; omega
    have hsum : L.card + R.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    obtain ⟨q, rfl⟩ := hodd
    omega
  obtain ⟨r, hr2, hr_le, J, hJ0, hJinj, hJedge, hnochord, hnoreturn⟩ :=
    exists_shortest_nontrivial_cycle hm3 σ hmp_σ hk1 hk2 hnotswap
  -- Minimality of `m` forces `r = m - 1`!
  have hkk : markovEdge σ k k := ⟨le_trans (min_le_right _ _) hk2,
    le_trans hk1 (le_max_left _ _)⟩
  have hr_eq : r = m - 1 := by
    by_contra hne
    have hr_lt : r < m - 1 := lt_of_le_of_ne hr_le hne
    by_cases hrodd : Odd r
    · have hr3 : 3 ≤ r := by obtain ⟨q, rfl⟩ := hrodd; omega
      let j : ℕ → Fin (m - 1) := fun t => J ⟨t % r, Nat.mod_lt _ (by omega)⟩
      have hex := exists_minimalPeriod_of_markov_cycle hI hf hm3 hx_mono hfx
        (fun i => hmp_x (x i) ⟨i, rfl⟩) (by omega : 1 ≤ r) j
        (fun t => by simp [j, Nat.add_mod_right])
        (fun t => by
          have he := hJedge ⟨t % r, Nat.mod_lt _ (by omega)⟩
          exact markovEdge_congr rfl (by
            congr 1; apply Fin.ext; dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) he)
        (fun d hd0 hdlt _ => ⟨0, fun heq => by
          dsimp only [j] at heq
          have hval := congrArg Fin.val (hJinj heq)
          simp only [Nat.zero_mod, zero_add, Nat.mod_eq_of_lt hdlt] at hval
          omega⟩)
        (Or.inl (by omega))
      exact hleast r hr3 hrodd (by omega) hex
    · have hr1_odd : Odd (r + 1) := (Nat.not_odd_iff_even.mp hrodd).add_one
      let j : ℕ → Fin (m - 1) := fun t =>
        let s := t % (r + 1)
        if hs : s = 0 then k else J ⟨s - 1, by
          have := Nat.mod_lt t (by omega : 0 < r + 1); omega⟩
      have hex := exists_minimalPeriod_of_markov_cycle hI hf hm3 hx_mono hfx
        (fun i => hmp_x (x i) ⟨i, rfl⟩) (by omega : 1 ≤ r + 1) j
        (fun t => by simp [j, Nat.add_mod_right])
        (fun t => by
          dsimp only [j]
          have hlt : t % (r + 1) < r + 1 := Nat.mod_lt _ (by omega)
          by_cases h0 : t % (r + 1) = 0
          · have h1 : (t + 1) % (r + 1) = 1 := by
              rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [h0, h1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]
            exact markovEdge_congr rfl hJ0.symm hkk
          · by_cases hlast : t % (r + 1) = r
            · have h1 : (t + 1) % (r + 1) = 0 := by
                rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt (by omega : 1 < r + 1), Nat.mod_self]
              simp only [hlast, h1, ↓reduceDIte, show r ≠ 0 by omega]
              have he := hJedge ⟨r - 1, by omega⟩
              have hrm : (r - 1 + 1) % r = 0 := by
                rw [show r - 1 + 1 = r by omega, Nat.mod_self]
              exact markovEdge_congr rfl
                ((congrArg J (by apply Fin.ext; dsimp only; exact hrm)).trans hJ0) he
            · have h1 : (t + 1) % (r + 1) = t % (r + 1) + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r + 1),
                  Nat.mod_eq_of_lt (by omega)]
              simp only [h0, h1, ↓reduceDIte, show t % (r + 1) + 1 ≠ 0 by omega]
              have he := hJedge ⟨t % (r + 1) - 1, by omega⟩
              exact markovEdge_congr rfl (by
                congr 1; apply Fin.ext; dsimp only
                rw [Nat.mod_eq_of_lt (by omega)]; omega) he)
        (fun d hd0 hdlt _ => by
          refine ⟨r, fun heq => ?_⟩
          dsimp only [j] at heq
          have hr_mod : r % (r + 1) = r := Nat.mod_eq_of_lt (by omega)
          have hrd_mod : (r + d) % (r + 1) = d - 1 := by
            have : r + d = (d - 1) + (r + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hr_mod, hrd_mod, show r ≠ 0 by omega, ↓reduceDIte] at heq
          by_cases hd1 : d - 1 = 0
          · simp only [hd1, ↓reduceDIte] at heq
            have hval := congrArg Fin.val (hJinj (heq.trans hJ0.symm))
            dsimp only at hval; omega
          · simp only [hd1, ↓reduceDIte] at heq
            have hval := congrArg Fin.val (hJinj heq)
            dsimp only at hval; omega)
        (Or.inl (by omega))
      exact hleast (r + 1) (by omega) hr1_odd (by omega) hex
  subst hr_eq
  have hback := stefan_back_edges hm3 hodd σ hk1 hk2 J hJ0 hJinj hJedge hnochord hnoreturn
  have hge_m1 : ∀ n : ℕ, m + 1 ≤ n → ∃ y : I, Function.minimalPeriod f y = n :=
    fun n hn_gt => stefan_ge_m1 hI hf hm3 hx_mono hfx (fun i => hmp_x (x i) ⟨i, rfl⟩)
      hkk hJ0 hJinj hJedge hn_gt
  intro n hn
  rcases hn with ⟨hn2, hneven⟩ | hnm
  · by_cases hn_lt : n < m
    · let a := m - 1 - n
      have ha_even : a % 2 = 0 := by
        obtain ⟨q, rfl⟩ := hodd; obtain ⟨p, rfl⟩ := hneven; omega
      have hback_a : markovEdge σ (J ⟨m - 2, by omega⟩) (J ⟨a, by omega⟩) := by
        have h := hback (a / 2) (by omega)
        exact markovEdge_congr rfl (by congr 1; apply Fin.ext; dsimp only; omega) h
      let j : ℕ → Fin (m - 1) := fun t => J ⟨a + t % n, by
        have := Nat.mod_lt t (by omega : 0 < n); omega⟩
      exact exists_minimalPeriod_of_markov_cycle hI hf hm3 hx_mono hfx
        (fun i => hmp_x (x i) ⟨i, rfl⟩) (by omega : 1 ≤ n) j
        (fun t => by simp [j, Nat.add_mod_right])
        (fun t => by
          dsimp only [j]
          have hlt : t % n < n := Nat.mod_lt _ (by omega)
          by_cases hlast : t % n + 1 < n
          · have h1 : (t + 1) % n = t % n + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlast]
            have he := hJedge ⟨a + t % n, by omega⟩
            exact markovEdge_congr rfl (by
              congr 1; apply Fin.ext; dsimp only
              rw [h1, Nat.mod_eq_of_lt (by omega)]; omega) he
          · have hteq : t % n = n - 1 := by omega
            have h1 : (t + 1) % n = 0 := by
              rw [Nat.add_mod, hteq, Nat.mod_eq_of_lt (by omega : 1 < n),
                show n - 1 + 1 = n by omega, Nat.mod_self]
            exact markovEdge_congr (by congr 1; apply Fin.ext; dsimp only; omega)
              (by congr 1; apply Fin.ext; dsimp only; rw [h1, add_zero]) hback_a)
        (fun d hd0 hdlt _ => ⟨0, fun heq => by
          dsimp only [j] at heq
          have hval := congrArg Fin.val (hJinj heq)
          simp only [Nat.zero_mod, add_zero, zero_add, Nat.mod_eq_of_lt hdlt] at hval
          omega⟩)
        (Or.inl hn_lt)
    · exact hge_m1 n (by obtain ⟨q, rfl⟩ := hodd; obtain ⟨p, rfl⟩ := hneven; omega)
  · rcases eq_or_lt_of_le hnm with rfl | hn_gt
    · exact ⟨x₀, hx₀⟩
    · exact hge_m1 n (by omega)

/-- Any odd minimal period `m ≥ 3` forces every even period `n ≥ 2` and every `n ≥ m`. -/
private lemma odd_forces {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m)
    (hm_ex : ∃ x : I, Function.minimalPeriod f x = m) :
    ∀ n : ℕ, ((2 ≤ n ∧ Even n) ∨ m ≤ n) → ∃ y : I, Function.minimalPeriod f y = n := by
  classical
  let P : ℕ → Prop := fun m' => 3 ≤ m' ∧ Odd m' ∧ ∃ x : I, Function.minimalPeriod f x = m'
  have hP : ∃ m', P m' := ⟨m, hm3, hodd, hm_ex⟩
  let m₀ := Nat.find hP
  obtain ⟨hm₀3, hm₀odd, hm₀ex⟩ := Nat.find_spec hP
  have hm₀_le : m₀ ≤ m := Nat.find_min' hP ⟨hm3, hodd, hm_ex⟩
  have hleast : ∀ m', 3 ≤ m' → Odd m' → m' < m₀ → ¬ ∃ x : I, Function.minimalPeriod f x = m' :=
    fun m' h1 h2 hlt h3 => Nat.find_min hP hlt ⟨h1, h2, h3⟩
  intro n hn
  refine odd_least_forces hI hf hm₀3 hm₀odd hm₀ex hleast n ?_
  rcases hn with h | h
  · exact Or.inl h
  · exact Or.inr (hm₀_le.trans h)

/-- Any minimal period `m ≥ 2` forces minimal period `2`. -/
private lemma exists_period_two_of_ge_two {I : Set ℝ} (hI : I.OrdConnected) {f : I → I}
    (hf : Continuous f) {m : ℕ} (hm2 : 2 ≤ m)
    (hm_ex : ∃ x : I, Function.minimalPeriod f x = m) :
    ∃ y : I, Function.minimalPeriod f y = 2 := by
  by_cases hm_eq : m = 2
  · subst hm_eq; exact hm_ex
  by_cases hodd : Odd m
  · exact odd_forces hI hf (by omega) hodd hm_ex 2 (Or.inl ⟨le_rfl, even_two⟩)
  · have hm4 : 4 ≤ m := by
      have hev := Nat.not_odd_iff_even.mp hodd
      obtain ⟨q, rfl⟩ := hev; omega
    obtain ⟨x₀, hx₀⟩ := hm_ex
    obtain ⟨x, σ, hx_mono, hfx, hmp_σ, hmp_x⟩ := sorted_orbit (by omega) hx₀
    have hnofix : ∀ i : Fin m, σ i ≠ i := fun i hi => by
      have h1 := hmp_σ i
      have h2 : Function.minimalPeriod σ i = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hi
      omega
    obtain ⟨k, hk1, hk2⟩ := exists_pivot (by omega) σ hnofix
    by_cases hswap : (∀ i : Fin m, i.1 ≤ k.1 → k.1 + 1 ≤ (σ i).1) ∧
        (∀ i : Fin m, k.1 + 1 ≤ i.1 → (σ i).1 ≤ k.1)
    · have hk_lt : k.1 < m - 1 := k.2
      have hcov_LR : Covers f (x ⟨0, by omega⟩) (x ⟨k.1, by omega⟩)
          (x ⟨k.1 + 1, by omega⟩) (x ⟨m - 1, by omega⟩) := by
        refine ⟨hx_mono.monotone (Nat.zero_le _),
          hx_mono.monotone (by change k.1 + 1 ≤ m - 1; omega), ?_⟩
        -- Since `σ` swaps `L` and `R`, `σ⁻¹(k+1)` and `σ⁻¹(m-1)` lie in `L`.
        let i₁ := σ.symm ⟨k.1 + 1, by omega⟩
        let i₂ := σ.symm ⟨m - 1, by omega⟩
        have hi₁L : i₁.1 ≤ k.1 := by
          by_contra hgt; push Not at hgt
          have := hswap.2 i₁ hgt
          simp only [i₁, Equiv.apply_symm_apply] at this; omega
        have hi₂L : i₂.1 ≤ k.1 := by
          by_contra hgt; push Not at hgt
          have := hswap.2 i₂ hgt
          simp only [i₂, Equiv.apply_symm_apply] at this; omega
        have hsub : Set.Icc (x (min i₁ i₂)) (x (max i₁ i₂)) ⊆
            Set.Icc (x ⟨0, by omega⟩) (x ⟨k.1, by omega⟩) := fun y hy =>
          ⟨(hx_mono.monotone (Nat.zero_le _)).trans hy.1,
            hy.2.trans (hx_mono.monotone (max_le hi₁L hi₂L))⟩
        have hcov_sub : Covers f (x (min i₁ i₂)) (x (max i₁ i₂))
            (x ⟨k.1 + 1, by omega⟩) (x ⟨m - 1, by omega⟩) := by
          refine covers_of_endpoints hI hf (hx_mono.monotone (min_le_max))
            (hx_mono.monotone (by change k.1 + 1 ≤ m - 1; omega)) ?_ ?_
          · rcases le_total i₁ i₂ with hle | hle
            · rw [min_eq_left hle, max_eq_right hle, hfx i₁, hfx i₂]
              simp only [i₁, i₂, Equiv.apply_symm_apply]
              exact min_le_left _ _
            · rw [min_eq_right hle, max_eq_left hle, hfx i₁, hfx i₂]
              simp only [i₁, i₂, Equiv.apply_symm_apply]
              exact min_le_right _ _
          · rcases le_total i₁ i₂ with hle | hle
            · rw [min_eq_left hle, max_eq_right hle, hfx i₁, hfx i₂]
              simp only [i₁, i₂, Equiv.apply_symm_apply]
              exact le_max_right _ _
            · rw [min_eq_right hle, max_eq_left hle, hfx i₁, hfx i₂]
              simp only [i₁, i₂, Equiv.apply_symm_apply]
              exact le_max_left _ _
        exact hcov_sub.2.2.trans (Set.image_mono hsub)
      have hcov_RL : Covers f (x ⟨k.1 + 1, by omega⟩) (x ⟨m - 1, by omega⟩)
          (x ⟨0, by omega⟩) (x ⟨k.1, by omega⟩) := by
        refine ⟨hx_mono.monotone (by change k.1 + 1 ≤ m - 1; omega),
          hx_mono.monotone (Nat.zero_le _), ?_⟩
        let i₁ := σ.symm ⟨0, by omega⟩
        let i₂ := σ.symm ⟨k.1, by omega⟩
        have hi₁R : k.1 + 1 ≤ i₁.1 := by
          by_contra hlt; push Not at hlt
          have := hswap.1 i₁ (by omega)
          simp only [i₁, Equiv.apply_symm_apply] at this; omega
        have hi₂R : k.1 + 1 ≤ i₂.1 := by
          by_contra hlt; push Not at hlt
          have := hswap.1 i₂ (by omega)
          simp only [i₂, Equiv.apply_symm_apply] at this; omega
        have hsub : Set.Icc (x (min i₁ i₂)) (x (max i₁ i₂)) ⊆
            Set.Icc (x ⟨k.1 + 1, by omega⟩) (x ⟨m - 1, by omega⟩) := fun y hy =>
          ⟨(hx_mono.monotone (le_min hi₁R hi₂R)).trans hy.1,
            hy.2.trans (hx_mono.monotone (max_le (Nat.le_sub_one_of_lt i₁.2)
              (Nat.le_sub_one_of_lt i₂.2)))⟩
        have hcov_sub : Covers f (x (min i₁ i₂)) (x (max i₁ i₂))
            (x ⟨0, by omega⟩) (x ⟨k.1, by omega⟩) := by
          refine covers_of_endpoints hI hf (hx_mono.monotone (min_le_max))
            (hx_mono.monotone (Nat.zero_le _)) ?_ ?_
          · rcases le_total i₁ i₂ with hle | hle
            · rw [min_eq_left hle, max_eq_right hle, hfx i₁, hfx i₂]
              simp only [i₁, i₂, Equiv.apply_symm_apply]
              exact min_le_left _ _
            · rw [min_eq_right hle, max_eq_left hle, hfx i₁, hfx i₂]
              simp only [i₁, i₂, Equiv.apply_symm_apply]
              exact min_le_right _ _
          · rcases le_total i₁ i₂ with hle | hle
            · rw [min_eq_left hle, max_eq_right hle, hfx i₁, hfx i₂]
              simp only [i₁, i₂, Equiv.apply_symm_apply]
              exact le_max_right _ _
            · rw [min_eq_right hle, max_eq_left hle, hfx i₁, hfx i₂]
              simp only [i₁, i₂, Equiv.apply_symm_apply]
              exact le_max_left _ _
        exact hcov_sub.2.2.trans (Set.image_mono hsub)
      let u : ℕ → I := fun t => if t % 2 = 0 then x ⟨0, by omega⟩ else x ⟨k.1 + 1, by omega⟩
      let v : ℕ → I := fun t => if t % 2 = 0 then x ⟨k.1, by omega⟩ else x ⟨m - 1, by omega⟩
      obtain ⟨z, hz_fix, hz_stay⟩ := exists_periodic_of_cover_loop hI hf (by omega : 1 ≤ 2) u v
        (fun t => by simp [u, Nat.add_mod_right]) (fun t => by simp [v, Nat.add_mod_right])
        (fun t => by
          by_cases h0 : t % 2 = 0
          · have h1 : (t + 1) % 2 = 1 := by omega
            simp only [u, v, h0, h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
            exact hcov_LR
          · have h1 : (t + 1) % 2 = 0 := by omega
            simp only [u, v, h0, h1, ↓reduceIte]
            exact hcov_RL)
      refine ⟨z, ?_⟩
      have hz0 : z ≤ x ⟨k.1, by omega⟩ := by simpa [u, v] using (hz_stay 0).2
      have hz1 : x ⟨k.1 + 1, by omega⟩ ≤ f z := by simpa [u, v] using (hz_stay 1).1
      have hne : f z ≠ z := fun heq => by
        have hlt : x ⟨k.1, by omega⟩ < x ⟨k.1 + 1, by omega⟩ :=
          hx_mono (by simp : (⟨k.1, by omega⟩ : Fin m) < ⟨k.1 + 1, by omega⟩)
        rw [heq] at hz1
        exact not_lt_of_ge (hz1.trans hz0) hlt
      have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hz_fix
      have hpos : 0 < Function.minimalPeriod f z := by
        rw [Function.minimalPeriod_pos_iff_mem_periodicPts]
        exact ⟨2, by omega, hz_fix⟩
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hne1 : Function.minimalPeriod f z ≠ 1 := fun h1 =>
        hne (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
      omega
    · -- `σ` does NOT swap `L` and `R`: shortest non-trivial cycle `J` of length `r ≤ m - 1`!
      have hnotswap : (∃ i : Fin m, i.1 ≤ k.1 ∧ (σ i).1 ≤ k.1) ∨
          (∃ i : Fin m, k.1 + 1 ≤ i.1 ∧ k.1 + 1 ≤ (σ i).1) := by
        rw [not_and_or] at hswap
        rcases hswap with hL | hR
        · left; push Not at hL; obtain ⟨i, hi, hlt⟩ := hL; exact ⟨i, hi, by omega⟩
        · right; push Not at hR; obtain ⟨i, hi, hlt⟩ := hR; exact ⟨i, hi, by omega⟩
      obtain ⟨r, hr2, hr_le, J, hJ0, hJinj, hJedge, _, _⟩ :=
        exists_shortest_nontrivial_cycle (by omega) σ hmp_σ hk1 hk2 hnotswap
      by_cases hr_eq2 : r = 2
      · subst hr_eq2
        let j : ℕ → Fin (m - 1) := fun t => J ⟨t % 2, Nat.mod_lt _ (by omega)⟩
        exact exists_minimalPeriod_of_markov_cycle hI hf (by omega) hx_mono hfx
          (fun i => hmp_x (x i) ⟨i, rfl⟩) (by omega : 1 ≤ 2) j
          (fun t => by simp [j, Nat.add_mod_right])
          (fun t => by
            have he := hJedge ⟨t % 2, Nat.mod_lt _ (by omega)⟩
            exact markovEdge_congr rfl (by
              congr 1; apply Fin.ext; dsimp only
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) he)
          (fun d hd0 hdlt _ => ⟨0, fun heq => by
            have hd1 : d = 1 := by omega
            subst hd1
            dsimp only [j] at heq
            have hval := congrArg Fin.val (hJinj heq)
            simp only [Nat.zero_mod, zero_add] at hval
            omega⟩)
          (Or.inl (by omega))
      · by_cases hrodd : Odd r
        · have hr3 : 3 ≤ r := by obtain ⟨q, rfl⟩ := hrodd; omega
          let j : ℕ → Fin (m - 1) := fun t => J ⟨t % r, Nat.mod_lt _ (by omega)⟩
          have hex := exists_minimalPeriod_of_markov_cycle hI hf (by omega) hx_mono hfx
            (fun i => hmp_x (x i) ⟨i, rfl⟩) (by omega : 1 ≤ r) j
            (fun t => by simp [j, Nat.add_mod_right])
            (fun t => by
              have he := hJedge ⟨t % r, Nat.mod_lt _ (by omega)⟩
              exact markovEdge_congr rfl (by
                congr 1; apply Fin.ext; dsimp only
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) he)
            (fun d hd0 hdlt _ => ⟨0, fun heq => by
              dsimp only [j] at heq
              have hval := congrArg Fin.val (hJinj heq)
              simp only [Nat.zero_mod, zero_add, Nat.mod_eq_of_lt hdlt] at hval; omega⟩)
            (Or.inl (by omega))
          exact odd_forces hI hf hr3 hrodd hex 2 (Or.inl ⟨le_rfl, even_two⟩)
        · -- `r ≥ 4` is even, and `m` is even, so `r + 1 < m` is odd and `≥ 5`!
          have hr1_lt : r + 1 < m := by
            have hre := Nat.not_odd_iff_even.mp hrodd
            have hme := Nat.not_odd_iff_even.mp hodd
            obtain ⟨a, rfl⟩ := hre; obtain ⟨b, rfl⟩ := hme; omega
          have hr1_odd : Odd (r + 1) := (Nat.not_odd_iff_even.mp hrodd).add_one
          have hkk : markovEdge σ k k := ⟨le_trans (min_le_right _ _) hk2,
            le_trans hk1 (le_max_left _ _)⟩
          let j : ℕ → Fin (m - 1) := fun t =>
            let s := t % (r + 1)
            if hs : s = 0 then k else J ⟨s - 1, by
              have := Nat.mod_lt t (by omega : 0 < r + 1); omega⟩
          have hex := exists_minimalPeriod_of_markov_cycle hI hf (by omega) hx_mono hfx
            (fun i => hmp_x (x i) ⟨i, rfl⟩) (by omega : 1 ≤ r + 1) j
            (fun t => by simp [j, Nat.add_mod_right])
            (fun t => by
              dsimp only [j]
              have hlt : t % (r + 1) < r + 1 := Nat.mod_lt _ (by omega)
              by_cases h0 : t % (r + 1) = 0
              · have h1 : (t + 1) % (r + 1) = 1 := by
                  rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
                simp only [h0, h1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]
                exact markovEdge_congr rfl hJ0.symm hkk
              · by_cases hlast : t % (r + 1) = r
                · have h1 : (t + 1) % (r + 1) = 0 := by
                    rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt (by omega : 1 < r + 1), Nat.mod_self]
                  simp only [hlast, h1, ↓reduceDIte, show r ≠ 0 by omega]
                  have he := hJedge ⟨r - 1, by omega⟩
                  have hrm : (r - 1 + 1) % r = 0 := by
                    rw [show r - 1 + 1 = r by omega, Nat.mod_self]
                  exact markovEdge_congr rfl
                    ((congrArg J (by apply Fin.ext; dsimp only; exact hrm)).trans hJ0) he
                · have h1 : (t + 1) % (r + 1) = t % (r + 1) + 1 := by
                    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r + 1),
                      Nat.mod_eq_of_lt (by omega)]
                  simp only [h0, h1, ↓reduceDIte, show t % (r + 1) + 1 ≠ 0 by omega]
                  have he := hJedge ⟨t % (r + 1) - 1, by omega⟩
                  exact markovEdge_congr rfl (by
                    congr 1; apply Fin.ext; dsimp only
                    rw [Nat.mod_eq_of_lt (by omega)]; omega) he)
            (fun d hd0 hdlt _ => by
              refine ⟨r, fun heq => ?_⟩
              dsimp only [j] at heq
              have hr_mod : r % (r + 1) = r := Nat.mod_eq_of_lt (by omega)
              have hrd_mod : (r + d) % (r + 1) = d - 1 := by
                have : r + d = (d - 1) + (r + 1) := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              simp only [hr_mod, hrd_mod, show r ≠ 0 by omega, ↓reduceDIte] at heq
              by_cases hd1 : d - 1 = 0
              · simp only [hd1, ↓reduceDIte] at heq
                have hval := congrArg Fin.val (hJinj (heq.trans hJ0.symm))
                dsimp only at hval; omega
              · simp only [hd1, ↓reduceDIte] at heq
                have hval := congrArg Fin.val (hJinj heq)
                dsimp only at hval; omega)
            (Or.inl hr1_lt)
          exact odd_forces hI hf (by omega) hr1_odd hex 2 (Or.inl ⟨le_rfl, even_two⟩)

/-! ### Section 5: Iterate period arithmetic and Sharkovsky forcing -/

private lemma minimalPeriod_iterate_of_dvd {α : Type*} {f : α → α} {x : α} {d q : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hmp : Function.minimalPeriod f x = d * q) :
    Function.minimalPeriod (f^[d]) x = q := by
  have hper : Function.IsPeriodicPt (f^[d]) q x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_mul, ← hmp]
    exact Function.iterate_minimalPeriod
  apply le_antisymm
  · exact Nat.le_of_dvd hq (Function.IsPeriodicPt.minimalPeriod_dvd hper)
  · set p := Function.minimalPeriod (f^[d]) x
    have hp_pos : 0 < p := by
      rw [Function.minimalPeriod_pos_iff_mem_periodicPts]
      exact ⟨q, hq, hper⟩
    have hper_f : Function.IsPeriodicPt f (d * p) x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_mul]
      exact Function.iterate_minimalPeriod
    have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hper_f
    rw [hmp] at hdvd
    have hle := Nat.le_of_dvd (Nat.mul_pos hd hp_pos) hdvd
    exact Nat.le_of_mul_le_mul_left hle hd

private lemma lift_even_period {α : Type*} {f : α → α} {y : α} {a c v : ℕ}
    (hc : 1 ≤ c) (hv : Odd v)
    (hmp : Function.minimalPeriod (f^[2 ^ a]) y = 2 ^ c * v) :
    Function.minimalPeriod f y = 2 ^ (a + c) * v := by
  set p := Function.minimalPeriod f y
  have hper_f : Function.IsPeriodicPt f (2 ^ (a + c) * v) y := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, pow_add, mul_assoc, Function.iterate_mul]
    simp [← hmp]
  have hp_pos : 0 < p := by
    rw [Function.minimalPeriod_pos_iff_mem_periodicPts]
    exact ⟨2 ^ (a + c) * v, by obtain ⟨k, rfl⟩ := hv; positivity, hper_f⟩
  have hp_dvd : p ∣ 2 ^ (a + c) * v := Function.IsPeriodicPt.minimalPeriod_dvd hper_f
  let e := Nat.factorization p 2
  let w := ordCompl[2] p
  have hp_fac : 2 ^ e * w = p := Nat.ordProj_mul_ordCompl_eq_self p 2
  have hw_odd : Odd w := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp
    (Nat.not_dvd_ordCompl Nat.prime_two hp_pos.ne'))
  have hw_pos : 0 < w := by obtain ⟨k, hk⟩ := hw_odd; omega
  have he_le : e ≤ a + c := by
    have h1 : 2 ^ e ∣ 2 ^ (a + c) * v := (dvd_mul_right (2 ^ e) w).trans (hp_fac ▸ hp_dvd)
    have hcop : Nat.Coprime (2 ^ e) v :=
      Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hv)
    have h2 : 2 ^ e ∣ 2 ^ (a + c) := hcop.dvd_of_dvd_mul_right h1
    exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp h2
  -- Show `e = a + c` and `w = v`.
  have hper_g : Function.IsPeriodicPt (f^[2 ^ a]) (2 ^ (e - min e a) * w) y := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_mul]
    have hdvd : p ∣ 2 ^ a * (2 ^ (e - min e a) * w) := by
      rw [← hp_fac, ← mul_assoc, ← pow_add]
      refine mul_dvd_mul_right ?_ w
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨t, ht⟩ := hdvd
    rw [ht]
    have hiter : ∀ t', f^[p * t'] y = y := by
      intro t'
      induction t' with
      | zero => simp
      | succ t' iht =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, iht,
          show f^[p] y = y from Function.iterate_minimalPeriod]
    exact hiter t
  have hdvd_g := Function.IsPeriodicPt.minimalPeriod_dvd hper_g
  rw [hmp] at hdvd_g
  -- `2^c * v ∣ 2^(e - min e a) * w`, so `c ≤ e - min e a` and `v ∣ w`.
  have hc_le : c ≤ e - min e a := by
    have h1 : 2 ^ c ∣ 2 ^ (e - min e a) * w := (dvd_mul_right (2 ^ c) v).trans hdvd_g
    have hcop : Nat.Coprime (2 ^ c) w :=
      Nat.Coprime.pow_left c (Nat.coprime_two_left.mpr hw_odd)
    exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h1)
  have he_eq : e = a + c := by omega
  have hv_dvd_w : v ∣ w := by
    have h1 : v ∣ 2 ^ (e - min e a) * w := (dvd_mul_left v (2 ^ c)).trans hdvd_g
    have hcop : Nat.Coprime v (2 ^ (e - min e a)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hv)
    exact hcop.dvd_of_dvd_mul_left h1
  have hw_dvd_v : w ∣ v := by
    have h1 : w ∣ 2 ^ (a + c) * v := (dvd_mul_left w (2 ^ e)).trans (hp_fac ▸ hp_dvd)
    have hcop : Nat.Coprime w (2 ^ (a + c)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hw_odd)
    exact hcop.dvd_of_dvd_mul_left h1
  have hw_eq : w = v := Nat.dvd_antisymm hw_dvd_v hv_dvd_w
  rw [← hp_fac, he_eq, hw_eq]

private lemma lift_odd_period {α : Type*} {f : α → α} {y : α} {a v : ℕ}
    (hv : Odd v) (hmp : Function.minimalPeriod (f^[2 ^ a]) y = v) :
    ∃ c : ℕ, c ≤ a ∧ Function.minimalPeriod f y = 2 ^ c * v := by
  set p := Function.minimalPeriod f y
  have hper_f : Function.IsPeriodicPt f (2 ^ a * v) y := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_mul]
    simp [← hmp]
  have hp_pos : 0 < p := by
    rw [Function.minimalPeriod_pos_iff_mem_periodicPts]
    exact ⟨2 ^ a * v, by obtain ⟨k, rfl⟩ := hv; positivity, hper_f⟩
  have hp_dvd : p ∣ 2 ^ a * v := Function.IsPeriodicPt.minimalPeriod_dvd hper_f
  let c := Nat.factorization p 2
  let w := ordCompl[2] p
  have hp_fac : 2 ^ c * w = p := Nat.ordProj_mul_ordCompl_eq_self p 2
  have hw_odd : Odd w := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp
    (Nat.not_dvd_ordCompl Nat.prime_two hp_pos.ne'))
  have hc_le : c ≤ a := by
    have h1 : 2 ^ c ∣ 2 ^ a * v := (dvd_mul_right (2 ^ c) w).trans (hp_fac ▸ hp_dvd)
    have hcop : Nat.Coprime (2 ^ c) v :=
      Nat.Coprime.pow_left c (Nat.coprime_two_left.mpr hv)
    exact (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h1)
  have hper_g : Function.IsPeriodicPt (f^[2 ^ a]) w y := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_mul]
    have hdvd : p ∣ 2 ^ a * w := by
      rw [← hp_fac]
      exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 hc_le) w
    obtain ⟨t, ht⟩ := hdvd
    rw [ht]
    have hiter : ∀ t', f^[p * t'] y = y := by
      intro t'
      induction t' with
      | zero => simp
      | succ t' iht =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, iht,
          show f^[p] y = y from Function.iterate_minimalPeriod]
    exact hiter t
  have hv_dvd_w : v ∣ w := by
    have := Function.IsPeriodicPt.minimalPeriod_dvd hper_g
    rwa [hmp] at this
  have hw_dvd_v : w ∣ v := by
    have h1 : w ∣ 2 ^ a * v := (dvd_mul_left w (2 ^ c)).trans (hp_fac ▸ hp_dvd)
    have hcop : Nat.Coprime w (2 ^ a) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hw_odd)
    exact hcop.dvd_of_dvd_mul_left h1
  exact ⟨c, hc_le, by rw [← hp_fac, Nat.dvd_antisymm hw_dvd_v hv_dvd_w]⟩

set_option linter.unusedVariables false in
/-- **Sharkovsky forcing theorem.** Let `I ⊆ ℝ` be a nondegenerate interval and let
`f : I → I` be continuous. If `f` has a point of minimal positive period `m`, then for every
positive integer `n` with `m ≻_S n`, `f` has a point of minimal period `n`.
Here `I.OrdConnected` expresses the interval condition, `I.Nontrivial` means that `I` contains
two distinct points, and `sharkovskyGT m n` means that `m` precedes `n` in the Sharkovsky order.

Sources: A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the line into itself",
Ukrainskiĭ Mat. Zh. 16 (1964), no. 1, 61–71; English translation in International Journal of
Bifurcation and Chaos 5 (1995), 1263–1273, https://doi.org/10.1142/S0218127495000934;
K. Burns and B. Hasselblatt, "The Sharkovsky Theorem: A Natural Direct Proof", American
Mathematical Monthly 118 (2011), no. 3, 229–244, Theorem 1.1,
https://doi.org/10.4169/amer.math.monthly.118.03.229;
L. Alsedà, J. Llibre, and M. Misiurewicz, Combinatorial Dynamics and Entropy in Dimension One,
2nd ed., World Scientific, 2000, Chapter 1, Theorem 1.1.1, https://doi.org/10.1142/4205. -/
theorem sharkovsky_forcing
    (I : Set ℝ) (hI : I.OrdConnected) (hI_nontrivial : I.Nontrivial)
    (f : I → I) (hf : Continuous f)
    (m : ℕ+) (hm : ∃ x : I, Function.minimalPeriod f x = (m : ℕ)) :
    ∀ (n : ℕ+), WantedExt.Dynamics.SharkovskyOrder.sharkovskyGT m n →
      ∃ y : I, Function.minimalPeriod f y = (n : ℕ) := by
  intro n hgt
  let a := twoExp m
  let u := ordCompl[2] (m : ℕ)
  let b := twoExp n
  let v := ordCompl[2] (n : ℕ)
  have hm_fac : 2 ^ a * u = (m : ℕ) := Nat.ordProj_mul_ordCompl_eq_self (m : ℕ) 2
  have hn_fac : 2 ^ b * v = (n : ℕ) := Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) 2
  have hu_odd : Odd u := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp
    (Nat.not_dvd_ordCompl Nat.prime_two m.property.ne'))
  have hv_odd : Odd v := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp
    (Nat.not_dvd_ordCompl Nat.prime_two n.property.ne'))
  have hu_pos : 0 < u := Nat.ordCompl_pos 2 m.property.ne'
  have hv_pos : 0 < v := Nat.ordCompl_pos 2 n.property.ne'
  -- Helper for `a' < b` with `1 < u'` odd: `2^a' * u'` forces `2^b * v`.
  have hstep_lt : ∀ (a' u' : ℕ), 1 < u' → Odd u' → a' < b →
      (∃ x : I, Function.minimalPeriod f x = 2 ^ a' * u') →
      ∃ y : I, Function.minimalPeriod f y = 2 ^ b * v := by
    intro a' u' hu'1 hu'odd ha'b ⟨x, hx⟩
    have hgu : Function.minimalPeriod (f^[2 ^ a']) x = u' :=
      minimalPeriod_iterate_of_dvd (by positivity) (by omega) hx
    have hq_even : Even (2 ^ (b - a') * v) := by
      have : 2 ^ (b - a') = 2 * 2 ^ (b - a' - 1) := by
        rw [← pow_succ', show b - a' - 1 + 1 = b - a' by omega]
      rw [this, mul_assoc]; exact even_two_mul _
    have hq_ge2 : 2 ≤ 2 ^ (b - a') * v := by
      have h1 : 2 ≤ 2 ^ (b - a') := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (b - a') := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    obtain ⟨y, hy⟩ := odd_forces hI (hf.iterate (2 ^ a')) (by obtain ⟨k, rfl⟩ := hu'odd; omega)
      hu'odd ⟨x, hgu⟩ (2 ^ (b - a') * v) (Or.inl ⟨hq_ge2, hq_even⟩)
    refine ⟨y, ?_⟩
    have hlift := lift_even_period (by omega : 1 ≤ b - a') hv_odd hy
    rw [show a' + (b - a') = b by omega] at hlift
    exact hlift
  -- Helper for `v = 1` and `b ≤ a`: `2^a * u` forces `2^b`.
  have hpow2_le : b ≤ a → b < a ∨ 1 < u →
      ∃ y : I, Function.minimalPeriod f y = 2 ^ b := by
    intro hba hstrict
    by_cases hb0 : b = 0
    · rw [hb0, pow_zero]
      obtain ⟨x, hx⟩ := hm
      exact exists_fixed_of_periodic hI hf m.property hx
    · obtain ⟨x, hx⟩ := hm
      have hsplit : (m : ℕ) = 2 ^ (b - 1) * (2 ^ (a - (b - 1)) * u) := by
        rw [← hm_fac, ← mul_assoc, ← pow_add, show b - 1 + (a - (b - 1)) = a by omega]
      have hge2 : 2 ≤ 2 ^ (a - (b - 1)) * u := by
        rcases hstrict with hlt | hu1
        · have : 2 ≤ 2 ^ (a - (b - 1)) := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ (a - (b - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        · have : 1 ≤ 2 ^ (a - (b - 1)) := Nat.one_le_pow _ _ (by omega)
          nlinarith
      have hg : Function.minimalPeriod (f^[2 ^ (b - 1)]) x = 2 ^ (a - (b - 1)) * u :=
        minimalPeriod_iterate_of_dvd (by positivity) (by omega) (hx.trans hsplit)
      obtain ⟨y, hy⟩ := exists_period_two_of_ge_two hI (hf.iterate (2 ^ (b - 1))) hge2 ⟨x, hg⟩
      refine ⟨y, ?_⟩
      have hlift := lift_even_period (c := 1) (v := 1) le_rfl odd_one (by simpa using hy)
      simpa [show b - 1 + 1 = b by omega] using hlift
  dsimp only [sharkovskyGT] at hgt
  change (1 < u ∧ 1 < v ∧ (a < b ∨ (a = b ∧ u < v))) ∨
    (1 < u ∧ v = 1) ∨ (u = 1 ∧ v = 1 ∧ b < a) at hgt
  rw [← hn_fac]
  rcases hgt with ⟨hu1, hv1, hab | ⟨hab, huv⟩⟩ | ⟨hu1, hv1⟩ | ⟨_, hv1, hba⟩
  · -- `1 < u`, `1 < v`, `a < b`.
    exact hstep_lt a u hu1 hu_odd hab (by simpa [hm_fac] using hm)
  · -- `1 < u`, `1 < v`, `a = b`, `u < v`.
    obtain ⟨x, hx⟩ := hm
    have hgu : Function.minimalPeriod (f^[2 ^ a]) x = u :=
      minimalPeriod_iterate_of_dvd (by positivity) hu_pos (hx.trans hm_fac.symm)
    obtain ⟨y, hy⟩ := odd_forces hI (hf.iterate (2 ^ a))
      (by obtain ⟨k, hk⟩ := hu_odd; omega) hu_odd ⟨x, hgu⟩ v (Or.inr huv.le)
    obtain ⟨c, hca, hcy⟩ := lift_odd_period hv_odd hy
    rcases eq_or_lt_of_le hca with rfl | hlt
    · exact ⟨y, by rw [← hab]; exact hcy⟩
    · exact hstep_lt c v hv1 hv_odd (by omega) ⟨y, hcy⟩
  · -- `1 < u`, `v = 1`.
    rw [hv1, mul_one]
    by_cases hba : b ≤ a
    · exact hpow2_le hba (Or.inr hu1)
    · have hab : a < b := by omega
      simpa [hv1] using hstep_lt a u hu1 hu_odd hab (by simpa [hm_fac] using hm)
  · -- `u = 1`, `v = 1`, `b < a`.
    rw [hv1, mul_one]
    exact hpow2_le hba.le (Or.inl hba)

end WantedExt.Dynamics.SharkovskyForcingWanted
