/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.GuardedCentralizer

/-!
# Guarded transport between two sublinear cosets
-/

@[expose] public section

open Group.Generators (exists_centralBounds)
open Group.Generators (finite_centralizer_test)

open Set Filter Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {Γ ι J : Type*} [Group Γ] [Finite ι] {P : Group.Generators Γ ι} {δ : ℝ}
  {μ : ℕ → ℝ} {ω : Ultrafilter ℕ}

private theorem guarded_coordinates [Finite J]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) (f : ℕ → J → Γ) (p q : ℕ → Γ)
    (hp : ∀ j, Tendsto (fun k => (P.wordLength ((p k)⁻¹ * f k j * p k) : ℝ) / μ k) ω (𝓝 0))
    (hq : ∀ j, Tendsto (fun k => (P.wordLength ((q k)⁻¹ * f k j * q k) : ℝ) / μ k) ω (𝓝 0)) :
    ∃ w : ℕ → Γ, (∀ k, w k ∈ guardedCentralizer (f k)) ∧
      Tendsto (fun k => (P.wordLength ((p k)⁻¹ * w k * q k) : ℝ) / μ k) ω (𝓝 0) := by
  let _ := Fintype.ofFinite J
  let d := fun (x : ℕ → Γ) j k => (P.wordLength ((x k)⁻¹ * f k j * x k) : ℝ)
  let R := fun k => ∑ j, (d p j k + d q j k)
  have hpos : ∀ k j, 0 ≤ d p j k + d q j k := fun k j => by unfold d; positivity
  have hR : ∀ k j, d p j k + d q j k ≤ R k := fun k j =>
    Finset.single_le_sum (fun i _ => hpos k i) (Finset.mem_univ j)
  have ht : Tendsto (fun k => R k / μ k) ω (𝓝 0) := by
    have hsum := tendsto_finsetSum (f := fun j k => d p j k / μ k + d q j k / μ k)
      (a := fun _ => 0 + 0) Finset.univ (fun j _ => (hp j).add (hq j))
    simpa only [R, div_eq_mul_inv, Finset.sum_mul, add_mul, add_zero, Finset.sum_const_zero]
      using hsum
  obtain ⟨B, hb⟩ := exists_centralBounds hP
  let N := Nat.card (J → Fin (B * B.factorial + 1))
  obtain ⟨C, -, hc⟩ := exists_narrow_bound J hP
  choose w hw hdist using fun k => hc (f k) (p k) (q k) (R k)
    (Finset.sum_nonneg fun j _ => hpos k j)
    (fun j => (le_add_of_nonneg_right (by unfold d; positivity)).trans (hR k j))
    (fun j => (le_add_of_nonneg_left (by unfold d; positivity)).trans (hR k j))
    _ N (hb.narrow (f k))
  refine ⟨w, hw, ?_⟩
  have hu : Tendsto (fun k => N * (2 * (C * (3 * R k + 2 * δ + 1)) + 1) / μ k) ω (𝓝 0) := by
    have hx := (((ht.const_mul 3).add (hμ.const_div_atTop (2 * δ))).add
      (hμ.const_div_atTop 1)).const_mul C
    simpa only [mul_zero, add_zero, add_div, mul_div_assoc] using
      (((hx.const_mul 2).add (hμ.const_div_atTop 1)).const_mul (N : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hμ.eventually_gt_atTop 0] with k hk
    exact div_nonneg (Nat.cast_nonneg _) hk.le
  · filter_upwards [hμ.eventually_gt_atTop 0] with k hk
    exact div_le_div_of_nonneg_right (hdist k) hk.le

private theorem finite_guarded_transport [Finite J]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) (f : J → Germ (ω : Filter ℕ) Γ) (p q : Germ (ω : Filter ℕ) Γ)
    (hp : ∀ j, p⁻¹ * f j * p ∈ sublinear P ω μ) (hq : ∀ j, q⁻¹ * f j * q ∈ sublinear P ω μ) :
    ∃ w ∈ guardedCentralizer f, p⁻¹ * w * q ∈ sublinear P ω μ := by
  choose r hr using fun j => show ∃ r : ℕ → Γ, Germ.ofFun r = f j from
    Germ.inductionOn (f j) fun r => ⟨r, rfl⟩
  induction p, q using Germ.inductionOn₂ with
  | _ a b =>
    obtain ⟨w, hw, hlen⟩ := guarded_coordinates hP hμ (fun k j => r j k) a b
      (fun j => ofFun_mem_sublinear.mp (by have hi := hp j; rw [← hr] at hi; exact hi))
      (fun j => ofFun_mem_sublinear.mp (by have hi := hq j; rw [← hr] at hi; exact hi))
    refine ⟨Germ.ofFun w, mem_guardedCentralizer.mpr ⟨?_, ?_⟩, ofFun_mem_sublinear.mpr hlen⟩
    · intro j
      rw [← hr]; exact Germ.coe_eq.mpr (Eventually.of_forall fun k =>
        (mem_guardedCentralizer.mp (hw k)).1 j)
    · intro j
      rw [← hr]
      intro hj
      obtain ⟨B, hb⟩ := exists_centralBounds hP
      exact guard_germ_iff.mpr ((hb.eventually_infinite hj).mono fun k hk =>
        (mem_guardedCentralizer.mp (hw k)).2 j hk)

-- Transport guarded conjugators using the specified displacement bounds.
theorem guarded_transport (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) (f : J → Germ (ω : Filter ℕ) Γ) (p q : Germ (ω : Filter ℕ) Γ)
    (hp : ∀ j, p⁻¹ * f j * p ∈ sublinear P ω μ) (hq : ∀ j, q⁻¹ * f j * q ∈ sublinear P ω μ) :
    ∃ w ∈ guardedCentralizer f, p⁻¹ * w * q ∈ sublinear P ω μ := by
  obtain ⟨d, hd⟩ := finite_centralizer_test hP (fun x : guardedSet f => x.val)
  have h (x : ↥d) : ∃ j, x.val.val = f j ∨ ¬ IsOfFinOrder (f j) ∧ Commute x.val.val (f j) := by
    rcases x.val.property with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨j, Or.inl hj.symm⟩
    · exact ⟨j, Or.inr hj⟩
  choose i hi using h
  obtain ⟨w, hw, ht⟩ := finite_guarded_transport hP hμ (fun x => f (i x)) p q
    (fun x => hp _) (fun x => hq _)
  refine ⟨w, Subgroup.mem_centralizer_iff.mpr (fun x hx => hd w ?_ ⟨x, hx⟩), ht⟩
  intro x hx
  rcases hi ⟨x, hx⟩ with he | ⟨hn, hc⟩
  · exact he.symm ▸ ((mem_guardedCentralizer.mp hw).1 ⟨x, hx⟩).symm
  · exact ((mem_guardedCentralizer.mp hw).2 ⟨x, hx⟩ hn _ hc).symm

end MathlibExt.GroupTheory.Shortening.Internal
