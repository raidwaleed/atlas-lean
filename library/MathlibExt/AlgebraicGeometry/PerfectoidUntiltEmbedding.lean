/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltPoints

/-!
# Comparison opens under tilting

Sharp approximations of two elements, after clearing the same denominator, recover the
basic open comparing their values. The induced map of spectra is therefore an embedding.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.Presentation

open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal
open AffineAdicSpectra Topology Filter

variable {p : ℕ} [hp : Fact p.Prime] {C : CharPPerfectoidPair p} (P : Presentation C)

private theorem clear (x y : P.model.untilt.ring) :
    ∃ q : P.model.untilt.ring, IsUnit q ∧
      q * x ∈ P.model.untilt.powerbounded ∧ q * y ∈ P.model.untilt.powerbounded := by
  let t := P.model.sh P.model.ϖ
  have hn : IsTopologicallyNilpotent t := P.model.isTopologicallyNilpotent_inc_root_zero
  have hu : IsUnit t := P.model.isUnit_inc_root 0
  have ht := HuberPair.mem_powerbounded_of_isTopologicallyNilpotent hn
  obtain ⟨m, hm⟩ := HuberPair.exists_pow_mul_mem_powerbounded hn x
  obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_mem_powerbounded hn y
  refine ⟨t ^ (m + n), hu.pow _, ?_, ?_⟩
  · rw [add_comm, pow_add, mul_assoc]
    exact mul_mem (pow_mem ht _) hm
  · rw [pow_add, mul_assoc]
    exact mul_mem (pow_mem ht _) hn

private theorem approx (x : P.model.untilt.ring) (hx : x ∈ P.model.untilt.powerbounded) (n : ℕ) :
    ∃ a : C.powerbounded, ∀ v : P.model.untilt.Space,
      let z := P.model.sh P.model.ϖ * x
      P.model.val v (P.model.sh a) = P.model.val v z ∨
        (P.model.val v z ≤ P.model.val v (P.model.sh P.model.ϖ) ^ n ∧
         P.model.val v (P.model.sh a) ≤ P.model.val v (P.model.sh P.model.ϖ) ^ n) := by
  rw [← SetLike.mem_coe, P.model.powerbounded_eq_range] at hx
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := Untilt.mk_surjective P.model.ξ b
  exact P.model.exists_uniform_approximation w n

private theorem basic_iff (v : P.model.untilt.Space) (a b : P.model.untilt.ring) :
    v.1 ∈ basicOpen a b ↔ P.model.val v a ≤ P.model.val v b ∧ 0 < P.model.val v b := by
  let := v.1.relation
  simp only [basicOpen, Set.mem_ofPred_eq, (P.model.val v).vle_iff_le, map_zero, not_le]

private theorem basic_scaled (x y q : P.model.untilt.ring) (hq : IsUnit q)
    (v : P.model.untilt.Space) :
    v.1 ∈ basicOpen x y ↔ v.1 ∈ basicOpen (q * x) (q * y) := by
  have hq0 := zero_lt_iff.mpr (hq.map (P.model.val v)).ne_zero
  rw [P.basic_iff, P.basic_iff, map_mul, map_mul, mul_le_mul_iff_right₀ hq0]
  simp only [zero_lt_iff, ne_eq, mul_eq_zero, hq0.ne', false_or]

private theorem point_basic (v : P.model.untilt.Space) (a b : C.powerbounded) :
    (P.point v).1 ∈ basicOpen (a : C.ring) b ↔
      P.model.val v (P.model.sh a) ≤ P.model.val v (P.model.sh b) ∧
      0 < P.model.val v (P.model.sh b) := by
  rw [← P.basic_iff]
  simp only [basicOpen, Set.mem_ofPred_eq, P.point_vle, P.sharp_coe, P.sharp_zero]

private theorem recover (x y : P.model.untilt.ring) :
    ∃ W : Set C.toHuberPair.Space, IsOpen W ∧
      ∀ v : P.model.untilt.Space, v.1 ∈ basicOpen x y ↔ P.point v ∈ W := by
  obtain ⟨q, hq, hx, hy⟩ := P.clear x y
  choose a ha using fun n : ℕ ↦ P.approx _ hx (n + 1)
  choose b hb using fun n : ℕ ↦ P.approx _ hy (n + 1)
  let U (s t : C.powerbounded) : Set C.toHuberPair.Space :=
    Subtype.val ⁻¹' basicOpen (s : C.ring) t
  have ho (s t : C.powerbounded) : IsOpen (U s t) := by
    have he : IsOpen (basicOpen (s : C.ring) t) :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, rfl⟩
    exact he.preimage continuous_subtype_val
  refine ⟨⋃ n, U (P.model.ϖ ^ n) (b n) ∩ U (a n) (b n),
    isOpen_iUnion fun _ ↦ (ho _ _).inter (ho _ _), fun v ↦ ?_⟩
  let π := P.model.sh P.model.ϖ
  have hu : IsUnit π := P.model.isUnit_inc_root 0
  have hp0 := zero_lt_iff.mpr (hu.map (P.model.val v)).ne_zero
  let := v.1.relation
  have hp1 : P.model.val v π < 1 := lt_of_not_ge fun h ↦
    P.model.untilt.not_one_vle P.model.isTopologicallyNilpotent_inc_root_zero v
      ((P.model.val v).one_vle_iff.mpr h)
  rw [P.basic_scaled x y q hq, P.basic_scaled _ _ π hu, P.basic_iff]
  simp only [Set.mem_iUnion, Set.mem_inter_iff, U, Set.mem_preimage, P.point_basic,
    P.model.sh_pow, map_pow]
  have hlt (n : ℕ) : P.model.val v π ^ (n + 1) < P.model.val v π ^ n := by
    rw [pow_succ]
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ (pow_pos hp0 n)).mpr hp1
  constructor
  · rintro ⟨h, hpos⟩
    have hzero : v.1.relation.vlt 0 (π * (q * y)) := by
      rw [(P.model.val v).vlt_iff_lt, map_zero]
      exact hpos
    obtain ⟨n, hn⟩ := P.model.isTopologicallyNilpotent_inc_root_zero.exists_pow_mem_of_mem_nhds
      ((v.2.1 _).mem_nhds hzero)
    have hny : P.model.val v π ^ n < P.model.val v (π * (q * y)) := by
      rw [← map_pow, ← (P.model.val v).vlt_iff_lt]
      exact hn
    have he := (hb n v).resolve_right fun hlow ↦ (hlt n).not_ge (hny.le.trans hlow.1)
    refine ⟨n, ?_⟩
    rw [he]
    refine ⟨⟨hny.le, hpos⟩, ?_, hpos⟩
    rcases ha n v with hax | hax
    · exact hax.le.trans h
    · exact hax.2.trans ((hlt n).trans hny).le
  · rintro ⟨n, ⟨hbound, hpos⟩, hab, _⟩
    have he := (hb n v).resolve_right fun hlow ↦ (hlt n).not_ge (hbound.trans hlow.2)
    rw [← he]
    refine ⟨?_, hpos⟩
    rcases ha n v with hax | hax
    · exact hax.ge.trans hab
    · exact hax.1.trans ((hlt n).le.trans hbound)

/-- The inverse image of the topology on the characteristic-p spectrum is the full topology. -/
theorem inducing_point : IsInducing P.point := by
  rw [isInducing_iff_nhds]
  intro v
  refine le_antisymm (Filter.map_le_iff_le_comap.mp P.continuous_point.continuousAt) ?_
  apply (P.model.untilt.le_nhds_iff _ v).mpr
  intro x y hxy
  obtain ⟨W, ho, he⟩ := P.recover x y
  exact mem_comap.mpr ⟨W, ho.mem_nhds ((he v).mp hxy), fun u hu ↦ (he u).mpr hu⟩

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.Presentation
