/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleSurgery
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Collapsing the end of an equivariant collar

Record the old parameters with weight `a` and the phase and real coordinates of the collar
with weight `1-a`. Normalization loses no information since the two weights have sum one.
-/

@[expose] public section

open Set Metric Module
open scoped ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : ℕ}

private theorem complex_record (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ L : V →L[ℝ] (Fin (finrank ℝ V) → ℂ), Function.Injective L := by
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := V) (F := Fin (finrank ℝ V) → ℝ)
    (by simp)
  let B : V →ₗ[ℝ] (Fin (finrank ℝ V) → ℂ) :=
    { toFun := fun v i => (e v i : ℂ)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  refine ⟨B.toContinuousLinearMap, fun v w hv => e.injective ?_⟩
  ext i
  exact Complex.ofReal_injective (congrFun (show B v = B w from hv) i)

/- Coordinates for collapsing the inner edge of a collar. The map is differentiable wherever
the old spherical parameter and the phase have norm one. The phase is optional at weight one. -/
theorem exists_collar_map (U V : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (K : ℕ) :
    ∃ (J : ℕ) (e : ((U × EuclideanSpace ℂ (Fin K)) × ℝ × ℂ × V) →
      U × EuclideanSpace ℂ (Fin J)),
      (∀ q a z v, ‖q.2‖ = 1 → a ∈ Icc (0 : ℝ) 1 → (a = 1 ∨ ‖z‖ = 1) →
        DifferentiableAt ℝ e (q, a, z, v) ∧ ‖(e (q, a, z, v)).2‖ = 1) ∧
      (∀ q a z v, (e (q, a, z, v)).1 = a • q.1) ∧
      (∀ q a z v, ∀ t : ℂ, ‖t‖ = 1 → e (phaseMul t q, a, t * z, v) =
        phaseMul t (e (q, a, z, v))) ∧
      (∀ q z v, e (q, 1, z, v) = e (q, 1, 0, 0)) ∧
      (∀ q z v, ‖z‖ = 1 → phaseMul (conj z) (e (q, 0, z, v)) = e (0, 0, 1, v)) ∧
      ∀ q a z v q' a' z' v', ‖q.2‖ = 1 → ‖q'.2‖ = 1 → a ∈ Icc (0 : ℝ) 1 →
        a' ∈ Icc (0 : ℝ) 1 → (a = 1 ∨ ‖z‖ = 1) → (a' = 1 ∨ ‖z'‖ = 1) →
        e (q, a, z, v) = e (q', a', z', v') → q = q' ∨ (a = 0 ∧ a' = 0 ∧ z = z' ∧ v = v') := by
  obtain ⟨L, hL⟩ := complex_record V
  let T := EuclideanSpace ℂ (Fin K) × ℂ × (Fin (finrank ℝ V) → ℂ)
  let J := finrank ℂ T
  let B : T ≃L[ℂ] EuclideanSpace ℂ (Fin J) := ContinuousLinearEquiv.ofFinrankEq (by simp [J])
  let D := (U × EuclideanSpace ℂ (Fin K)) × ℝ × ℂ × V
  let r := fun x : D => ((1 - x.2.1 : ℝ) • x.2.2.1)
  let g := fun x : D => (x.2.1 • x.1.2, r x, r x • L x.2.2.2)
  let b := fun x : D => B (g x)
  let e := fun x : D => (x.2.1 • x.1.1, ‖b x‖⁻¹ • b x)
  have hs (q : U × EuclideanSpace ℂ (Fin K)) (a : ℝ) (z : ℂ) (v : V) (hq : ‖q.2‖ = 1)
      (ha : a ∈ Icc (0 : ℝ) 1) (hz : a = 1 ∨ ‖z‖ = 1) :
      ‖(g (q,a,z,v)).1‖ = a ∧ ‖(g (q,a,z,v)).2.1‖ = 1 - a := by
    simp only [g, r, norm_smul, hq, mul_one, Real.norm_of_nonneg ha.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
    rcases hz with h | h <;> simp [h]
  have hb (x : D) (h : ‖(g x).1‖ = x.2.1 ∧ ‖(g x).2.1‖ = 1 - x.2.1) : b x ≠ 0 := by
    intro he
    have hg : g x = 0 := B.injective (he.trans B.map_zero.symm)
    rw [hg] at h
    simp at h
    linarith [h.1, h.2]
  refine ⟨J, e, ?_, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro q a z v hq ha hz
    have hn := hb (q,a,z,v) (hs q a z v hq ha hz)
    refine ⟨?_, norm_smul_inv_norm (𝕜 := ℝ) hn⟩
    have hg : Differentiable ℝ g := by unfold g r; fun_prop
    have hB : Differentiable ℝ b :=
      (B.toContinuousLinearMap.restrictScalars ℝ).differentiable.comp hg
    exact DifferentiableAt.prodMk (by fun_prop : DifferentiableAt ℝ (fun x : D => x.2.1 • x.1.1)
      (q,a,z,v)) (((hB _).norm ℂ hn).inv (norm_ne_zero_iff.mpr hn) |>.smul (hB _))
  · intro q a z v t ht
    have h : b (phaseMul t q,a,t*z,v) = t • b (q,a,z,v) := by
      unfold b
      rw [← map_smul]
      apply congrArg B
      have he : (1-a) • (t*z) = t * ((1-a) • z) := smul_comm (1-a) t z
      refine Prod.ext (smul_comm _ t _) (Prod.ext he ?_)
      change ((1-a) • (t*z)) • L v = t • ((1-a) • z) • L v
      rw [he, mul_smul]
    refine Prod.ext rfl ?_
    change ‖b (phaseMul t q,a,t*z,v)‖⁻¹ • b (phaseMul t q,a,t*z,v) =
      t • (‖b (q,a,z,v)‖⁻¹ • b (q,a,z,v))
    rw [h, norm_smul, ht, one_mul, smul_comm]
  · intro q z v; simp [e, b, g, r]
  · intro q z v hz
    have he : b (q,0,z,v) = z • b (0,0,1,v) := by
      unfold b
      rw [← map_smul]
      apply congrArg B
      simp only [g, r, sub_zero, one_smul, zero_smul]
      exact Prod.ext (smul_zero z).symm (Prod.ext (mul_one z).symm rfl)
    refine Prod.ext (by simp [e, phaseMul]) ?_
    change conj z • (‖b (q,0,z,v)‖⁻¹ • b (q,0,z,v)) = ‖b (0,0,1,v)‖⁻¹ • b (0,0,1,v)
    rw [he, norm_smul, hz, one_mul, smul_comm (conj z), smul_smul,
      conj_mul_self_of_norm hz, one_smul]
  · intro q a z v q' a' z' v' hq hq' ha ha' hz hz' he
    let x : D := (q,a,z,v)
    let y : D := (q',a',z',v')
    obtain ⟨h1,h2⟩ := hs q a z v hq ha hz
    obtain ⟨h3,h4⟩ := hs q' a' z' v' hq' ha' hz'
    let t := ‖b x‖⁻¹
    let u := ‖b y‖⁻¹
    have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr (hb x ⟨h1,h2⟩))
    have hu : 0 < u := inv_pos.mpr (norm_pos_iff.mpr (hb y ⟨h3,h4⟩))
    have he' : t • g x = u • g y := by
      apply B.injective
      have hB (r : ℝ) (v : T) : B (r • v) = r • B v :=
        map_smul (B.toContinuousLinearMap.restrictScalars ℝ) r v
      rw [hB, hB]
      exact congrArg Prod.snd he
    have h5 : t * a = u * a' := by
      have hh := congrArg (fun y : T => ‖y.1‖) he'
      change ‖t • (g x).1‖ = ‖u • (g y).1‖ at hh
      rw [norm_smul t, norm_smul u, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hu.le] at hh
      exact (congrArg (t * ·) h1.symm).trans (hh.trans (congrArg (u * ·) h3))
    have h6 : t * (1-a) = u * (1-a') := by
      have hh := congrArg (fun y : T => ‖y.2.1‖) he'
      change ‖t • (g x).2.1‖ = ‖u • (g y).2.1‖ at hh
      rw [norm_smul t, norm_smul u, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hu.le] at hh
      exact (congrArg (t * ·) h2.symm).trans (hh.trans (congrArg (u * ·) h4))
    have htu : t = u := by linarith
    rw [← htu] at he' h5
    have hg := smul_right_injective _ ht.ne' he'
    obtain rfl : a = a' := mul_left_cancel₀ ht.ne' h5
    by_cases h : a = 0
    · subst a
      have hzz : z = z' := by simpa [x, y, g, r] using congrArg (fun w : T => w.2.1) hg
      subst z'
      have hzn : z ≠ 0 := norm_ne_zero_iff.mp ((hz.resolve_left zero_ne_one).trans_ne one_ne_zero)
      refine Or.inr ⟨rfl, rfl, rfl, hL (smul_right_injective _ hzn ?_)⟩
      simpa [x, y, g, r] using congrArg (fun w : T => w.2.2) hg
    · exact Or.inl (Prod.ext (smul_right_injective _ h (congrArg Prod.fst he))
        (smul_right_injective _ h (congrArg Prod.fst hg)))

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
