/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HyperbolicGroup.Conjugators
public import MathlibExt.GroupTheory.HyperbolicGroup.Internal.Segments
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.StableKernel
public import MathlibExt.Topology.MetricSpace.Internal.HyperbolicEquations.RealTreeStability

/-!
# Linear transport for subgroups of bounded index in centralizers
-/

@[expose] public section

open Group.Generators (exists_linear_bound)

open Set Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

open Group.Generators.Internal Metric.Hyperbolic.Internal

variable {G J X : Type*} {δ R : ℝ} {N : ℕ}

private theorem move_along [MetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : IsDeltaHyperbolic X δ) (a : G) {p q x : X}
    (hp : dist p (a • p) ≤ R) (hq : dist q (a • q) ≤ R)
    (hx : dist p x + dist x q = dist p q) : dist x (a • x) ≤ 3 * R + 2 * δ := by
  have h₀ : gromovProduct x p q ≤ R := by
    rw [gromovProduct_eq, dist_comm x p, hx, sub_self, zero_div]
    exact dist_nonneg.trans hp
  have h₁ : gromovProduct (a • x) p q ≤ R := by
    have h₂ := dist_triangle p (a • p) (a • x)
    have h₃ := dist_triangle q (a • q) (a • x)
    rw [dist_smul] at h₂ h₃
    rw [gromovProduct_eq, dist_comm (a • x) p, dist_comm (a • x) q]
    rw [dist_comm q x] at h₃
    linarith
  have h₂ := abs_dist_smul_sub_le a hp x
  rw [abs_sub_comm] at h₂
  exact (dist_le_of_near h h₀ h₁).trans (by linarith)

section

variable [NormedGroup G]

private theorem short_step {p q x y : G} {a b : G} {L : ℝ}
    (hy : dist p y + dist y q = dist p q) (hx : dist p (a • x) ≤ L)
    (hy' : dist p (b • y) ≤ L) (hmin : dist p q ≤ dist p ((a⁻¹ * b) • q)) :
    dist p y ≤ dist p x + 2 * L := by
  have hd : dist x ((a⁻¹ * b) • y) ≤ 2 * L := by
    rw [mul_smul, ← dist_smul a x _, smul_inv_smul]
    linarith [dist_triangle (a • x) p (b • y), dist_comm p (a • x)]
  have h₁ := dist_triangle p x ((a⁻¹ * b) • q)
  have h₂ := dist_triangle x ((a⁻¹ * b) • y) ((a⁻¹ * b) • q)
  rw [dist_smul] at h₂
  linarith

private theorem spaced_chain (hch : HasUnitChains G) (p q : G) {L : ℝ} (hl : 0 ≤ L)
    (hgt : (N : ℝ) * (2 * L + 1) < dist p q) :
    ∃ z : Fin (N + 1) → G, (∀ i, dist p (z i) + dist (z i) q = dist p q) ∧
      ∀ i j, i < j → dist p (z i) + 2 * L < dist p (z j) := by
  obtain ⟨n, c, h₀, hₙ, hc⟩ := hch p q
  have hleft (i : ℕ) (hi : i ≤ n) : dist p (c i) = i := by
    rw [← h₀, hc 0 (Nat.zero_le _) i hi]; simp
  have hn : dist p q = n := hₙ ▸ hleft n le_rfl
  let d := ⌊2 * L⌋₊ + 1
  have hd : (d : ℝ) ≤ 2 * L + 1 := by
    unfold d; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * L)]
  have hnd : N * d ≤ n := by
    rw [hn] at hgt
    exact_mod_cast (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)).trans hgt.le
  have hi (i : Fin (N + 1)) : i.val * d ≤ n :=
    (Nat.mul_le_mul_right d (Nat.le_of_lt_succ i.isLt)).trans hnd
  refine ⟨fun i => c (i.val * d), fun i => ?_, fun i j hij => ?_⟩
  · rw [hleft _ (hi i), hn, ← hₙ, hc _ (hi i) _ le_rfl, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hi i))]
    ring
  · rw [hleft _ (hi i), hleft _ (hi j)]
    have h₁ : (↑(i.val * d) : ℝ) + d ≤ ↑(j.val * d) := by
      exact_mod_cast (show i.val * d + d ≤ j.val * d by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hij)
    have h₂ : 2 * L < (d : ℝ) := by simpa [d] using Nat.lt_floor_add_one (2 * L)
    linarith

end

variable [Group G] {ι : Type*} [Finite ι] {P : Group.Generators G ι}

-- A bound on the number of relevant cosets in the transporter problem.
def Narrow (f : J → G) (D : Subgroup G) (N : ℕ) : Prop :=
  (∀ g ∈ D, ∀ j, Commute g (f j)) ∧ ∀ a : Fin (N + 1) → G,
    (∀ i j, Commute (a i) (f j)) → ∃ i j, i < j ∧ (a i)⁻¹ * a j ∈ D

-- Uniformly bound the transporter for a narrow subgroup.
theorem exists_narrow_bound (J : Type*) [Finite J]
    (h : @IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : J → G) (p q : G) (R : ℝ), 0 ≤ R →
      (∀ j, (P.wordLength (p⁻¹ * f j * p) : ℝ) ≤ R) →
      (∀ j, (P.wordLength (q⁻¹ * f j * q) : ℝ) ≤ R) →
      ∀ (D : Subgroup G) (N : ℕ), Narrow f D N →
      ∃ w ∈ D, (P.wordLength (p⁻¹ * w * q) : ℝ) ≤ N * (2 * (C * (3 * R + 2 * δ + 1)) + 1) := by
  let _ := P.normedGroup
  obtain ⟨C, hC, hc⟩ := exists_linear_bound P J h
  refine ⟨C, hC, fun f p q R hR hp hq D N hd => ?_⟩
  have hδ := h.nonneg
  have hw (x y g : G) : dist x (g • y) = (P.wordLength (x⁻¹ * g * y) : ℝ) := by
    rw [smul_eq_mul, dist_eq_norm_inv_mul, ← mul_assoc]; rfl
  let A := {n | ∃ w ∈ D, P.wordLength (p⁻¹ * w * q) = n}
  obtain ⟨w, hwd, he⟩ := Nat.sInf_mem (show A.Nonempty from ⟨_, 1, D.one_mem, rfl⟩)
  refine ⟨w, hwd, ?_⟩
  rw [← hw]
  have hm (u : G) (hu : u ∈ D) : dist p (w • q) ≤ dist p (u • w • q) := by
    rw [← mul_smul, hw, hw, he, Nat.cast_le]
    exact Nat.sInf_le ⟨u * w, D.mul_mem hu hwd, rfl⟩
  have hp' (j : J) := (hw p p (f j)).trans_le (hp j)
  have hq' (j : J) : dist (w • q) (f j • w • q) ≤ R := by
    rw [← mul_smul, ← (hd.1 w hwd j).eq, mul_smul, dist_smul, hw]; exact hq j
  by_contra! hgt
  let L := C * (3 * R + 2 * δ + 1)
  obtain ⟨z, hz, hsep⟩ := spaced_chain (hasUnitChains P) p (w • q)
    (show 0 ≤ L by unfold L; positivity) hgt
  have hz' (i : Fin (N + 1)) (j : J) :
      (P.wordLength ((z i)⁻¹ * f j * z i) : ℝ) ≤ 3 * R + 2 * δ := by
    rw [← hw]; exact move_along h (f j) (hp' j) (hq' j) (hz i)
  choose b hb hdist using fun i => hc f p (z i) (3 * R + 2 * δ) (by positivity)
    (fun j => (hp j).trans (by linarith)) (hz' i)
  obtain ⟨i, j, hij, hc'⟩ := hd.2 b hb
  have hb' (i : Fin (N + 1)) : dist p (b i • z i) ≤ L := by rw [hw]; exact hdist i
  exact (hsep i j hij).not_ge (short_step (hz j) (hb' i) (hb' j) (hm _ hc'))

end MathlibExt.GroupTheory.Shortening.Internal
