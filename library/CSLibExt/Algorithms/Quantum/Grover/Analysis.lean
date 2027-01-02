/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Quantum.Grover.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Exact analysis of Grover search

For a nonempty proper marked subset, define
`θ = arcsin (sqrt (marked.card / Fintype.card α))`. In normalized coordinates,
one Grover step is rotation by `2θ`. Consequently, after `k` iterations the
marked probability is `sin² ((2k + 1)θ)`.
-/

@[expose] public section

namespace Cslib.Grover

/-- **Grover angle.** For a finite search space $\alpha$ and a marked set $M \subseteq \alpha$, the
Grover angle of $M$ is $\theta = \arcsin \sqrt{|M| / |\alpha|}$, where the quotient
$|M| / |\alpha|$ is taken to be $0$ when $\alpha$ is empty. -/
noncomputable def groverAngle {α : Type*} [Fintype α] (marked : Finset α) : ℝ :=
  Real.arcsin (Real.sqrt ((marked.card : ℝ) / Fintype.card α))

theorem sin_groverAngle {α : Type*} [Fintype α]
    (marked : Finset α) (hMarked : marked.Nonempty) :
    Real.sin (groverAngle marked) =
      Real.sqrt marked.card / Real.sqrt (Fintype.card α) := by
  unfold groverAngle
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (marked.card / Fintype.card α)])
    (Real.sqrt_le_one.mpr ((div_le_one (Nat.cast_pos.mpr
      (hMarked.card_pos.trans_le marked.card_le_univ))).mpr
      (Nat.cast_le.mpr marked.card_le_univ))), Real.sqrt_div (Nat.cast_nonneg _)]

theorem cos_groverAngle {α : Type*} [Fintype α] [DecidableEq α]
    (marked : Finset α) (hMarked : marked.Nonempty) :
    Real.cos (groverAngle marked) =
      Real.sqrt markedᶜ.card / Real.sqrt (Fintype.card α) := by
  unfold groverAngle
  rw [Real.cos_arcsin, Real.sq_sqrt (by positivity),
    one_sub_div (Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero α ‹Fintype α› hMarked.to_type)),
    ← Nat.cast_sub marked.card_le_univ, ← Finset.card_compl, Real.sqrt_div (Nat.cast_nonneg _)]

theorem cos_two_groverAngle {α : Type*} [Fintype α] [DecidableEq α]
    (marked : Finset α) (hMarked : marked.Nonempty) :
    Real.cos (2 * groverAngle marked) =
      ((markedᶜ.card : ℝ) - marked.card) / Fintype.card α := by
  rw [Real.cos_two_mul', sin_groverAngle marked hMarked, cos_groverAngle marked hMarked, div_pow,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), sub_div]

theorem sin_two_groverAngle {α : Type*} [Fintype α] [DecidableEq α]
    (marked : Finset α) (hMarked : marked.Nonempty) :
    Real.sin (2 * groverAngle marked) =
      2 * Real.sqrt marked.card * Real.sqrt markedᶜ.card /
        Fintype.card α := by
  rw [Real.sin_two_mul, sin_groverAngle marked hMarked, cos_groverAngle marked hMarked,
    mul_assoc, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_div_assoc',
    ← mul_assoc]

/-- **Symmetric Grover state at a given angle.** Let $\alpha$ be a finite search space and
$M \subseteq \alpha$ a marked set with complement $M^c$. For a real number $\varphi$, this is the
real amplitude vector on $\alpha$ whose value is $\sin\varphi / \sqrt{|M|}$ at every point of $M$
and $\cos\varphi / \sqrt{|M^c|}$ at every point of $M^c$.

When $M$ and $M^c$ are nonempty, the marked and unmarked parts of this vector have Euclidean
norms $|\sin\varphi|$ and $|\cos\varphi|$. -/
noncomputable def angleAmplitude {α : Type*} [Fintype α] [DecidableEq α]
    (marked : Finset α) (φ : ℝ) : Amplitude α :=
  symmetricAmplitude marked (Real.sin φ / Real.sqrt marked.card)
    (Real.cos φ / Real.sqrt markedᶜ.card)

theorem groverStep_angleAmplitude {α : Type*} [Fintype α] [DecidableEq α]
    (marked : Finset α) (hMarked : marked.Nonempty)
    (hUnmarked : markedᶜ.Nonempty) (φ : ℝ) :
    groverStep marked (angleAmplitude marked φ) =
      angleAmplitude marked (φ + 2 * groverAngle marked) := by
  have hm := Real.sqrt_ne_zero'.mpr (Nat.cast_pos (α := ℝ).mpr hMarked.card_pos)
  have hu := Real.sqrt_ne_zero'.mpr (Nat.cast_pos (α := ℝ).mpr hUnmarked.card_pos)
  have hsm := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) marked.card)
  have hsu := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) markedᶜ.card)
  have hn : (Fintype.card α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero α ‹Fintype α› hMarked.to_type)
  unfold angleAmplitude
  rw [groverStep_symmetricAmplitude, markedAmplitudeNext, unmarkedAmplitudeNext,
    Real.sin_add, Real.cos_add, cos_two_groverAngle marked hMarked,
    sin_two_groverAngle marked hMarked]
  unfold oracleMean
  rw [← Finset.card_add_card_compl marked, Nat.cast_add] at hn ⊢
  generalize Real.sqrt marked.card = sm at *
  generalize Real.sqrt markedᶜ.card = su at *
  rw [← hsm, ← hsu] at hn ⊢
  congr 1 <;> field_simp <;> ring

theorem angleAmplitude_groverAngle_eq_uniform {α : Type*} [Fintype α]
    [DecidableEq α] (marked : Finset α) (hMarked : marked.Nonempty)
    (hUnmarked : markedᶜ.Nonempty) :
    angleAmplitude marked (groverAngle marked) = uniformAmplitude α := by
  rw [angleAmplitude, sin_groverAngle marked hMarked, cos_groverAngle marked hMarked,
    div_right_comm, div_self (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hMarked.card_pos)),
    div_right_comm, div_self (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hUnmarked.card_pos))]
  exact (uniformAmplitude_eq_symmetricAmplitude marked).symm

/-- **Grover iterate.** Let $\alpha$ be a finite search space and $M \subseteq \alpha$ a marked
set. For $k \in \mathbb{N}$ and a real amplitude vector $\psi : \alpha \to \mathbb{R}$, the $k$-th
Grover iterate of $\psi$ is the vector obtained by applying the Grover step for $M$ to $\psi$
$k$ times; the $0$-th iterate is $\psi$ itself. -/
noncomputable def groverIterate {α : Type*} [Fintype α] [DecidableEq α]
    (marked : Finset α) (k : ℕ) (ψ : Amplitude α) : Amplitude α :=
  (groverStep marked)^[k] ψ

/-- **Grover iteration preserves the squared norm.** Let $\alpha$ be a nonempty finite search space
with decidable equality and $M \subseteq \alpha$ a marked set. For every real amplitude vector
$\psi : \alpha \to \mathbb{R}$ and every $k \in \mathbb{N}$, let $\psi_k$ be the vector obtained
from $\psi$ by applying the Grover step for $M$ $k$ times. Then
$\sum_{x \in \alpha} \psi_k(x)^2 = \sum_{x \in \alpha} \psi(x)^2$. -/
@[simp]
theorem amplitudeNormSq_groverIterate {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (marked : Finset α) (k : ℕ)
    (ψ : Amplitude α) :
    amplitudeNormSq (groverIterate marked k ψ) = amplitudeNormSq ψ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [groverIterate, Function.iterate_succ_apply', amplitudeNormSq_groverStep]
      simpa [groverIterate] using ih

/-- **Grover iterates of the uniform state are unit vectors.** Let $\alpha$ be a nonempty finite
search space, $M \subseteq \alpha$ a marked set, and $u$ the uniform amplitude vector, given by
$u(x) = 1/\sqrt{|\alpha|}$ for every $x \in \alpha$. For every $k \in \mathbb{N}$, let $\psi_k$
be the vector obtained from $u$ by applying the Grover step for $M$ $k$ times. Then
$\sum_{x \in \alpha} \psi_k(x)^2 = 1$. -/
@[simp]
theorem amplitudeNormSq_groverIterate_uniform {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] (marked : Finset α) (k : ℕ) :
    amplitudeNormSq (groverIterate marked k (uniformAmplitude α)) = 1 := by
  rw [amplitudeNormSq_groverIterate, amplitudeNormSq_uniformAmplitude]

/-- **Grover phase.** Let $\alpha$ be a finite search space, $M \subseteq \alpha$ a marked set and
$\theta$ the Grover angle of $M$. For $k \in \mathbb{N}$, the Grover phase of $M$ after $k$
iterations is the real number $(2k + 1)\theta$.

When $M$ and its complement are both nonempty, this is the phase reached from the uniform
initial state after $k$ Grover steps. -/
noncomputable def groverPhase {α : Type*} [Fintype α]
    (marked : Finset α) (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1) * groverAngle marked

theorem groverIterate_uniform_eq_angleAmplitude {α : Type*} [Fintype α]
    [DecidableEq α] (marked : Finset α) (hMarked : marked.Nonempty)
    (hUnmarked : markedᶜ.Nonempty) (k : ℕ) :
    groverIterate marked k (uniformAmplitude α) =
      angleAmplitude marked (groverPhase marked k) := by
  induction k with
  | zero =>
      simpa [groverIterate, groverPhase] using
        (angleAmplitude_groverAngle_eq_uniform marked hMarked hUnmarked).symm
  | succ k ih =>
      rw [groverIterate, Function.iterate_succ_apply']
      change groverStep marked (groverIterate marked k (uniformAmplitude α)) = _
      rw [ih, groverStep_angleAmplitude marked hMarked hUnmarked]
      congr 1
      simp [groverPhase, Nat.cast_succ]
      ring

theorem markedProbability_angleAmplitude {α : Type*} [Fintype α]
    [DecidableEq α] (marked : Finset α) (hMarked : marked.Nonempty)
    (φ : ℝ) :
    markedProbability marked (angleAmplitude marked φ) = (Real.sin φ) ^ 2 := by
  have hm0 : (marked.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMarked.card_ne_zero
  rw [angleAmplitude, markedProbability_symmetricAmplitude, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp [hm0]

/-- **Exact success probability of Grover search.** Let $\alpha$ be a finite search space and
$M \subseteq \alpha$ a marked set such that both $M$ and its complement are nonempty, and let
$\theta = \arcsin \sqrt{|M| / |\alpha|}$ be the Grover angle of $M$. For $k \in \mathbb{N}$, let
$\psi_k$ be the vector obtained by applying the Grover step for $M$ $k$ times to the uniform
amplitude vector, whose value is $1/\sqrt{|\alpha|}$ at every point. Then the marked probability
of $\psi_k$ is $\sum_{x \in M} \psi_k(x)^2 = \sin^2((2k + 1)\theta)$. -/
theorem markedProbability_groverIterate_uniform {α : Type*} [Fintype α]
    [DecidableEq α] (marked : Finset α) (hMarked : marked.Nonempty)
    (hUnmarked : markedᶜ.Nonempty) (k : ℕ) :
    markedProbability marked (groverIterate marked k (uniformAmplitude α)) =
      (Real.sin (groverPhase marked k)) ^ 2 := by
  rw [groverIterate_uniform_eq_angleAmplitude marked hMarked hUnmarked,
    markedProbability_angleAmplitude marked hMarked]

end Cslib.Grover
