/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Admixture.Profile
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# The qpGraph score on a fixed length box

A matrix of polynomials specifies the design on the weight cube by evaluation at the
weight vector. The length box does not depend on the weights. Its real supremum agrees
with the extended-real `profileScore` for this feasible set.
-/

@[expose] public section

open Set Matrix MathlibExt.Biology.PopulationGenetics.QpGraph

namespace ScoreBox

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] {k : ℕ}

private theorem fixed_length_box (f : ι → ℝ) (Q : Matrix ι ι ℝ)
    (M : (Fin k → ℝ) → Matrix ι E ℝ) (hM : Continuous M) {L : ℝ} (hL : 0 ≤ L) :
    let A : Set (Fin k → ℝ) := Icc 0 1
    let K : Set (E → ℝ) := Icc 0 (fun _ => L)
    let S := fun a l => scoreS1 Q f (M a *ᵥ l)
    Continuous ↿S ∧
      (∀ a, ∃ l ∈ K, S a l = ⨆ t : K, S a t.val ∧ ∀ u ∈ K, S a u ≤ S a l) ∧
      (k = 0 → A = {0}) ∧ (IsEmpty E → K = {0} ∧ ∀ a l, M a *ᵥ l = 0) ∧
      (IsEmpty ι → ∀ a l, S a l = 0) := by
  intro A K S
  have hS : Continuous ↿S := by
    have hd : Continuous (fun z : (Fin k → ℝ) × (E → ℝ) => M z.1 *ᵥ z.2 - f) :=
      ((hM.comp continuous_fst).matrix_mulVec continuous_snd).sub continuous_const
    exact continuous_const.mul (hd.dotProduct (continuous_const.matrix_mulVec hd))
  have hK : K.Nonempty := ⟨0, left_mem_Icc.mpr fun _ => hL⟩
  refine ⟨hS, ?_, ?_, ?_, fun _ a l => scoreS1_of_isEmpty Q f _⟩
  · intro a
    have hcont : Continuous (S a) := hS.comp (Continuous.prodMk_right a)
    obtain ⟨l, hl, he, hmax⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge hK hcont.continuousOn
    exact ⟨l, hl, he.symm.trans sSup_image', hmax⟩
  · rintro rfl
    exact subsingleton_of_subsingleton.eq_singleton_of_mem (left_mem_Icc.mpr zero_le_one)
  · intro hE
    obtain ⟨hz, he, _⟩ := profileScore_of_isEmpty (scoreS1 Q f) M hK
    exact ⟨he, fun a l => by rw [hz l, mulVec_zero]⟩

/-- Fix finite sets of statistics and edges, a real estimate vector $f$, a symmetric positive
definite covariance $Q$, and $L>0$. For $k$ weights let $M(a)$ be the evaluation at $a$ of a
matrix $B$ of real polynomials in $k$ variables, with no rank assumption. The qpGraph score
$S(a,\ell)=S_1(M(a)\ell)$ is continuous on $A\times K$, where $A=[0,1]^k$ and $K=[0,L]^E$.
For each $a\in A$ the supremum over $K$ is attained. The cube is a singleton for $k=0$.
With no edges the box is a singleton and all predictions are zero. With no statistics the
score vanishes. The covariance hypothesis `_hQ` is retained for the model; continuity and
attainment need only a fixed matrix.

Source for the score: [N. Patterson, P. Moorjani, Y. Luo, S. Mallick, N. Rohland, Y. Zhan,
T. Genschoreck, T. Webster, and D. Reich, *Ancient admixture in human history*, Genetics 192
(2012), 1065–1093, eq. (6)][patterson2012ancient] (not read; unverified). Continuity and
attainment on the box are derived here. -/
theorem continuous_and_attained (f : ι → ℝ) (Q : Matrix ι ι ℝ)
    (B : Matrix ι E (MvPolynomial (Fin k) ℝ)) (L : ℝ) (_hQ : Q.PosDef) (hL : 0 < L) :
    let A : Set (Fin k → ℝ) := Icc 0 1
    let K : Set (E → ℝ) := Icc 0 (fun _ => L)
    let M := fun a => B.map (MvPolynomial.eval a)
    let S := fun a l => scoreS1 Q f (M a *ᵥ l)
    ContinuousOn ↿S (A ×ˢ K) ∧ (∀ a ∈ A, ∃ l ∈ K, S a l = ⨆ t : K, S a t.val) ∧
      (k = 0 → A = {0}) ∧ (IsEmpty E → K = {0} ∧ ∀ a l, M a *ᵥ l = 0) ∧
      (IsEmpty ι → ∀ a l, S a l = 0) :=
  let h := fixed_length_box f Q (fun a => B.map (MvPolynomial.eval a))
    (continuous_matrix fun i e => (B i e).continuous_eval) hL.le
  ⟨h.1.continuousOn, fun a _ => (h.2.1 a).imp fun _ hl => ⟨hl.1, hl.2.1⟩, h.2.2⟩

private theorem compact_profile (f : ι → ℝ) (Q : Matrix ι ι ℝ)
    (M : (Fin k → ℝ) → Matrix ι E ℝ) (hM : Continuous M) {L : ℝ} (hL : 0 ≤ L) :
    let A : Set (Fin k → ℝ) := Icc 0 1
    let K : Set (E → ℝ) := Icc 0 (fun _ => L)
    let S := fun a l => scoreS1 Q f (M a *ᵥ l)
    let P := fun a => ⨆ t : K, S a t.val
    ContinuousOn P A ∧ (∀ a ∈ A, profileScore (scoreS1 Q f) M K a = (P a : EReal)) ∧
      (∃ a ∈ A, ∃ l ∈ K, IsMaxOn P A a ∧ P a = S a l ∧ ∀ b ∈ A, ∀ u ∈ K, S b u ≤ S a l) ∧
      (k = 0 → A = {0}) ∧ (IsEmpty E → K = {0}) ∧ (IsEmpty ι → ∀ a, P a = 0) := by
  intro A K S P
  obtain ⟨hS, hsec, hk, hE, hι⟩ := fixed_length_box f Q M hM hL
  have hK : IsCompact K := isCompact_Icc
  have hP : Continuous P := by
    simpa only [sSup_image'] using hK.continuous_sSup (f := S) hS
  have hcoe (a : Fin k → ℝ) : profileScore (scoreS1 Q f) M K a = (P a : EReal) := by
    obtain ⟨l, hl, he, hle⟩ := hsec a
    rw [show P a = S a l from he.symm]
    exact le_antisymm (iSup₂_le fun u hu => EReal.coe_le_coe (hle u hu))
      (le_biSup (fun u => (S a u : EReal)) hl)
  refine ⟨hP.continuousOn, fun a _ => hcoe a, ?_, hk, fun h => (hE h).1, ?_⟩
  · have ha0 : A.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have hl0 : K.Nonempty := ⟨0, left_mem_Icc.mpr fun _ => hL⟩
    obtain ⟨⟨a, l⟩, ⟨ha, hl⟩, hmax⟩ :=
      (isCompact_Icc.prod hK).exists_isMaxOn (ha0.prod hl0) hS.continuousOn
    obtain ⟨hbest, he⟩ := ((sup_scoreS1_eq_sup_profile Q f M ha0 hl0).2.2.2.2 a ha l hl).mp hmax
    refine ⟨a, ha, l, hl, isMaxOn_iff.mpr fun b hb => ?_,
      EReal.coe_eq_coe_iff.mp ((hcoe a).symm.trans he.symm), fun b hb u hu => ?_⟩
    · exact EReal.coe_le_coe_iff.mp ((hcoe b).symm.le.trans ((hbest hb).trans (hcoe a).le))
    · exact isMaxOn_iff.mp hmax (b, u) ⟨hb, hu⟩
  · intro h a
    obtain ⟨l, _, he, _⟩ := hsec a
    exact he.symm.trans (hι h a l)

/-- For finite sets of statistics and edges, fix a real estimate vector $f$, a symmetric
positive definite covariance $Q$, and a design matrix $M(a)$ given by evaluating real
polynomials in $k$ weights. No rank condition is required. For a fixed $L>0$ use the same
box $K=[0,L]^E$ at every $a\in A=[0,1]^k$. The profile $P(a)=\sup_{\ell\in K} S_1(M(a)\ell)$
is real-valued and continuous on $A$. Some $a\in A$ maximizes $P$, and some $\ell\in K$
attains $P(a)$ and gives a joint maximum with $a$. The cube is a singleton for $k=0$, the
box is a singleton for empty $E$, and the profile is zero when there are no statistics.
The model assumes `_hQ`, but the conclusions hold for any fixed $Q$.

Source for the score and profiling convention: [N. Patterson, P. Moorjani, Y. Luo, S. Mallick,
N. Rohland, Y. Zhan, T. Genschoreck, T. Webster, and D. Reich, *Ancient admixture in human
history*, Genetics 192 (2012), 1065–1093, Materials and Methods, Admixture graph fitting,
eq. (6) and the paragraph after eq. (7)][patterson2012ancient] (not read; unverified).
Continuity and the maximum statements for the bounded profile are derived here. -/
theorem continuous_profile_joint_max (f : ι → ℝ) (Q : Matrix ι ι ℝ)
    (B : Matrix ι E (MvPolynomial (Fin k) ℝ)) (L : ℝ) (_hQ : Q.PosDef) (hL : 0 < L) :
    let A : Set (Fin k → ℝ) := Icc 0 1
    let K : Set (E → ℝ) := Icc 0 (fun _ => L)
    let M := fun a => B.map (MvPolynomial.eval a)
    let S := fun a l => scoreS1 Q f (M a *ᵥ l)
    let P := fun a => ⨆ t : K, S a t.val
    ContinuousOn P A ∧ (∀ a ∈ A, profileScore (scoreS1 Q f) M K a = (P a : EReal)) ∧
      (∃ a ∈ A, ∃ l ∈ K, IsMaxOn P A a ∧ P a = S a l ∧ ∀ b ∈ A, ∀ u ∈ K, S b u ≤ S a l) ∧
      (k = 0 → A = {0}) ∧ (IsEmpty E → K = {0}) ∧ (IsEmpty ι → ∀ a, P a = 0) :=
  compact_profile f Q (fun a => B.map (MvPolynomial.eval a))
    (continuous_matrix fun i e => (B i e).continuous_eval) hL.le

end ScoreBox
