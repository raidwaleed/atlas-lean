/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Support functions of menus in choice theory

This module proves `menuSupportFunctions_mixture_union_singleton_ball`, establishing the basic
properties of menu support functions $\sigma_A(u) = \sup_{p \in A} \sum_{z \in Z} u(z) p(z)$
for nonempty closed menus $A, B \subseteq \Delta(Z)$ and normalized tangent utility vectors
$u \in U = \{u \in \mathbb{R}^Z \mid \sum_z u(z) = 0,\; \sum_z u(z)^2 = 1\}$
(Sarver, *Econometrica* 76(2), 2008, Appendix A, Lemma 6):

- attainment of the maximum on every nonempty closed menu $A \subseteq \Delta(Z)$ via compactness;
- $1$-Lipschitz continuity of $\sigma_A$ on $U$;
- Minkowski mixture linearity $\sigma_{\lambda A + (1-\lambda) B}(u) = \lambda \sigma_A(u) +
  (1-\lambda) \sigma_B(u)$;
- union maximization $\sigma_{A \cup B}(u) = \max(\sigma_A(u), \sigma_B(u))$;
- singleton evaluation and $\sigma_{\{p^*\}}(u) = 0$ at the uniform lottery $p^*$;
- constant support value $\sigma_{B_\varepsilon(p^*) \cap \Delta(Z)}(u) = \varepsilon$ for
  $0 \le \varepsilon \le 1 / |Z|$.
-/

@[expose] public section

namespace MathlibExt.Economics.MenuSupportFunctionsWanted

def lotterySimplex (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1}

noncomputable def uniformLottery (Z : Type*) [Fintype Z] : Z → ℝ :=
  fun _ => 1 / (Fintype.card Z : ℝ)

def tangentSphere (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {u | ∑ z, u z = 0 ∧ ∑ z, u z ^ 2 = 1}

noncomputable def supportFunction (Z : Type*) [Fintype Z] (A : Set (Z → ℝ)) :
    (Z → ℝ) → ℝ :=
  fun u => sSup ((fun p => ∑ z, u z * p z) '' A)

def menuMixture (Z : Type*) (A B : Set (Z → ℝ)) (lam : ℝ) : Set (Z → ℝ) :=
  {p | ∃ a ∈ A, ∃ b ∈ B, p = fun z => lam * a z + (1 - lam) * b z}

/-! ### Helper lemmas -/

private lemma isCompact_of_isClosed_subset_simplex {Z : Type*} [Fintype Z]
    {A : Set (Z → ℝ)} (hA_closed : IsClosed A) (hA_sub : A ⊆ lotterySimplex Z) :
    IsCompact A := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Z => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hA_closed fun p hp => ?_
  intro z _
  have hsimp := hA_sub hp
  refine ⟨hsimp.1 z, ?_⟩
  have hle : p z ≤ ∑ w : Z, p w :=
    Finset.single_le_sum (fun w _ => hsimp.1 w) (Finset.mem_univ z)
  linarith [hsimp.2]

private lemma continuous_dot_right {Z : Type*} [Fintype Z] (u : Z → ℝ) :
    Continuous (fun p : Z → ℝ => ∑ z : Z, u z * p z) := by
  have hsum : ∀ s : Finset Z, Continuous fun p : Z → ℝ => ∑ z ∈ s, u z * p z := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert z s hz ih =>
        have hterm : Continuous fun p : Z → ℝ => u z * p z :=
          continuous_const.mul (continuous_apply z)
        have hadd : Continuous fun p : Z → ℝ => u z * p z + ∑ w ∈ s, u w * p w :=
          hterm.add ih
        simpa only [Finset.sum_insert hz] using hadd
  exact hsum Finset.univ

private lemma supportFunction_attained {Z : Type*} [Fintype Z]
    {A : Set (Z → ℝ)} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    (hA_sub : A ⊆ lotterySimplex Z) (u : Z → ℝ) :
    ∃ a ∈ A, supportFunction Z A u = ∑ z, u z * a z := by
  have hcomp : IsCompact A := isCompact_of_isClosed_subset_simplex hA_closed hA_sub
  obtain ⟨a, haA, hmax⟩ :=
    hcomp.exists_isMaxOn hA_ne (continuous_dot_right u).continuousOn
  refine ⟨a, haA, le_antisymm ?_ ?_⟩
  · refine csSup_le (hA_ne.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hmax hp
  · refine le_csSup ⟨∑ z, u z * a z, ?_⟩ ⟨a, haA, rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hmax hp

private lemma supportFunction_le_of_mem {Z : Type*} [Fintype Z]
    {A : Set (Z → ℝ)} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    (hA_sub : A ⊆ lotterySimplex Z) (u : Z → ℝ) {p : Z → ℝ} (hp : p ∈ A) :
    ∑ z, u z * p z ≤ supportFunction Z A u := by
  obtain ⟨a, haA, hmax⟩ :=
    (isCompact_of_isClosed_subset_simplex hA_closed hA_sub).exists_isMaxOn hA_ne
      (continuous_dot_right u).continuousOn
  refine le_csSup ⟨∑ z, u z * a z, ?_⟩ ⟨p, hp, rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hmax hq

private lemma supportFunction_continuousOn {Z : Type*} [Fintype Z]
    {A : Set (Z → ℝ)} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    (hA_sub : A ⊆ lotterySimplex Z) :
    ContinuousOn (supportFunction Z A) (tangentSphere Z) := by
  have hlip : LipschitzWith 1 (supportFunction Z A) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hstep : ∀ x y : Z → ℝ,
        supportFunction Z A x - supportFunction Z A y ≤ dist x y := by
      intro x y
      obtain ⟨a, haA, hxa⟩ := supportFunction_attained hA_ne hA_closed hA_sub x
      have hya : ∑ z, y z * a z ≤ supportFunction Z A y :=
        supportFunction_le_of_mem hA_ne hA_closed hA_sub y haA
      have hsimp := hA_sub haA
      have hdiff : (∑ z, x z * a z) - (∑ z, y z * a z) ≤ dist x y := by
        rw [← Finset.sum_sub_distrib]
        calc
          ∑ z : Z, (x z * a z - y z * a z)
            = ∑ z : Z, (x z - y z) * a z := by
                refine Finset.sum_congr rfl fun z _ => by ring
          _ ≤ ∑ z : Z, dist x y * a z := by
                refine Finset.sum_le_sum fun z _ => ?_
                have hdz : x z - y z ≤ dist x y := by
                  have h1 : |x z - y z| ≤ dist x y := by
                    simpa [Real.dist_eq] using dist_le_pi_dist x y z
                  exact le_trans (le_abs_self _) h1
                exact mul_le_mul_of_nonneg_right hdz (hsimp.1 z)
          _ = dist x y * ∑ z : Z, a z := by rw [← Finset.mul_sum]
          _ = dist x y := by rw [hsimp.2, mul_one]
      linarith
    have h1 := hstep u v
    have h2 := hstep v u
    rw [dist_comm] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  exact hlip.continuous.continuousOn

private lemma supportFunction_ball {Z : Type*} [Fintype Z]
    (hcard : 2 ≤ Fintype.card Z) {u : Z → ℝ} (hu : u ∈ tangentSphere Z)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / (Fintype.card Z : ℝ)) :
    supportFunction Z {p ∈ lotterySimplex Z |
      Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps} u = eps := by
  set B : Set (Z → ℝ) := {p ∈ lotterySimplex Z |
    Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps}
  have hcard_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := by
    have : 0 < Fintype.card Z := by omega
    exact Nat.cast_pos.mpr this
  -- Upper bound: Cauchy-Schwarz on `∑ u_z (p_z - p*_z)`.
  have hub : ∀ p ∈ B, ∑ z : Z, u z * p z ≤ eps := by
    intro p hp
    have hshift : ∑ z : Z, u z * p z = ∑ z : Z, u z * (p z - uniformLottery Z z) := by
      have h0 : ∑ z : Z, u z * uniformLottery Z z = 0 := by
        simp only [uniformLottery]
        rw [← Finset.sum_mul, hu.1, zero_mul]
      calc
        ∑ z : Z, u z * p z = (∑ z : Z, u z * p z) - ∑ z : Z, u z * uniformLottery Z z := by
            rw [h0, sub_zero]
        _ = ∑ z : Z, u z * (p z - uniformLottery Z z) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ => by ring
    rw [hshift]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun z => p z - uniformLottery Z z)
    rw [hu.2, one_mul] at hcs
    have hdist_sq : ∑ z : Z, (p z - uniformLottery Z z) ^ 2 ≤ eps ^ 2 := by
      have hnn : 0 ≤ ∑ z : Z, (p z - uniformLottery Z z) ^ 2 :=
        Finset.sum_nonneg fun z _ => sq_nonneg _
      have hsq := sq_le_sq'
        (by linarith [Real.sqrt_nonneg (∑ z : Z, (p z - uniformLottery Z z) ^ 2)]) hp.2
      rwa [Real.sq_sqrt hnn] at hsq
    have hsq_le : (∑ z : Z, u z * (p z - uniformLottery Z z)) ^ 2 ≤ eps ^ 2 :=
      le_trans hcs hdist_sq
    have habs : |∑ z : Z, u z * (p z - uniformLottery Z z)| ≤ eps := by
      have h1 := sq_le_sq.mp hsq_le
      rwa [abs_of_nonneg heps0] at h1
    exact le_trans (le_abs_self _) habs
  -- Witness `p0 = uniformLottery Z + eps * u` lies in `B` and attains `eps`.
  let p0 : Z → ℝ := fun z => uniformLottery Z z + eps * u z
  have hp0_mem : p0 ∈ B := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro z
      have hu2 : u z ^ 2 ≤ 1 := by
        have hle : u z ^ 2 ≤ ∑ w : Z, u w ^ 2 :=
          Finset.single_le_sum (fun w _ => sq_nonneg (u w)) (Finset.mem_univ z)
        linarith [hu.2]
      have hu_ge : -1 ≤ u z := by
        have h1 : |u z| ≤ 1 := by
          have : |u z| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hu2
          nlinarith [abs_nonneg (u z)]
        exact (abs_le.mp h1).1
      dsimp only [p0, uniformLottery]
      nlinarith
    · simp only [p0, uniformLottery, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, hu.1, mul_zero, add_zero]
      exact mul_one_div_cancel hcard_pos.ne'
    · have hsum_sq : ∑ z : Z, (p0 z - uniformLottery Z z) ^ 2 = eps ^ 2 := by
        have h1 : ∀ z : Z, (p0 z - uniformLottery Z z) ^ 2 = eps ^ 2 * u z ^ 2 := fun z => by
          dsimp only [p0]; ring
        simp_rw [h1]
        rw [← Finset.mul_sum, hu.2, mul_one]
      rw [hsum_sq, Real.sqrt_sq heps0]
  have hp0_val : ∑ z : Z, u z * p0 z = eps := by
    have h1 : ∀ z : Z, u z * p0 z = (1 / (Fintype.card Z : ℝ)) * u z + eps * u z ^ 2 := fun z => by
      dsimp only [p0, uniformLottery]; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu.1, hu.2]
    ring
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨∑ z, u z * p0 z, p0, hp0_mem, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hub p hp
  · refine le_csSup ⟨eps, ?_⟩ ⟨p0, hp0_mem, hp0_val⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hub p hp

/-! ### Main theorem -/

/-- **Support functions of menus.** Let `Z` be a finite set with `|Z| ≥ 2`,
`lotterySimplex Z` the probability simplex `Δ(Z)`, `tangentSphere Z` the set
`U = {u : ∑ u = 0 ∧ ∑ u ^ 2 = 1}`, `supportFunction Z A u = max_{p ∈ A} u · p`
(formalized as the `sSup` of the values on `A`; attainment is stated),
`menuMixture Z A B lam` the Minkowski mixture `λA + (1-λ)B`, and
`uniformLottery Z` the uniform lottery `p*`. For nonempty closed menus
`A, B ⊆ Δ(Z)`, `lam ∈ [0, 1]` and `u ∈ U`: the maximum over each menu is
attained and the support function is continuous on `U`; the mixture linearizes
the support function when both menus are convex; the union takes the pointwise
maximum; singletons evaluate the dot product (hence `σ_{p*} = 0`); and the
`ε`-ball around `p*` in `Δ(Z)` (Euclidean norm, as `Real.sqrt` of the sum of
squares) has constant support value `ε` for `0 ≤ ε ≤ 1 / |Z|`.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
_Econometrica_ 76(2) (2008), 263–305,
https://doi.org/10.1111/j.1468-0262.2008.00834.x, Appendix A, Lemma 6 (p. 289).
Part 1 is Lemma 6, part 2 (cited by Sarver to Rockafellar (1970) and Schneider
(1993, Theorem 1.7.5)); part 2 is used by Sarver in Appendix C.4. (not read; unverified) -/
theorem menuSupportFunctions_mixture_union_singleton_ball
    (Z : Type*) [Fintype Z]
    (hcard : 2 ≤ Fintype.card Z)
    (A B : Set (Z → ℝ))
    (hA_nonempty : A.Nonempty)
    (hA_closed : IsClosed A)
    (hA_sub : A ⊆ lotterySimplex Z)
    (hB_nonempty : B.Nonempty)
    (hB_closed : IsClosed B)
    (hB_sub : B ⊆ lotterySimplex Z)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (u : Z → ℝ) (hu : u ∈ tangentSphere Z) :
    (∃ a ∈ A, supportFunction Z A u = ∑ z, u z * a z) ∧
    (∃ b ∈ B, supportFunction Z B u = ∑ z, u z * b z) ∧
    ContinuousOn (supportFunction Z A) (tangentSphere Z) ∧
    ContinuousOn (supportFunction Z B) (tangentSphere Z) ∧
    (Convex ℝ A → Convex ℝ B →
      supportFunction Z (menuMixture Z A B lam) u =
        lam * supportFunction Z A u + (1 - lam) * supportFunction Z B u) ∧
    (supportFunction Z (A ∪ B) u =
      max (supportFunction Z A u) (supportFunction Z B u)) ∧
    (∀ p ∈ lotterySimplex Z, supportFunction Z {p} u = ∑ z, u z * p z) ∧
    (supportFunction Z {uniformLottery Z} u = 0) ∧
    (∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 / (Fintype.card Z : ℝ) →
      supportFunction Z {p ∈ lotterySimplex Z |
        Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps} u = eps) := by
  have hA_att := supportFunction_attained hA_nonempty hA_closed hA_sub u
  have hB_att := supportFunction_attained hB_nonempty hB_closed hB_sub u
  refine ⟨hA_att, hB_att,
    supportFunction_continuousOn hA_nonempty hA_closed hA_sub,
    supportFunction_continuousOn hB_nonempty hB_closed hB_sub,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    obtain ⟨a₀, ha₀, hA_eq⟩ := hA_att
    obtain ⟨b₀, hb₀, hB_eq⟩ := hB_att
    let p₀ : Z → ℝ := fun z => lam * a₀ z + (1 - lam) * b₀ z
    have hp₀_mem : p₀ ∈ menuMixture Z A B lam := ⟨a₀, ha₀, b₀, hb₀, rfl⟩
    have hval : ∀ a b : Z → ℝ,
        ∑ z : Z, u z * (lam * a z + (1 - lam) * b z) =
          lam * (∑ z : Z, u z * a z) + (1 - lam) * (∑ z : Z, u z * b z) := by
      intro a b
      have h1 : ∀ z : Z, u z * (lam * a z + (1 - lam) * b z) =
          lam * (u z * a z) + (1 - lam) * (u z * b z) := fun z => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hub : ∀ p ∈ menuMixture Z A B lam,
        ∑ z : Z, u z * p z ≤ lam * supportFunction Z A u + (1 - lam) * supportFunction Z B u := by
      rintro p ⟨a, ha, b, hb, rfl⟩
      rw [hval a b]
      have h1 := supportFunction_le_of_mem hA_nonempty hA_closed hA_sub u ha
      have h2 := supportFunction_le_of_mem hB_nonempty hB_closed hB_sub u hb
      have hlam0 : 0 ≤ lam := hlam.1
      have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
      nlinarith
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨∑ z, u z * p₀ z, p₀, hp₀_mem, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hub p hp
    · refine le_csSup ⟨lam * supportFunction Z A u + (1 - lam) * supportFunction Z B u, ?_⟩
        ⟨p₀, hp₀_mem, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact hub p hp
      · dsimp only [p₀]
        rw [hval a₀ b₀, ← hA_eq, ← hB_eq]
  · obtain ⟨a₀, ha₀, hA_eq⟩ := hA_att
    obtain ⟨b₀, hb₀, hB_eq⟩ := hB_att
    have hub : ∀ p ∈ A ∪ B,
        ∑ z : Z, u z * p z ≤ max (supportFunction Z A u) (supportFunction Z B u) := by
      intro p hp
      rcases hp with hpA | hpB
      · exact le_trans (supportFunction_le_of_mem hA_nonempty hA_closed hA_sub u hpA)
          (le_max_left _ _)
      · exact le_trans (supportFunction_le_of_mem hB_nonempty hB_closed hB_sub u hpB)
          (le_max_right _ _)
    have hbdd : BddAbove ((fun p : Z → ℝ => ∑ z : Z, u z * p z) '' (A ∪ B)) := by
      refine ⟨max (supportFunction Z A u) (supportFunction Z B u), ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hub p hp
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨∑ z, u z * a₀ z, a₀, Or.inl ha₀, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hub p hp
    · refine max_le ?_ ?_
      · rw [hA_eq]
        exact le_csSup hbdd ⟨a₀, Or.inl ha₀, rfl⟩
      · rw [hB_eq]
        exact le_csSup hbdd ⟨b₀, Or.inr hb₀, rfl⟩
  · intro p _
    simp [supportFunction]
  · simp only [supportFunction, Set.image_singleton, csSup_singleton, uniformLottery]
    rw [← Finset.sum_mul, hu.1, zero_mul]
  · intro eps heps0 heps1
    exact supportFunction_ball hcard hu heps0 heps1

end MathlibExt.Economics.MenuSupportFunctionsWanted
