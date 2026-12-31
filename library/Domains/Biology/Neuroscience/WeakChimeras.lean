/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Weak chimeras and isotropy of angular frequencies

Throughout, `Γ` is a transitive group of permutations of `n ≥ 1` oscillators. It acts on the state
space `(ℂ \ {0})^n` and on `ℝ^n` by permutation of the coordinates. The vector field `F` is
continuous and equivariant, and the flow `ϕ` is equivariant and solves `ż_k = z_k F_k(z)`.

The angular frequency vector of a configuration `z` is the limit of the time averages of `Im F`
along its trajectory, if it exists. A weak chimera is a nonempty, compact, connected,
chain-recurrent invariant set such that for every point of the set having an angular frequency
vector `ω`, the stabilizer of `ω` in `Γ` is neither trivial nor all of `Γ`.

## Main definitions

* `HasAngularFrequency`, `IsChainRecurrent`, `instantaneousSymmetry`, `setwiseSymmetry`,
  `averageFrequency`, `IsUniqueErgodicInvariantProbabilityOn`: the notions in the definition and in
  its properties.
* `weakChimera`: the predicate with its defining equivalence, the symmetry inclusions for a compact
  invariant set with a unique ergodic invariant probability measure, the group translates and the
  two-winding criterion.

## Main results

* `exists_eq_and_exists_ne_of_weakChimera`: two equal and two different angular frequencies at a
  point of a weak chimera with an angular frequency vector.
* `three_le_of_weakChimera`: the bound `3 ≤ n` for a weak chimera with an angular frequency vector
  at some point.

## References

* C. Bick, *Isotropy of angular frequencies and weak chimeras with broken symmetry*, Journal of
  Nonlinear Science 27 (2017), 605–626, https://doi.org/10.1007/s00332-016-9345-2
  (not read; unverified)
-/

@[expose] public section

namespace WantedExt.Biology.WeakChimerasWanted

open Filter MeasureTheory
open scoped Topology Pointwise

/-- Configurations of $n$ oscillators: $n$-tuples of nonzero complex numbers,
$(\mathbb{C} \setminus \{0\})^n$. -/
abbrev OscillatorState (n : ℕ) := Fin n → {z : ℂ // z ≠ 0}

/-- The configuration $z$ has angular frequency vector $\omega$ for the vector field $F$ and the
flow $\varphi$ when, for every coordinate $k$, $t \mapsto \operatorname{Im} F_k(\varphi_t z)$ is
integrable on $[0, T]$ for every $T > 0$ and
$\frac{1}{T} \int_0^T \operatorname{Im} F_k(\varphi_t z) \, dt \to \omega_k$ as $T \to \infty$.
Bick (2017), eq. (14), defines it along solutions of $\dot z_k = z_k F_k(z)$. -/
def HasAngularFrequency {n : ℕ} (F : OscillatorState n → Fin n → ℂ)
    (ϕ : Flow ℝ (OscillatorState n)) (z : OscillatorState n) (ω : Fin n → ℝ) : Prop :=
  (∀ (k : Fin n) (T : ℝ), 0 < T →
    IntervalIntegrable (fun t => (F (ϕ t z) k).im) volume 0 T) ∧
  ∀ k : Fin n,
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, (F (ϕ t z) k).im) / T)
      atTop (𝓝 (ω k))

/-- Chain recurrence of a set $A$: for every point $z$ of $A$, every $\varepsilon > 0$ and every
$T > 0$, there is a closed chain in $A$ through $z$ with jumps below $\varepsilon$ and legs of
duration at least $T$. -/
def IsChainRecurrent {n : ℕ} (ϕ : Flow ℝ (OscillatorState n))
    (A : Set (OscillatorState n)) : Prop :=
  ∀ z ∈ A, ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, 0 < T →
    ∃ m : ℕ, 0 < m ∧ ∃ (x : ℕ → OscillatorState n) (τ : ℕ → ℝ),
      x 0 = z ∧ x m = z ∧ (∀ j ≤ m, x j ∈ A) ∧
      ∀ j < m, T ≤ τ j ∧ dist (ϕ (τ j) (x j)) (x (j + 1)) < ε

/-- The instantaneous symmetry group $T(A)$: the elements of $\Gamma$ fixing every configuration
in $A$ under the coordinate-permutation action. -/
def instantaneousSymmetry {n : ℕ} (Γ : Subgroup (Equiv.Perm (Fin n)))
    (A : Set (OscillatorState n)) : Subgroup Γ :=
  letI : MulAction Γ (OscillatorState n) := arrowAction
  fixingSubgroup Γ A

/-- The setwise symmetry group `Σ(A)`, preserving `A` under coordinate permutations. -/
def setwiseSymmetry {n : ℕ} (Γ : Subgroup (Equiv.Perm (Fin n)))
    (A : Set (OscillatorState n)) : Subgroup Γ :=
  letI : MulAction Γ (OscillatorState n) := arrowAction
  MulAction.stabilizer Γ A

/-- The angular frequency vector $\Omega(A) = \int_A \operatorname{Im} F \, d\mu$. Bick (2017,
Section 3.1) defines $\Omega(A)$ for a compact invariant set $A$ carrying a unique ergodic
invariant probability measure $\mu$; here $A$ and $\mu$ are arbitrary and the integral is $0$
when $\operatorname{Im} F$ is not $\mu$-integrable on $A$. -/
noncomputable def averageFrequency {n : ℕ} (F : OscillatorState n → Fin n → ℂ)
    (A : Set (OscillatorState n)) (μ : Measure (OscillatorState n)) : Fin n → ℝ :=
  ∫ z in A, (fun k => (F z k).im) ∂μ

/-- An invariant probability measure on `A`, represented by an ambient measure concentrated
on `A` and preserved by every real-time flow map. -/
def IsInvariantProbabilityOn {n : ℕ} (ϕ : Flow ℝ (OscillatorState n))
    (A : Set (OscillatorState n)) (μ : Measure (OscillatorState n)) : Prop :=
  IsProbabilityMeasure μ ∧ μ Aᶜ = 0 ∧ ∀ t : ℝ, MeasurePreserving (ϕ t) μ μ

/-- Unique ergodicity on `A`: the invariant probability measure is ergodic for the whole
real-time action and is the only invariant probability measure concentrated on `A`. -/
def IsUniqueErgodicInvariantProbabilityOn {n : ℕ} (ϕ : Flow ℝ (OscillatorState n))
    (A : Set (OscillatorState n)) (μ : Measure (OscillatorState n)) : Prop :=
  letI : AddAction ℝ (OscillatorState n) := ϕ.toAddAction
  IsInvariantProbabilityOn ϕ A μ ∧ ErgodicVAdd ℝ (OscillatorState n) μ ∧
    ∀ ν : Measure (OscillatorState n), IsInvariantProbabilityOn ϕ A ν → ν = μ

section Action

variable {n : ℕ} {Γ : Subgroup (Equiv.Perm (Fin n))} {F : OscillatorState n → Fin n → ℂ}
  {ϕ : Flow ℝ (OscillatorState n)}

attribute [local instance] arrowAction

-- The coordinate permutation by `γ` is continuous.
private lemma continuous_perm (γ : Γ) : Continuous fun z : OscillatorState n => γ • z :=
  continuous_pi fun k => continuous_apply (γ⁻¹ • k)

-- The coordinate permutation by `γ` preserves distances.
private lemma dist_perm (γ : Γ) (z w : OscillatorState n) : dist (γ • z) (γ • w) = dist z w := by
  have h (δ : Γ) (z w : OscillatorState n) : dist (δ • z) (δ • w) ≤ dist z w :=
    (dist_pi_le_iff dist_nonneg).2 fun k => dist_le_pi_dist z w (δ⁻¹ • k)
  refine le_antisymm (h γ z w) ?_
  simpa using h γ⁻¹ (γ • z) (γ • w)

-- Angular frequency vectors of permuted configurations, for equivariant `F` and `ϕ`.
private lemma frequency_perm
    (hF : ∀ (γ : Γ) (z : OscillatorState n), F (γ • z) = γ • F z)
    (hϕ : ∀ (γ : Γ) (t : ℝ) (z : OscillatorState n), ϕ t (γ • z) = γ • ϕ t z)
    (γ : Γ) {z : OscillatorState n} {ω : Fin n → ℝ} (h : HasAngularFrequency F ϕ z ω) :
    HasAngularFrequency F ϕ (γ • z) (γ • ω) := by
  have h1 (k : Fin n) (t : ℝ) : (F (ϕ t (γ • z)) k).im = (F (ϕ t z) (γ⁻¹ • k)).im := by
    rw [hϕ, hF]
    rfl
  refine ⟨fun k T hT => ?_, fun k => ?_⟩
  · simp only [h1]
    exact h.1 _ T hT
  · simp only [h1]
    exact h.2 (γ⁻¹ • k)

-- Isotropy subgroups of permuted frequency vectors.
private lemma isotropy_perm (γ : Γ) (ω : Fin n → ℝ) :
    (⊥ < MulAction.stabilizer Γ (γ • ω) ∧ MulAction.stabilizer Γ (γ • ω) < ⊤) ↔
      ⊥ < MulAction.stabilizer Γ ω ∧ MulAction.stabilizer Γ ω < ⊤ := by
  have h (δ : Γ) : δ ∈ MulAction.stabilizer Γ (γ • ω) ↔ γ⁻¹ * δ * γ ∈ MulAction.stabilizer Γ ω := by
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
      inv_smul_eq_iff]
  rw [bot_lt_iff_ne_bot, bot_lt_iff_ne_bot, lt_top_iff_ne_top, lt_top_iff_ne_top, ne_eq, ne_eq,
    ne_eq, ne_eq, Subgroup.eq_bot_iff_forall, Subgroup.eq_bot_iff_forall, Subgroup.eq_top_iff',
    Subgroup.eq_top_iff']
  refine and_congr (not_congr ⟨fun h1 δ hδ => ?_, fun h1 δ hδ => ?_⟩)
    (not_congr ⟨fun h1 δ => ?_, fun h1 δ => (h δ).2 (h1 _)⟩)
  · have := h1 (γ * δ * γ⁻¹) ((h _).2 (by simpa [mul_assoc] using hδ))
    simpa using this
  · have := h1 _ ((h δ).1 hδ)
    simpa [mul_assoc, inv_mul_eq_iff_eq_mul] using this
  · simpa [mul_assoc] using (h (γ * δ * γ⁻¹)).1 (h1 _)

-- Chain recurrence of a permuted set, for an equivariant flow.
private lemma isChainRecurrent_perm
    (hϕ : ∀ (γ : Γ) (t : ℝ) (z : OscillatorState n), ϕ t (γ • z) = γ • ϕ t z)
    (γ : Γ) {A : Set (OscillatorState n)} (h : IsChainRecurrent ϕ A) :
    IsChainRecurrent ϕ (γ • A) := by
  rintro _ ⟨z, hz, rfl⟩ ε hε T hT
  obtain ⟨m, hm, x, τ, h0, h1, hA, hs⟩ := h z hz ε hε T hT
  refine ⟨m, hm, fun j => γ • x j, τ, by simp [h0], by simp [h1],
    fun j hj => Set.smul_mem_smul_set (hA j hj), fun j hj => ⟨(hs j hj).1, ?_⟩⟩
  simp only
  rw [hϕ, dist_perm]
  exact (hs j hj).2

-- The setwise symmetry group and the isotropy subgroup of the average frequency, for equivariant
-- `F` and `ϕ` and a unique ergodic invariant probability measure on `A`.
private lemma setwise_le_stabilizer
    (hF : ∀ (γ : Γ) (z : OscillatorState n), F (γ • z) = γ • F z)
    (hϕ : ∀ (γ : Γ) (t : ℝ) (z : OscillatorState n), ϕ t (γ • z) = γ • ϕ t z)
    {A : Set (OscillatorState n)} {μ : Measure (OscillatorState n)}
    (hμ : IsUniqueErgodicInvariantProbabilityOn ϕ A μ) :
    setwiseSymmetry Γ A ≤ MulAction.stabilizer Γ (averageFrequency F A μ) := by
  intro γ hγ
  have hA : γ • A = A := hγ
  obtain ⟨⟨hP, hA0, hinv⟩, -, huniq⟩ := hμ
  let e : OscillatorState n ≃ₜ OscillatorState n :=
    { toFun := fun z => γ • z
      invFun := fun z => γ⁻¹ • z
      left_inv := fun z => inv_smul_smul γ z
      right_inv := fun z => smul_inv_smul γ z
      continuous_toFun := continuous_perm γ
      continuous_invFun := continuous_perm γ⁻¹ }
  have he : MeasurableEmbedding e := e.measurableEmbedding
  have hpre : e ⁻¹' A = A := by
    ext z
    change γ • z ∈ A ↔ z ∈ A
    conv_lhs => rw [← hA]
    exact Set.smul_mem_smul_set_iff
  have hmap : μ.map e = μ := by
    refine huniq _ ⟨inferInstance, ?_, fun t => ?_⟩
    · rw [he.map_apply, Set.preimage_compl, hpre]
      exact hA0
    · have hm : Measurable (ϕ t) := (hinv t).measurable
      refine ⟨hm, ?_⟩
      rw [Measure.map_map hm he.measurable, show (ϕ t ∘ e) = e ∘ ϕ t from funext fun z => hϕ γ t z,
        ← Measure.map_map he.measurable hm, (hinv t).map_eq]
  let L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (γ : Equiv.Perm (Fin n)).symm).toContinuousLinearEquiv
  rw [MulAction.mem_stabilizer_iff]
  change L (averageFrequency F A μ) = averageFrequency F A μ
  rw [averageFrequency, ← L.integral_comp_comm]
  have h1 : (fun z => L fun k => (F z k).im) = fun z => (fun k => (F (e z) k).im) := by
    funext z k
    change (F z ((γ : Equiv.Perm (Fin n)).symm k)).im = (F (γ • z) k).im
    rw [hF]
    rfl
  calc ∫ z in A, L (fun k => (F z k).im) ∂μ = ∫ z in A, (fun k => (F (e z) k).im) ∂μ := by rw [h1]
    _ = ∫ z in e ⁻¹' A, (fun k => (F (e z) k).im) ∂μ := by rw [hpre]
    _ = ∫ z in A, (fun k => (F z k).im) ∂μ.map e :=
        (he.setIntegral_map (fun z => (fun k => (F z k).im)) A).symm
    _ = _ := by rw [hmap]

-- The isotropy subgroup of a frequency vector under the two winding bounds, for a transitive group.
private lemma stabilizer_ne_top
    (hTransitive : ∀ i j : Fin n, ∃ γ : Γ, (γ : Equiv.Perm (Fin n)) i = j)
    {z : OscillatorState n} {ω : Fin n → ℝ} {j ℓ : Fin n} {M R : ℝ}
    (h : HasAngularFrequency F ϕ z ω) (hR : 0 < R)
    (hM : ∀ T : ℝ, 0 < T → (∫ t in (0 : ℝ)..T, (F (ϕ t z) ℓ).im) < M)
    (hj : ∀ T : ℝ, 0 < T → R * T < (∫ t in (0 : ℝ)..T, (F (ϕ t z) j).im)) :
    MulAction.stabilizer Γ ω ≠ ⊤ := by
  intro htop
  obtain ⟨γ, hγ⟩ := hTransitive ℓ j
  have h1 : γ • ω = ω := by
    rw [← MulAction.mem_stabilizer_iff, htop]
    trivial
  have h2 : ω ℓ = ω j := by
    have := congrFun h1 j
    change ω ((γ : Equiv.Perm (Fin n)).symm j) = ω j at this
    rwa [← hγ, Equiv.symm_apply_apply, hγ] at this
  have h3 : ω ℓ ≤ 0 := by
    have hlim : Tendsto (fun T : ℝ => M / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine le_of_tendsto_of_tendsto (h.2 ℓ) hlim ((eventually_gt_atTop 0).mono fun T hT => ?_)
    exact div_le_div_of_nonneg_right (hM T hT).le hT.le
  have h4 : R ≤ ω j := by
    refine ge_of_tendsto (h.2 j) ((eventually_gt_atTop 0).mono fun T hT => ?_)
    rw [le_div_iff₀ hT]
    exact (hj T hT).le
  linarith

end Action

set_option linter.unusedVariables false in
/-- The weak-chimera predicate and its symmetry properties for a transitive permutation group
of a positive number of oscillators. The continuous equivariant vector field and equivariant
flow satisfy `żₖ = zₖ Fₖ(z)`; flow equivariance records the symmetry of the well-defined dynamics
provided by the source's smooth vector field.

A weak chimera is compact, connected (including nonempty), chain-recurrent and invariant.
Its frequency isotropy is constrained only at points where the angular frequency vector exists:
for every such vector, the stabilizer is strictly between the identity subgroup and the whole
group. This plays the role of the source's convention of evaluating averages at quasi-regular
points (Bick 2017, Section 2.3). Convergence at every point is not
required. Continuity of `F` supplies continuous observables on the compact invariant set.

For a compact invariant set carrying a unique ergodic invariant probability measure, the
instantaneous and setwise symmetries satisfy
`⊥ ≤ T(A) ≤ Σ(A) ≤ Γ_{Ω(A)} ≤ ⊤`, where `Ω(A) = ∫_A Im F dμ`. Probability normalization makes
the source's finite invariant measure convention explicit; ergodicity is for the whole flow.
Every group translate of a weak chimera is a weak chimera. Along a trajectory with an existing
frequency vector, an upper bound `M > 0` on one coordinate's accumulated winding and a lower
bound `R T`, `R > 0`, on a distinct coordinate's winding, for every `T > 0`, force its frequency
stabilizer to be proper. The winding bounds are imposed only at positive times.

Source: C. Bick, "Isotropy of Angular Frequencies and Weak Chimeras with Broken Symmetry",
Journal of Nonlinear Science (2017), Section 3, Equations (11)–(15), Definitions 2–3,
Propositions 2–3, https://doi.org/10.1007/s00332-016-9345-2. -/
public def weakChimera (n : ℕ) (hn : 0 < n) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hTransitive : ∀ i j : Fin n, ∃ γ : Γ, (γ : Equiv.Perm (Fin n)) i = j)
    (F : OscillatorState n → Fin n → ℂ) (hContinuous : Continuous F)
    (ϕ : Flow ℝ (OscillatorState n))
    (hEquivariant : ∀ (γ : Γ) (z : OscillatorState n),
      F (z ∘ (γ : Equiv.Perm (Fin n)).symm) =
        F z ∘ (γ : Equiv.Perm (Fin n)).symm)
    (hFlowEquivariant : ∀ (γ : Γ) (t : ℝ) (z : OscillatorState n),
      ϕ t (z ∘ (γ : Equiv.Perm (Fin n)).symm) =
        (ϕ t z) ∘ (γ : Equiv.Perm (Fin n)).symm)
    (hDynamics : ∀ (z : OscillatorState n) (k : Fin n) (t : ℝ),
      HasDerivAt (fun s : ℝ => (ϕ s z k : ℂ))
        ((ϕ t z k : ℂ) * F (ϕ t z) k) t) :
    letI : MulAction Γ (OscillatorState n) := arrowAction
    letI : MulAction Γ (Fin n → ℝ) := arrowAction
    {P : Set (OscillatorState n) → Prop //
      (∀ A, P A ↔
        IsCompact A ∧ IsConnected A ∧ IsChainRecurrent ϕ A ∧ IsInvariant ϕ A ∧
          ∀ z ∈ A, ∀ ω : Fin n → ℝ, HasAngularFrequency F ϕ z ω →
            ⊥ < MulAction.stabilizer Γ ω ∧ MulAction.stabilizer Γ ω < ⊤) ∧
      (∀ (A : Set (OscillatorState n)) (μ : Measure (OscillatorState n)),
        IsCompact A → IsInvariant ϕ A → IsUniqueErgodicInvariantProbabilityOn ϕ A μ →
          ⊥ ≤ instantaneousSymmetry Γ A ∧
          instantaneousSymmetry Γ A ≤ setwiseSymmetry Γ A ∧
          setwiseSymmetry Γ A ≤ MulAction.stabilizer Γ (averageFrequency F A μ) ∧
          MulAction.stabilizer Γ (averageFrequency F A μ) ≤ ⊤) ∧
      (∀ (A : Set (OscillatorState n)) (γ : Γ), P A → P (γ • A)) ∧
      (∀ (z : OscillatorState n) (ω : Fin n → ℝ) (j ℓ : Fin n) (M R : ℝ),
        HasAngularFrequency F ϕ z ω → j ≠ ℓ → 0 < M → 0 < R →
        (∀ T : ℝ, 0 < T → (∫ t in (0 : ℝ)..T, (F (ϕ t z) ℓ).im) < M) →
        (∀ T : ℝ, 0 < T → R * T < (∫ t in (0 : ℝ)..T, (F (ϕ t z) j).im)) →
          MulAction.stabilizer Γ ω ≠ ⊤)} :=
  letI : MulAction Γ (OscillatorState n) := arrowAction
  letI : MulAction Γ (Fin n → ℝ) := arrowAction
  ⟨fun A => IsCompact A ∧ IsConnected A ∧ IsChainRecurrent ϕ A ∧ IsInvariant ϕ A ∧
      ∀ z ∈ A, ∀ ω : Fin n → ℝ, HasAngularFrequency F ϕ z ω →
        ⊥ < MulAction.stabilizer Γ ω ∧ MulAction.stabilizer Γ ω < ⊤,
    fun _ => Iff.rfl,
    fun A μ _ _ hμ => ⟨bot_le, fun γ hγ => by
        rw [instantaneousSymmetry, mem_fixingSubgroup_iff] at hγ
        change γ • A = A
        exact (Set.image_congr hγ).trans (Set.image_id' A),
      by exact setwise_le_stabilizer hEquivariant hFlowEquivariant hμ, le_top⟩,
    fun A γ ⟨hc, hco, hch, hi, hω⟩ => ⟨by exact hc.image (continuous_perm γ),
      by exact hco.image _ (continuous_perm γ).continuousOn,
      by exact isChainRecurrent_perm hFlowEquivariant γ hch,
      fun t => by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨ϕ t z, hi t hz, (hFlowEquivariant γ t z).symm⟩,
      by
        rintro _ ⟨z, hz, rfl⟩ ω h
        have h1 := frequency_perm hEquivariant hFlowEquivariant γ⁻¹ h
        simp only [inv_smul_smul] at h1
        have h2 := (isotropy_perm γ _).2 (hω z hz _ h1)
        rwa [smul_inv_smul] at h2⟩,
    fun _ _ _ _ _ _ h _ _ hR hM hj => by
      exact stabilizer_ne_top hTransitive h hR hM hj⟩

section Weak

variable {n : ℕ} {hn : 0 < n} {Γ : Subgroup (Equiv.Perm (Fin n))}
  {hTransitive : ∀ i j : Fin n, ∃ γ : Γ, (γ : Equiv.Perm (Fin n)) i = j}
  {F : OscillatorState n → Fin n → ℂ} {hContinuous : Continuous F}
  {ϕ : Flow ℝ (OscillatorState n)}
  {hEquivariant : ∀ (γ : Γ) (z : OscillatorState n),
    F (z ∘ (γ : Equiv.Perm (Fin n)).symm) = F z ∘ (γ : Equiv.Perm (Fin n)).symm}
  {hFlowEquivariant : ∀ (γ : Γ) (t : ℝ) (z : OscillatorState n),
    ϕ t (z ∘ (γ : Equiv.Perm (Fin n)).symm) = (ϕ t z) ∘ (γ : Equiv.Perm (Fin n)).symm}
  {hDynamics : ∀ (z : OscillatorState n) (k : Fin n) (t : ℝ),
    HasDerivAt (fun s : ℝ => (ϕ s z k : ℂ)) ((ϕ t z k : ℂ) * F (ϕ t z) k) t}
  {A : Set (OscillatorState n)} {z : OscillatorState n} {ω : Fin n → ℝ}

-- Two equal and two different angular frequencies at a point of a weak chimera with an angular
-- frequency vector.
theorem exists_eq_and_exists_ne_of_weakChimera
    (hA : (weakChimera n hn Γ hTransitive F hContinuous ϕ hEquivariant hFlowEquivariant
      hDynamics).val A) (hz : z ∈ A) (hω : HasAngularFrequency F ϕ z ω) :
    (∃ i j, i ≠ j ∧ ω i = ω j) ∧ ∃ i j, ω i ≠ ω j := by
  let : MulAction Γ (Fin n → ℝ) := arrowAction
  obtain ⟨h1, h2⟩ := hA.2.2.2.2 z hz ω hω
  constructor
  · obtain ⟨γ, hγ, hne⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left h1.ne'
    obtain ⟨k, hk⟩ : ∃ k, (γ : Equiv.Perm (Fin n)).symm k ≠ k := by
      by_contra! hcon
      exact hne (Subtype.ext (Equiv.ext fun k =>
        (Equiv.symm_apply_eq _).1 (hcon k) |>.symm))
    exact ⟨_, k, hk, congrFun hγ k⟩
  · by_contra! hcon
    refine h2.ne ((Subgroup.eq_top_iff' _).2 fun γ => ?_)
    rw [MulAction.mem_stabilizer_iff]
    exact funext fun k => hcon _ _

-- The number of oscillators of a weak chimera with an angular frequency vector at some point.
theorem three_le_of_weakChimera
    (hA : (weakChimera n hn Γ hTransitive F hContinuous ϕ hEquivariant hFlowEquivariant
      hDynamics).val A) (hz : z ∈ A) (hω : HasAngularFrequency F ϕ z ω) : 3 ≤ n := by
  obtain ⟨⟨i, j, hij, h⟩, k, l, hkl⟩ := exists_eq_and_exists_ne_of_weakChimera hA hz hω
  by_contra! hn3
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  have h1 (m : Fin n) : m = i ∨ m = j := by
    have hm := m.isLt
    simp only [Fin.ext_iff, ne_eq] at hij ⊢
    omega
  rcases h1 k with rfl | rfl <;> rcases h1 l with rfl | rfl <;> simp_all

end Weak

end WantedExt.Biology.WeakChimerasWanted
