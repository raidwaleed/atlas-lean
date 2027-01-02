/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import MathlibExt.Dynamics.Ergodic.BernoulliEntropy

/-!
# The adding map on an infinite stream of digits

The least significant digit has index zero. The finite quotients are cyclic rotations.
We use the same prefix encoding for the invariant law and the finite Fourier subspaces.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace MathlibExt

variable {b : ℕ}

/-- The integer represented by the first $n$ digits in base $b$, least significant first.
Its value is $\sum_{i<n}x_i b^i$, in the interval $[0,b^n)$. -/
def digitPrefix (n : ℕ) (x : ℕ → Fin b) : Fin (b ^ n) :=
  finFunctionFinEquiv fun i : Fin n => x i

/-- Add one from digit zero upwards. A digit receives a carry exactly when all lower digits
are maximal. A maximal digit receiving a carry becomes zero, including on the all-maximal input.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (2026–27, E.12, p. 65)][paulin2026ergodic] (not read; unverified), for the
digit convention. -/
@[expose] def digitAddOne (x : ℕ → Fin b) (i : ℕ) : Fin b :=
  if ∀ j : Fin i, (x j).val + 1 = b then
    if h : (x i).val + 1 < b then ⟨(x i).val + 1, h⟩ else ⟨0, (x i).pos⟩
  else x i

private lemma prefix_sum (x : ℕ → Fin b) (n : ℕ) :
    (digitPrefix n x).val = ∑ i ∈ Finset.range n, (x i).val * b ^ i := by
  rw [digitPrefix, finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]

private lemma prefix_succ (x : ℕ → Fin b) (n : ℕ) :
    (digitPrefix (n + 1) x).val = (digitPrefix n x).val + (x n).val * b ^ n := by
  rw [prefix_sum, prefix_sum, Finset.sum_range_succ]

private lemma continuous_digits (n : ℕ) :
    Continuous (fun x : ℕ → Fin b => fun i : Fin n => x i) :=
  continuous_pi fun i => continuous_apply i.val

private lemma continuous_prefix (n : ℕ) : Continuous (digitPrefix (b := b) n) :=
  (continuous_of_discreteTopology (f := @finFunctionFinEquiv b n)).comp (continuous_digits n)

private lemma continuous_add : Continuous (digitAddOne (b := b)) := by
  refine continuous_pi fun i => ?_
  let step (p : (Fin i → Fin b) × Fin b) : Fin b :=
    if ∀ j, (p.1 j).val + 1 = b then
      if h : p.2.val + 1 < b then ⟨p.2.val + 1, h⟩ else ⟨0, p.2.pos⟩
    else p.2
  exact (continuous_of_discreteTopology (f := step)).comp
    ((continuous_digits i).prodMk (continuous_apply i))

private lemma carry_balance (x : ℕ → Fin b) (n : ℕ) :
    (digitPrefix n (digitAddOne x)).val +
      (if ∀ j : Fin n, (x j).val + 1 = b then b ^ n else 0) = (digitPrefix n x).val + 1 := by
  induction n with
  | zero => simp [prefix_sum]
  | succ n ih =>
    rw [prefix_succ, prefix_succ]
    simp only [Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last]
    by_cases hc : ∀ j : Fin n, (x j).val + 1 = b
    · rw [ite_eq_left hc] at ih
      by_cases hd : (x n).val + 1 < b
      · simp [digitAddOne, hc, hd, hd.ne, add_mul]
        omega
      · have he : (x n).val + 1 = b := by omega
        have hm := congrArg (· * b ^ n) he
        rw [add_mul, one_mul] at hm
        simp [digitAddOne, hc, he, pow_succ']
        omega
    · simp [digitAddOne, hc] at ih ⊢
      omega

private lemma prefix_add (x : ℕ → Fin b) (n : ℕ) :
    Nat.ModEq (b ^ n) (digitPrefix n (digitAddOne x)).val ((digitPrefix n x).val + 1) := by
  rw [← carry_balance x n]
  split
  · exact Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)
  · rw [add_zero]

/-- **Adding one on digit prefixes.** In base $b\ge 2$, the adding map is continuous in the
product topology, the empty prefix has value zero, and adding one increases every prefix sum
$N_n=\sum_{i<n}x_i b^i$ by one modulo $b^n$. The base restriction specifies the digit convention;
the carry identity and continuity themselves also hold for a one-symbol alphabet. Derived here.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (2026–27, E.12, p. 65)][paulin2026ergodic] (not read; unverified), for the
digit convention. -/
theorem continuous_carry_add_prefix (b : ℕ) (_hb : 2 ≤ b) :
    Continuous (digitAddOne (b := b)) ∧
    (∀ x : ℕ → Fin b, (digitPrefix 0 x).val = 0) ∧
    (∀ (x : ℕ → Fin b) (n : ℕ), (digitPrefix n x).val =
      ∑ i ∈ Finset.range n, (x i).val * b ^ i) ∧
    ∀ (x : ℕ → Fin b) (n : ℕ), Nat.ModEq (b ^ n) (digitPrefix n (digitAddOne x)).val
      ((digitPrefix n x).val + 1) :=
  ⟨continuous_add, fun x => by simp [prefix_sum], prefix_sum, prefix_add⟩

private lemma prefix_mod {n l : ℕ} (hn : n ≤ l) (x : ℕ → Fin b) :
    Nat.ModEq (b ^ n) (digitPrefix l x).val (digitPrefix n x).val := by
  induction l, hn using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ k hk ih =>
    rw [prefix_succ]
    refine Nat.ModEq.trans ?_ ih
    exact (Nat.ModEq.of_dvd (pow_dvd_pow b hk)
      (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl _))).symm

/-- At depth $n$, the signed numerator $m$ gives the character
$\exp(2\pi i m N_n(x)/b^n)$, where $N_n$ is the value of the first $n$ digits. -/
noncomputable def digitCharacter (m : ℤ) (n : ℕ) (x : ℕ → Fin b) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * m * (digitPrefix n x).val / (b : ℂ) ^ n)

private noncomputable def phase (b n : ℕ) (m : ℤ) : Circle :=
  Circle.exp (2 * Real.pi * ((m : ℝ) / (b : ℝ) ^ n))

private lemma character_pow (m : ℤ) (n : ℕ) (x : ℕ → Fin b) :
    digitCharacter m n x = ((phase b n m ^ (digitPrefix n x).val : Circle) : ℂ) := by
  rw [digitCharacter, phase, ← Circle.exp_nsmul, nsmul_eq_mul, Circle.coe_exp]
  push_cast
  congr 1
  ring

private lemma phase_eq {m k : ℤ} {n l : ℕ}
    (h : ∃ a : ℤ, (m : ℝ) / (b : ℝ) ^ n - (k : ℝ) / (b : ℝ) ^ l = a) :
    phase b n m = phase b l k := by
  obtain ⟨a, ha⟩ := h
  apply Circle.exp_eq_exp.mpr
  refine ⟨a, ?_⟩
  rw [← ha]
  ring

private lemma phase_zmod [NeZero b] (m : ℤ) (n : ℕ) :
    phase b n m = ZMod.toCircle (m : ZMod (b ^ n)) := by
  apply Circle.ext
  rw [phase, Circle.coe_exp, ZMod.toCircle_intCast]
  push_cast
  congr 1
  ring

private lemma root_zmod {d : ℕ} [NeZero d] (a : ZMod d) : ZMod.toCircle a ^ d = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

private lemma phase_root [NeZero b] (m : ℤ) (n : ℕ) : (phase b n m) ^ (b ^ n) = 1 := by
  rw [phase_zmod]
  exact root_zmod _

private lemma character_at_longer [NeZero b] (m : ℤ) {n l : ℕ} (hn : n ≤ l) (x : ℕ → Fin b) :
    digitCharacter m n x = ((phase b n m ^ (digitPrefix l x).val : Circle) : ℂ) := by
  rw [character_pow, pow_eq_pow_of_modEq (prefix_mod hn x) (phase_root m n)]

/-- **Eigenfunctions indexed by fractions modulo one.** For an integer base $b\ge 2$, the
character for a signed numerator $m$ and denominator $b^n$ is unchanged if the fraction is
changed by an integer, even across different prefix lengths. Adding one multiplies it pointwise
by $\exp(2\pi i m/b^n)$. Both properties are derived here.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (2026–27, E.12, p. 65)][paulin2026ergodic] (not read; unverified), for the
digit convention. -/
theorem prefix_character_add_one (b : ℕ) (hb : 2 ≤ b) :
    (∀ (m k : ℤ) (n l : ℕ), (∃ a : ℤ, (m : ℝ) / (b : ℝ) ^ n - (k : ℝ) / (b : ℝ) ^ l = a) →
      digitCharacter (b := b) m n = digitCharacter k l) ∧
    ∀ (m : ℤ) (n : ℕ) (x : ℕ → Fin b), digitCharacter m n (digitAddOne x) =
      Complex.exp (2 * Real.pi * Complex.I * m / (b : ℂ) ^ n) * digitCharacter m n x := by
  have : NeZero b := ⟨by omega⟩
  constructor
  · intro m k n l h
    funext x
    rw [character_at_longer m (le_max_left n l), character_at_longer k (le_max_right n l),
      phase_eq h]
  · intro m n x
    have he : (phase b n m : ℂ) = Complex.exp (2 * Real.pi * Complex.I * m / (b : ℂ) ^ n) := by
      rw [phase_zmod, ZMod.toCircle_intCast, Nat.cast_pow]
    rw [character_pow, character_pow, pow_eq_pow_of_modEq (prefix_add x n) (phase_root m n),
      pow_succ', Circle.coe_mul, he]

private lemma cylinder_prefix {s : Set (ℕ → Fin b)}
    (hs : s ∈ measurableCylinders (fun _ : ℕ => Fin b)) :
    ∃ (n : ℕ) (A : Set (Fin (b ^ n))), s = digitPrefix n ⁻¹' A := by
  obtain ⟨I, S, -, rfl⟩ := (mem_measurableCylinders _).mp hs
  let n := I.sup id + 1
  let j (i : I) : Fin n := ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  refine ⟨n, {a | (fun i : I => finFunctionFinEquiv.symm a (j i)) ∈ S}, ?_⟩
  ext x
  rw [mem_cylinder]
  simp only [mem_preimage, mem_ofPred_eq, digitPrefix, Equiv.symm_apply_apply]
  rfl

/-- Independent uniform digits in base $b$: the product of the uniform measures on
$\{0,\ldots,b-1\}$. This is a probability measure for $b>0$. -/
noncomputable abbrev digitLaw (b : ℕ) : Measure (ℕ → Fin b) :=
  Measure.infinitePi fun _ : ℕ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin b))

private lemma prefix_mass [NeZero b] (n : ℕ) (a : Fin (b ^ n)) :
    (digitLaw b).real (digitPrefix n ⁻¹' {a}) = ((b : ℝ) ^ n)⁻¹ := by
  let w : Fin n → Fin b := finFunctionFinEquiv.symm a
  have he : digitPrefix n ⁻¹' {a} = {x : ℕ → Fin b | ∀ i : Fin n, x i = w i} := by
    ext x
    change finFunctionFinEquiv (fun i : Fin n => x i) = a ↔ _
    rw [← Equiv.eq_symm_apply, funext_iff]
    rfl
  rw [measureReal_def, he, digitLaw,
    Dynamics.Ergodic.BernoulliEntropy.infinitePi_cylinder_word]
  simp [ProbabilityTheory.uniformOn_univ, ENNReal.toReal_pow, inv_pow]

private lemma prefix_ext {μ ν : Measure (ℕ → Fin b)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ n (a : Fin (b ^ n)),
      μ.real (digitPrefix n ⁻¹' {a}) = ν.real (digitPrefix n ⁻¹' {a})) : μ = ν := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (by simp)
  intro s hs
  obtain ⟨n, A, rfl⟩ := cylinder_prefix hs
  have hp : Measurable (digitPrefix (b := b) n) := (continuous_prefix n).measurable
  have : IsProbabilityMeasure (μ.map (digitPrefix n)) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map (digitPrefix n)) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have he : μ.map (digitPrefix n) = ν.map (digitPrefix n) := by
    apply ext_iff_measureReal_singleton.mpr
    intro a
    simpa only [measureReal_def, Measure.map_apply hp (measurableSet_singleton a)] using h n a
  rw [← Measure.map_apply hp (MeasurableSet.of_discrete : MeasurableSet A), he,
    Measure.map_apply hp MeasurableSet.of_discrete]

open scoped Fin.CommRing in
private lemma prefix_rotate [NeZero b] (x : ℕ → Fin b) (n : ℕ) :
    digitPrefix n (digitAddOne x) = digitPrefix n x + 1 := by
  have h := prefix_add x n
  rw [← Fin.cast_val_eq_self (digitPrefix n x), ← Nat.cast_succ]
  apply Fin.ext
  rw [Fin.val_natCast, ← show (digitPrefix n (digitAddOne x)).val % b ^ n = _ from
    Nat.mod_eq_of_lt (digitPrefix n (digitAddOne x)).isLt]
  exact h

private lemma preimage_succ [NeZero b] (n : ℕ) (a : Fin (b ^ n)) :
    digitAddOne ⁻¹' (digitPrefix n ⁻¹' {a + 1}) = digitPrefix n ⁻¹' {a} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff, prefix_rotate, add_left_inj]

open scoped Fin.CommRing in
private lemma invariant_masses [NeZero b] {ν : Measure (ℕ → Fin b)} [IsProbabilityMeasure ν]
    (h : MeasurePreserving digitAddOne ν ν) (n : ℕ) (a : Fin (b ^ n)) :
    ν.real (digitPrefix n ⁻¹' {a}) = ((b : ℝ) ^ n)⁻¹ := by
  let w (i : Fin (b ^ n)) := ν.real (digitPrefix n ⁻¹' {i})
  have hm (i : Fin (b ^ n)) : MeasurableSet (digitPrefix n ⁻¹' {i}) :=
    (continuous_prefix n).measurable (measurableSet_singleton i)
  have hs (i : Fin (b ^ n)) : w (i + 1) = w i := by
    unfold w
    rw [← h.measureReal_preimage (hm (i + 1)).nullMeasurableSet, preimage_succ]
  have hn (k : ℕ) : w (k : Fin (b ^ n)) = w 0 := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ, hs, ih]
  have hw (i : Fin (b ^ n)) : w i = w 0 := by simpa using hn i.val
  have ht : ∑ i, w i = 1 := by
    unfold w
    rw [sum_measureReal_preimage_singleton Finset.univ (fun i _ => hm i)]
    simp [measureReal_def]
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow] at ht
  change w a = _
  rw [hw]
  exact eq_inv_of_mul_eq_one_right ht

private lemma uniform_invariant [NeZero b] :
    MeasurePreserving digitAddOne (digitLaw b) (digitLaw b) := by
  have ht : Measurable (digitAddOne (b := b)) := continuous_add.measurable
  have : IsProbabilityMeasure ((digitLaw b).map digitAddOne) :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  refine ⟨ht, prefix_ext fun n a => ?_⟩
  have hm : MeasurableSet (digitPrefix n ⁻¹' {a}) :=
    (continuous_prefix n).measurable (measurableSet_singleton a)
  have hp : digitAddOne ⁻¹' (digitPrefix n ⁻¹' {a}) = digitPrefix n ⁻¹' {a - 1} := by
    have h := preimage_succ n (a - 1)
    rw [show a - 1 + 1 = a from sub_add_cancel a 1] at h
    exact h
  rw [measureReal_def, Measure.map_apply ht hm, hp, ← measureReal_def, prefix_mass, prefix_mass]

/-- **Invariant probability of the adding map.** For $b\ge 2$ the uniform product law is a
probability. A Borel probability is preserved by adding one if and only if it is this product,
equivalently if and only if each prefix value $0\le a<b^n$ has mass $b^{-n}$ for every
$n\ge 0$, including the empty prefix. Derived here.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (2026–27, E.12, p. 65)][paulin2026ergodic] (not read; unverified), for the
digit convention. -/
theorem measurePreserving_iff_uniform_prefixes (b : ℕ) (hb : 2 ≤ b) :
    IsProbabilityMeasure (digitLaw b) ∧ ∀ ν : Measure (ℕ → Fin b), IsProbabilityMeasure ν →
      (MeasurePreserving digitAddOne ν ν ↔ ν = digitLaw b) ∧
      (MeasurePreserving digitAddOne ν ν ↔ ∀ n (a : Fin (b ^ n)),
        ν.real {x | digitPrefix n x = a} = ((b : ℝ) ^ n)⁻¹) := by
  have : NeZero b := ⟨by omega⟩
  refine ⟨inferInstance, fun ν hν => ?_⟩
  have he (hm : ∀ n (a : Fin (b ^ n)), ν.real (digitPrefix n ⁻¹' {a}) = ((b : ℝ) ^ n)⁻¹) :
      ν = digitLaw b := prefix_ext fun n a => (hm n a).trans (prefix_mass n a).symm
  have hi : MeasurePreserving digitAddOne ν ν ↔ ν = digitLaw b :=
    ⟨fun h => he (invariant_masses h), fun h => h.symm ▸ uniform_invariant⟩
  exact ⟨hi, fun h => invariant_masses h, fun hm => hi.mpr (he hm)⟩

private lemma dense_of_prefixes {μ : Measure (ℕ → Fin b)} [IsFiniteMeasure μ]
    (V : Submodule ℂ (Lp ℂ 2 μ))
    (hV : ∀ n (g : Fin (b ^ n) → ℂ) (f : Lp ℂ 2 μ),
      (∀ᵐ x ∂μ, f x = g (digitPrefix n x)) → f ∈ V) :
    Dense (V : Set (Lp ℂ 2 μ)) := by
  suffices h : Vᗮ = ⊥ by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      ← V.orthogonal_orthogonal_eq_closure, h, Submodule.bot_orthogonal_eq_top]
  refine eq_bot_iff.mpr fun f hf => ?_
  change f = 0
  have hi : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hc (s : Set (ℕ → Fin b)) (hs : s ∈ measurableCylinders (fun _ : ℕ => Fin b)) :
      ∫ x in s, f x ∂μ = 0 := by
    have hm := MeasurableSet.of_mem_measurableCylinders hs
    rw [← L2.inner_indicatorConstLp_one hm (measure_ne_top μ s)]
    apply Submodule.inner_right_of_mem_orthogonal _ hf
    obtain ⟨n, A, he⟩ := cylinder_prefix hs
    apply hV n (A.indicator fun _ => 1)
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hm) (hμs := measure_ne_top μ s)
      (c := (1 : ℂ))] with x hx
    rw [hx, he]
    by_cases h : digitPrefix n x ∈ A <;> simp [h]
  have hu : ∫ x, f x ∂μ = 0 := by
    simpa only [setIntegral_univ] using hc univ (univ_mem_measurableCylinders _)
  apply Lp.ext
  refine Filter.EventuallyEq.trans (hi.ae_eq_zero_of_forall_setIntegral_eq_zero ?_)
    (Lp.coeFn_zero ℂ 2 μ).symm
  intro s hs _
  refine MeasurableSpace.induction_on_inter (C := fun t _ => ∫ x in t, f x ∂μ = 0)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    setIntegral_empty hc ?_ ?_ s hs
  · intro t ht ih
    rw [setIntegral_compl ht hi, hu, ih, sub_zero]
  · intro A hd hm ih
    rw [integral_iUnion hm hd hi.integrableOn]
    simp [ih]

/-- Frequency classes $\mathbb Z[1/b]/\mathbb Z$, represented once each by their complex phases:
a point of the circle lies in the family exactly when some $b^n$-th power is one. -/
abbrev DigitFrequency (b : ℕ) := {z : Circle // ∃ n : ℕ, z ^ (b ^ n) = 1}

private noncomputable def levelFreq [NeZero b] (n : ℕ) (a : ZMod (b ^ n)) : DigitFrequency b :=
  ⟨ZMod.toCircle a, n, root_zmod a⟩

private lemma level_range [NeZero b] (n : ℕ) :
    range (levelFreq (b := b) n) = {r : DigitFrequency b | r.val ^ (b ^ n) = 1} := by
  ext r
  constructor
  · rintro ⟨a, rfl⟩
    exact root_zmod a
  · intro hr
    let w : rootsOfUnity (b ^ n) Circle := ⟨toUnits r.val, (mem_rootsOfUnity' ..).mpr hr⟩
    obtain ⟨a, ha⟩ := (bijective_rootsOfUnityAddChar (b ^ n)).surjective w
    exact ⟨a, Subtype.ext (congrArg (fun u : rootsOfUnity (b ^ n) Circle => (u.val : Circle)) ha)⟩

private lemma power_consistent (r : DigitFrequency b) {n k : ℕ}
    (hn : r.val ^ (b ^ n) = 1) (hk : r.val ^ (b ^ k) = 1) (x : ℕ → Fin b) :
    r.val ^ (digitPrefix n x).val = r.val ^ (digitPrefix k x).val := by
  rcases le_total n k with h | h
  · exact (pow_eq_pow_of_modEq (prefix_mod h x) hn).symm
  · exact pow_eq_pow_of_modEq (prefix_mod h x) hk

private noncomputable def prefixMap (μ : Measure (ℕ → Fin b)) [IsFiniteMeasure μ] (n : ℕ) :
    (Fin (b ^ n) → ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
  let C : (Fin (b ^ n) → ℂ) →ₗ[ℂ] C(ℕ → Fin b, ℂ) :=
    { toFun := fun g =>
        ⟨g ∘ digitPrefix n, continuous_of_discreteTopology.comp (continuous_prefix n)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp C

private lemma prefixMap_spec (μ : Measure (ℕ → Fin b)) [IsFiniteMeasure μ] (n : ℕ)
    (g : Fin (b ^ n) → ℂ) : ∀ᵐ x ∂μ, prefixMap μ n g x = g (digitPrefix n x) :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
    ⟨g ∘ digitPrefix n, continuous_of_discreteTopology.comp (continuous_prefix n)⟩

private lemma in_prefix_range {μ : Measure (ℕ → Fin b)} [IsFiniteMeasure μ] (n : ℕ)
    (f : Lp ℂ 2 μ) : f ∈ (prefixMap μ n).range ↔
      ∃ g : Fin (b ^ n) → ℂ, ∀ᵐ x ∂μ, f x = g (digitPrefix n x) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, prefixMap_spec μ n g⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, Lp.ext ?_⟩
    filter_upwards [prefixMap_spec μ n g, hg] with x hx hfx
    exact hx.trans hfx.symm

private lemma characters_orthonormal {μ : Measure (ℕ → Fin b)} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving digitAddOne μ μ) (χ : DigitFrequency b → Lp ℂ 2 μ)
    (hχ : ∀ r : DigitFrequency b, ∀ n : ℕ, r.val ^ (b ^ n) = 1 →
      ∀ᵐ x ∂μ, χ r x = ((r.val ^ (digitPrefix n x).val : Circle) : ℂ)) :
    Orthonormal ℂ χ := by
  let U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ _ hT
  have he (r : DigitFrequency b) : U (χ r) = (r.val : ℂ) • χ r := by
    obtain ⟨n, hn⟩ := r.property
    have hr := hχ r n hn
    have ht : (χ r : (ℕ → Fin b) → ℂ) =ᵐ[μ]
        fun x => ((r.val ^ (digitPrefix n x).val : Circle) : ℂ) := hr
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (χ r) hT,
      hT.quasiMeasurePreserving.ae_eq_comp ht, Lp.coeFn_smul (r.val : ℂ) (χ r), hr]
      with x hx htx hs hcx
    change (Lp.compMeasurePreserving _ hT (χ r)) x = _
    rw [hx, htx, hs]
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hcx,
      pow_eq_pow_of_modEq (prefix_add x n) hn, pow_succ', Circle.coe_mul]
  constructor
  · intro r
    obtain ⟨n, hn⟩ := r.property
    have hm : (fun x => ‖χ r x‖) =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [hχ r n hn] with x hx
      rw [hx, Circle.norm_coe]
    rw [Lp.norm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable _), eLpNorm_congr_ae hm,
      eLpNorm_const' _ (by norm_num) (by simp)]
    simp
  · intro r s hrs
    have h := U.inner_map_map (χ r) (χ s)
    rw [he, he, inner_smul_left, inner_smul_right, ← mul_assoc, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul] at h
    by_contra hn
    have eq : ((r.val⁻¹ * s.val : Circle) : ℂ) = 1 :=
      mul_right_cancel₀ hn (h.trans (one_mul _).symm)
    exact hrs (Subtype.ext (inv_mul_eq_one.mp (Circle.coe_eq_one.mp eq)))

private lemma level_span [NeZero b] {μ : Measure (ℕ → Fin b)} [IsFiniteMeasure μ]
    (χ : DigitFrequency b → Lp ℂ 2 μ) (ho : Orthonormal ℂ χ)
    (hχ : ∀ r : DigitFrequency b, ∀ n : ℕ, r.val ^ (b ^ n) = 1 →
      ∀ᵐ x ∂μ, χ r x = ((r.val ^ (digitPrefix n x).val : Circle) : ℂ)) (n : ℕ) :
    Submodule.span ℂ (χ '' {r : DigitFrequency b | r.val ^ (b ^ n) = 1}) =
      (prefixMap μ n).range := by
  have hi : Function.Injective (levelFreq (b := b) n) := fun _ _ h =>
    ZMod.injective_toCircle (congrArg Subtype.val h)
  have hi' := (ho.comp _ hi).linearIndependent
  have hle : Submodule.span ℂ (χ '' {r : DigitFrequency b | r.val ^ (b ^ n) = 1}) ≤
      (prefixMap μ n).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    exact (in_prefix_range _ _).mpr ⟨fun a => ((r.val ^ a.val : Circle) : ℂ), hχ r n hr⟩
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [← level_range, ← Set.range_comp, finrank_span_eq_card hi', ZMod.card]
  simpa only [Module.finrank_pi, Fintype.card_fin] using (prefixMap μ n).finrank_range_le

/-- **Fourier bases of digit prefixes and their limit.** Let $b\ge 2$ and use the uniform product
probability on the base-$b$ digit streams. The phases $r$ killed by some $b^n$ index a single
orthonormal family with dense complex span in $L^2$. At every level $n$, the phases killed by
$b^n$ are precisely those of the fractions $m/b^n$ for signed integers $m$. For each such
presentation, the corresponding vector is represented by $\exp(2\pi i m N_n(x)/b^n)$.
The $b^n$ level-$n$ vectors span exactly the classes represented by functions of the first $n$
digits, equivalently functions of their prefix value. This includes $n=0$. Derived here.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (2026–27, E.12, p. 65)][paulin2026ergodic] (not read; unverified), for the
digit convention. -/
theorem orthonormal_prefix_characters_dense (b : ℕ) (hb : 2 ≤ b) :
    ∃ χ : DigitFrequency b → Lp ℂ 2 (digitLaw b),
      (∀ (r : DigitFrequency b) (n : ℕ), r.val ^ (b ^ n) = 1 ↔
        ∃ m : ℤ, r.val = Circle.exp (2 * Real.pi * ((m : ℝ) / (b : ℝ) ^ n))) ∧
      (∀ (r : DigitFrequency b) (n : ℕ) (m : ℤ),
        r.val = Circle.exp (2 * Real.pi * ((m : ℝ) / (b : ℝ) ^ n)) →
        ∀ᵐ x ∂digitLaw b, χ r x = digitCharacter m n x) ∧
      Orthonormal ℂ χ ∧ Dense (Submodule.span ℂ (range χ) : Set (Lp ℂ 2 (digitLaw b))) ∧
      ∀ n : ℕ, let S := {r : DigitFrequency b | r.val ^ (b ^ n) = 1}
        S.ncard = b ^ n ∧
        (Submodule.span ℂ (χ '' S) : Set (Lp ℂ 2 (digitLaw b))) =
          {f | ∃ g : Fin (b ^ n) → ℂ, ∀ᵐ x ∂digitLaw b, f x = g (digitPrefix n x)} := by
  have : NeZero b := ⟨by omega⟩
  let k (r : DigitFrequency b) := r.property.choose
  let χ (r : DigitFrequency b) :=
    prefixMap (digitLaw b) (k r) (fun i => ((r.val ^ i.val : Circle) : ℂ))
  have hχ (r : DigitFrequency b) (n : ℕ) (hn : r.val ^ (b ^ n) = 1) :
      ∀ᵐ x ∂digitLaw b, χ r x = ((r.val ^ (digitPrefix n x).val : Circle) : ℂ) := by
    filter_upwards [prefixMap_spec (digitLaw b) (k r)
      (fun i => ((r.val ^ i.val : Circle) : ℂ))] with x hx
    exact hx.trans (congrArg (fun z : Circle => (z : ℂ))
      (power_consistent r r.property.choose_spec hn x))
  have ho := characters_orthonormal uniform_invariant χ hχ
  have hl := level_span χ ho hχ
  refine ⟨χ, ?_, ?_, ho, ?_, ?_⟩
  · intro r n
    constructor
    · intro hr
      obtain ⟨a, ha⟩ := (show r ∈ range (levelFreq (b := b) n) by rw [level_range]; exact hr)
      refine ⟨a.val, ?_⟩
      change r.val = phase b n a.val
      rw [phase_zmod, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact congrArg Subtype.val ha.symm
    · rintro ⟨m, hm⟩
      rw [hm]
      exact phase_root m n
  · intro r n m hm
    change r.val = phase b n m at hm
    have hr : r.val ^ (b ^ n) = 1 := by rw [hm]; exact phase_root m n
    filter_upwards [hχ r n hr] with x hx
    rw [hx, hm, character_pow]
  · refine dense_of_prefixes _ fun n g f hf => ?_
    have hmem := (in_prefix_range n f).mpr ⟨g, hf⟩
    rw [← hl] at hmem
    exact Submodule.span_mono (image_subset_range χ _) hmem
  · intro n S
    constructor
    · have hi : Function.Injective (levelFreq (b := b) n) := fun _ _ h =>
        ZMod.injective_toCircle (congrArg Subtype.val h)
      unfold S
      rw [← level_range, Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card, ZMod.card]
    · unfold S
      rw [hl]
      exact Set.ext fun f => in_prefix_range n f

end MathlibExt
