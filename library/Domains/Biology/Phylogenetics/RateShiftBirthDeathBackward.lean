/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.RateShiftBirthDeath
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace WantedExt.Biology.RateShiftBirthDeathWanted

open MeasureTheory Set Filter
open scoped unitInterval Topology NNReal ENNReal

/-- Probability of no sampled descendant for a lineage that starts in a fresh regime drawn
from the shift distribution `ν`. -/
noncomputable def Φ {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (f : unitInterval) (t : ℝ) (η : ℝ≥0) : ℝ :=
  ∫ j, E ν birth death η f j t ∂ν

/-- The law of the divergence-age vector of an `n + 1`-tip sample with no shift on its
observed genealogy. This is a subprobability measure; empty samples are excluded. -/
noncomputable def observedLaw {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (i : Regime) (t : ℝ) (n : ℕ) :
    Measure (Fin n → ℝ) :=
  Measure.map (fun u k =>
    ((sampledGenealogy birth death η f i t u).getD (false, [])).2.getD k.val 0)
    ((noiseLaw ν).restrict {u | ∃ h : List ℝ, h.length = n ∧
      sampledGenealogy birth death η f i t u = some (true, h)})

/-- A continuous nonnegative likelihood density of `observedLaw`: the law of the sampled
genealogy on samples with no shift on the observed genealogy. For zero divergence ages
(`n = 0`) this is the probability of a single sampled tip with no shift on its lineage. For
  positive `n`
it is a density with respect to the node ages, rather than the probability of an exact
continuous-time tree. Continuity includes the boundary where a root age equals `t`. -/
def IsLikelihood {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (D : Regime → ℝ → List ℝ → ℝ) : Prop :=
  (∀ i n, ContinuousOn (fun p : ℝ × (Fin n → ℝ) => D i p.1 (List.ofFn p.2))
    {p | 0 ≤ p.1 ∧ ∀ k, p.2 k ∈ Icc 0 p.1}) ∧
  (∀ i n t (x : Fin n → ℝ), 0 ≤ t → (∀ k, x k ∈ Icc 0 t) →
    0 ≤ D i t (List.ofFn x)) ∧
  (∀ i n t, 0 ≤ t → observedLaw ν birth death η f i t n =
    (volume.restrict {x : Fin n → ℝ | ∀ k, x k ∈ Ioo 0 t}).withDensity
      (fun x => ENNReal.ofReal (D i t (List.ofFn x))))

section Helpers

private def heapLeft (v : ℕ) : ℕ :=
  let k := Nat.log 2 (v + 1)
  2 ^ (k + 1) + (v + 1 - 2 ^ k) - 1

private def heapRight (v : ℕ) : ℕ :=
  let k := Nat.log 2 (v + 1)
  3 * 2 ^ k + (v + 1 - 2 ^ k) - 1

private lemma heapLeft_add_one (v : ℕ) :
    heapLeft v + 1 = 2 ^ (Nat.log 2 (v + 1) + 1) + (v + 1 - 2 ^ Nat.log 2 (v + 1)) := by
  have hk : 2 ^ Nat.log 2 (v + 1) ≤ v + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero v)
  have h1 : 1 ≤ 2 ^ (Nat.log 2 (v + 1) + 1) := Nat.one_le_pow _ _ (by omega)
  dsimp [heapLeft]
  omega

private lemma heapRight_add_one (v : ℕ) :
    heapRight v + 1 = 3 * 2 ^ Nat.log 2 (v + 1) + (v + 1 - 2 ^ Nat.log 2 (v + 1)) := by
  have h1 : 1 ≤ 2 ^ Nat.log 2 (v + 1) := Nat.one_le_pow _ _ (by omega)
  dsimp [heapRight]
  omega

private lemma heapLeft_zero : heapLeft 0 = 1 := by simp [heapLeft]
private lemma heapRight_zero : heapRight 0 = 2 := by simp [heapRight]

private lemma heapLeft_left_child (v : ℕ) : heapLeft (2 * v + 1) = 2 * heapLeft v + 1 := by
  have hk : 2 ^ Nat.log 2 (v + 1) ≤ v + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero v)
  have hlt : v + 1 < 2 ^ (Nat.log 2 (v + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (v + 1)
  have hlog : Nat.log 2 (2 * v + 1 + 1) = Nat.log 2 (v + 1) + 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_succ']; omega
    · rw [pow_succ' (n := Nat.log 2 (v + 1) + 1)]; omega
  have h1 : heapLeft (2 * v + 1) + 1 = 2 * (heapLeft v + 1) := by
    rw [heapLeft_add_one, heapLeft_add_one, hlog, show 2 * v + 1 + 1 = 2 * (v + 1) by ring]
    rw [pow_succ' (n := Nat.log 2 (v + 1) + 1), pow_succ' (n := Nat.log 2 (v + 1))]
    omega
  omega

private lemma heapLeft_right_child (v : ℕ) : heapLeft (2 * v + 2) = 2 * heapLeft v + 2 := by
  have hk : 2 ^ Nat.log 2 (v + 1) ≤ v + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero v)
  have hlt : v + 1 < 2 ^ (Nat.log 2 (v + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (v + 1)
  have hlog : Nat.log 2 (2 * v + 2 + 1) = Nat.log 2 (v + 1) + 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_succ']; omega
    · rw [pow_succ' (n := Nat.log 2 (v + 1) + 1)]; omega
  have h1 : heapLeft (2 * v + 2) + 1 = 2 * (heapLeft v + 1) + 1 := by
    rw [heapLeft_add_one, heapLeft_add_one, hlog, show 2 * v + 2 + 1 = 2 * (v + 1) + 1 by ring]
    rw [pow_succ' (n := Nat.log 2 (v + 1) + 1), pow_succ' (n := Nat.log 2 (v + 1))]
    omega
  omega

private lemma heapRight_left_child (v : ℕ) : heapRight (2 * v + 1) = 2 * heapRight v + 1 := by
  have hk : 2 ^ Nat.log 2 (v + 1) ≤ v + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero v)
  have hlt : v + 1 < 2 ^ (Nat.log 2 (v + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (v + 1)
  have hlog : Nat.log 2 (2 * v + 1 + 1) = Nat.log 2 (v + 1) + 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_succ']; omega
    · rw [pow_succ' (n := Nat.log 2 (v + 1) + 1)]; omega
  have h1 : heapRight (2 * v + 1) + 1 = 2 * (heapRight v + 1) := by
    rw [heapRight_add_one, heapRight_add_one, hlog, show 2 * v + 1 + 1 = 2 * (v + 1) by ring]
    rw [pow_succ' (n := Nat.log 2 (v + 1))]
    omega
  omega

private lemma heapRight_right_child (v : ℕ) : heapRight (2 * v + 2) = 2 * heapRight v + 2 := by
  have hk : 2 ^ Nat.log 2 (v + 1) ≤ v + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero v)
  have hlt : v + 1 < 2 ^ (Nat.log 2 (v + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (v + 1)
  have hlog : Nat.log 2 (2 * v + 2 + 1) = Nat.log 2 (v + 1) + 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_succ']; omega
    · rw [pow_succ' (n := Nat.log 2 (v + 1) + 1)]; omega
  have h1 : heapRight (2 * v + 2) + 1 = 2 * (heapRight v + 1) + 1 := by
    rw [heapRight_add_one, heapRight_add_one, hlog, show 2 * v + 2 + 1 = 2 * (v + 1) + 1 by ring]
    rw [pow_succ' (n := Nat.log 2 (v + 1))]
    omega
  omega

private def heapToNat : Unit ⊕ ℕ ⊕ ℕ → ℕ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl v) => heapLeft v
  | Sum.inr (Sum.inr v) => heapRight v

private def natToHeap : ℕ → Unit ⊕ ℕ ⊕ ℕ
  | 0 => Sum.inl ()
  | n + 1 =>
      let k := Nat.log 2 (n + 2)
      if n + 2 < 2 ^ k + 2 ^ (k - 1) then
        Sum.inr (Sum.inl (n + 2 - 2 ^ (k - 1) - 1))
      else
        Sum.inr (Sum.inr (n + 2 - 2 ^ k - 1))

private lemma natToHeap_heapLeft (v : ℕ) : natToHeap (heapLeft v) = Sum.inr (Sum.inl v) := by
  have hpos : heapLeft v ≠ 0 := by
    have := heapLeft_add_one v
    have h1 : 1 ≤ 2 ^ Nat.log 2 (v + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ'] at this
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [hn]
  dsimp [natToHeap]
  have hadd : n + 2 = heapLeft v + 1 := by omega
  rw [hadd]
  have hm_le : 2 ^ Nat.log 2 (v + 1) ≤ v + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero v)
  have hm_lt : v + 1 < 2 ^ (Nat.log 2 (v + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (v + 1)
  have hlog : Nat.log 2 (heapLeft v + 1) = Nat.log 2 (v + 1) + 1 := by
    rw [heapLeft_add_one]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ' (n := Nat.log 2 (v + 1) + 1), pow_succ' (n := Nat.log 2 (v + 1))]
      omega
  rw [hlog, Nat.add_sub_cancel, heapLeft_add_one]
  have hcond : 2 ^ (Nat.log 2 (v + 1) + 1) + (v + 1 - 2 ^ Nat.log 2 (v + 1)) <
      2 ^ (Nat.log 2 (v + 1) + 1) + 2 ^ Nat.log 2 (v + 1) := by
    rw [pow_succ' (n := Nat.log 2 (v + 1))] at hm_lt ⊢
    omega
  simp only [hcond, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq]
  rw [pow_succ' (n := Nat.log 2 (v + 1))]
  omega

private lemma natToHeap_heapRight (v : ℕ) : natToHeap (heapRight v) = Sum.inr (Sum.inr v) := by
  have hpos : heapRight v ≠ 0 := by
    have := heapRight_add_one v
    have h1 : 1 ≤ 2 ^ Nat.log 2 (v + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [hn]
  dsimp [natToHeap]
  have hadd : n + 2 = heapRight v + 1 := by omega
  rw [hadd]
  have hm_le : 2 ^ Nat.log 2 (v + 1) ≤ v + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero v)
  have hm_lt : v + 1 < 2 ^ (Nat.log 2 (v + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (v + 1)
  have hlog : Nat.log 2 (heapRight v + 1) = Nat.log 2 (v + 1) + 1 := by
    rw [heapRight_add_one]
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_succ' (n := Nat.log 2 (v + 1))]; omega
    · rw [pow_succ' (n := Nat.log 2 (v + 1) + 1), pow_succ' (n := Nat.log 2 (v + 1))]
      omega
  rw [hlog, Nat.add_sub_cancel, heapRight_add_one]
  have hcond : ¬ (3 * 2 ^ Nat.log 2 (v + 1) + (v + 1 - 2 ^ Nat.log 2 (v + 1)) <
      2 ^ (Nat.log 2 (v + 1) + 1) + 2 ^ Nat.log 2 (v + 1)) := by
    rw [pow_succ' (n := Nat.log 2 (v + 1))]; omega
  simp only [hcond, ↓reduceIte, Sum.inr.injEq]
  rw [pow_succ' (n := Nat.log 2 (v + 1))]
  omega

private lemma heapToNat_natToHeap (n : ℕ) : heapToNat (natToHeap n) = n := by
  cases n with
  | zero => rfl
  | succ n =>
    dsimp [natToHeap]
    set k := Nat.log 2 (n + 2)
    have hk_pos : 1 ≤ k := Nat.log_pos (by norm_num) (by omega)
    have hk_le : 2 ^ k ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : n + 2 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 2)
    have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have := pow_succ' 2 (k - 1)
      rwa [Nat.sub_add_cancel hk_pos] at this
    by_cases h : n + 2 < 2 ^ k + 2 ^ (k - 1)
    · simp only [h, ↓reduceIte, heapToNat]
      set v := n + 2 - 2 ^ (k - 1) - 1
      have hv_add : v + 1 = n + 2 - 2 ^ (k - 1) := by omega
      have hlog : Nat.log 2 (v + 1) = k - 1 := by
        rw [hv_add]
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · omega
        · rw [Nat.sub_add_cancel hk_pos]; omega
      have := heapLeft_add_one v
      rw [hlog, Nat.sub_add_cancel hk_pos, hv_add] at this
      omega
    · simp only [h, ↓reduceIte, heapToNat]
      set v := n + 2 - 2 ^ k - 1
      have hv_add : v + 1 = n + 2 - 2 ^ k := by omega
      have hlog : Nat.log 2 (v + 1) = k - 1 := by
        rw [hv_add]
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · omega
        · rw [Nat.sub_add_cancel hk_pos]; rw [pow_succ' (n := k)] at hk_lt; omega
      have := heapRight_add_one v
      rw [hlog, hv_add] at this
      omega

private def heapEquiv : Unit ⊕ ℕ ⊕ ℕ ≃ ℕ where
  toFun := heapToNat
  invFun := natToHeap
  left_inv x := by
    rcases x with ⟨⟩ | v | v
    · rfl
    · exact natToHeap_heapLeft v
    · exact natToHeap_heapRight v
  right_inv := heapToNat_natToHeap

private noncomputable def vertexLaw {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime) :
    Measure (unitInterval × unitInterval × unitInterval × Regime) :=
  (volume : Measure unitInterval).prod
    ((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod ν))

private instance instIsProbabilityMeasure_vertexLaw {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] : IsProbabilityMeasure (vertexLaw ν) := by
  dsimp [vertexLaw]
  infer_instance

private def splitNoise {Regime : Type*} (u : Noise Regime) :
    (unitInterval × unitInterval × unitInterval × Regime) × Noise Regime × Noise Regime :=
  (u 0, fun v => u (heapLeft v), fun v => u (heapRight v))

private lemma measurable_splitNoise {Regime : Type*} [MeasurableSpace Regime] :
    Measurable (splitNoise (Regime := Regime)) := by
  refine Measurable.prodMk (measurable_pi_apply 0)
    (Measurable.prodMk (measurable_pi_iff.mpr fun v => measurable_pi_apply (heapLeft v))
      (measurable_pi_iff.mpr fun v => measurable_pi_apply (heapRight v)))

private lemma infinitePi_bool_map {X : Bool → Type*} [∀ b, MeasurableSpace (X b)]
    (μ : ∀ b, Measure (X b)) [∀ b, IsProbabilityMeasure (μ b)] :
    (Measure.infinitePi μ).map (fun f : (b : Bool) → X b => (f true, f false)) =
      (μ true).prod (μ false) := by
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply (Measurable.prodMk (measurable_pi_apply true) (measurable_pi_apply false))
    (hs.prod ht)]
  have hpre : (fun f : (b : Bool) → X b => (f true, f false)) ⁻¹' (s ×ˢ t) =
      Set.pi Set.univ (Bool.rec (motive := fun b => Set (X b)) t s) := by
    ext f
    simp [and_comm]
  rw [hpre, Measure.infinitePi_eq_pi, Measure.pi_pi]
  simp

private lemma measurePreserving_splitNoise {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] :
    MeasurePreserving (splitNoise (Regime := Regime)) (noiseLaw ν)
      ((vertexLaw ν).prod ((noiseLaw ν).prod (noiseLaw ν))) := by
  refine ⟨measurable_splitNoise, ?_⟩
  let X := unitInterval × unitInterval × unitInterval × Regime
  let κ : Bool → Type := fun b => if b then Unit else (Σ _ : Bool, ℕ)
  let eκ : (Σ b : Bool, κ b) ≃ Unit ⊕ ℕ ⊕ ℕ :=
    { toFun := fun ⟨b, x⟩ => match b, x with
        | true, () => Sum.inl ()
        | false, ⟨true, v⟩ => Sum.inr (Sum.inl v)
        | false, ⟨false, v⟩ => Sum.inr (Sum.inr v)
      invFun := fun
        | Sum.inl () => ⟨true, ()⟩
        | Sum.inr (Sum.inl v) => ⟨false, ⟨true, v⟩⟩
        | Sum.inr (Sum.inr v) => ⟨false, ⟨false, v⟩⟩
      left_inv := fun ⟨b, x⟩ => by
        cases b
        · rcases x with ⟨c, v⟩; cases c <;> rfl
        · rfl
      right_inv := fun x => by rcases x with ⟨⟩ | v | v <;> rfl }
  let e : (Σ b : Bool, κ b) ≃ ℕ := eκ.trans heapEquiv
  have hpi : (Measure.infinitePi (fun _ : (Σ b : Bool, κ b) => vertexLaw ν)).map
      (MeasurableEquiv.piCongrLeft (fun _ => X) e) = noiseLaw ν :=
    Measure.infinitePi_map_piCongrLeft (fun _ => vertexLaw ν) e
  have hcurry : (Measure.infinitePi (fun _ : (Σ b : Bool, κ b) => vertexLaw ν)).map
      (MeasurableEquiv.piCurry (fun _ _ => X)) =
      Measure.infinitePi (fun b : Bool => Measure.infinitePi (fun _ : κ b => vertexLaw ν)) :=
    Measure.infinitePi_map_piCurry (fun _ _ => vertexLaw ν)
  let φ : ((b : Bool) → ((j : κ b) → X)) → X × (ℕ → X) × (ℕ → X) :=
    fun f => (f true (), fun v => f false ⟨true, v⟩, fun v => f false ⟨false, v⟩)
  have hcomp : splitNoise ∘ (MeasurableEquiv.piCongrLeft (fun _ => X) e) =
      φ ∘ (MeasurableEquiv.piCurry (fun _ _ => X)) := by
    funext u
    refine Prod.ext ?_ (Prod.ext (funext fun v => ?_) (funext fun v => ?_))
    · dsimp only [Function.comp_apply, splitNoise, φ]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      rfl
    · dsimp only [Function.comp_apply, splitNoise, φ]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      simp [e, heapEquiv, natToHeap_heapLeft, eκ, MeasurableEquiv.piCurry]
      rfl
    · dsimp only [Function.comp_apply, splitNoise, φ]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      simp [e, heapEquiv, natToHeap_heapRight, eκ, MeasurableEquiv.piCurry]
      rfl
  rw [← hpi, Measure.map_map measurable_splitNoise (MeasurableEquiv.measurable _), hcomp,
    ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hcurry]
  let ψ₁ : ((j : κ true) → X) → X := fun g => g ()
  let ψ₂ : ((j : κ false) → X) → (ℕ → X) × (ℕ → X) :=
    fun g => (fun v => g ⟨true, v⟩, fun v => g ⟨false, v⟩)
  have hφ : φ = Prod.map ψ₁ ψ₂ ∘
      (fun f : (b : Bool) → ((j : κ b) → X) => (f true, f false)) := rfl
  have hmeas_eval : Measurable (fun f : (b : Bool) → ((j : κ b) → X) => (f true, f false)) :=
    Measurable.prodMk (measurable_pi_apply true) (measurable_pi_apply false)
  have hmeas_ψ₁ : Measurable ψ₁ := measurable_pi_apply ()
  have hmeas_ψ₂ : Measurable ψ₂ :=
    Measurable.prodMk (measurable_pi_iff.mpr fun v => measurable_pi_apply (⟨true, v⟩ : κ false))
      (measurable_pi_iff.mpr fun v => measurable_pi_apply (⟨false, v⟩ : κ false))
  rw [hφ, ← Measure.map_map (hmeas_ψ₁.prodMap hmeas_ψ₂) hmeas_eval, infinitePi_bool_map]
  have hψ₁ : (Measure.infinitePi (fun _ : κ true => vertexLaw ν)).map ψ₁ = vertexLaw ν := by
    simpa [ψ₁] using Measure.infinitePi_map_eval (fun _ : κ true => vertexLaw ν) ()
  have hmp₁ : MeasurePreserving ψ₁ (Measure.infinitePi (fun _ : κ true => vertexLaw ν))
      (vertexLaw ν) :=
    ⟨hmeas_ψ₁, hψ₁⟩
  have hmp₂ : MeasurePreserving ψ₂ (Measure.infinitePi (fun _ : κ false => vertexLaw ν))
      ((noiseLaw ν).prod (noiseLaw ν)) := by
    refine ⟨hmeas_ψ₂, ?_⟩
    let e₂ : Bool × ℕ ≃ κ false :=
      { toFun := fun ⟨c, v⟩ => ⟨c, v⟩
        invFun := fun ⟨c, v⟩ => (c, v)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hc := Measure.infinitePi_map_piCongrLeft (fun _ : κ false => vertexLaw ν) e₂
    have hψ₂' : ψ₂ ∘ (MeasurableEquiv.piCongrLeft (fun _ => X) e₂) =
        (fun g : Bool → (ℕ → X) => (g true, g false)) ∘
          (MeasurableEquiv.curry Bool ℕ X) := by
      funext g
      refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
      · rw [Function.comp_apply, Function.comp_apply]
        change (Equiv.piCongrLeft (fun _ => X) e₂ g) ⟨true, v⟩ = g (true, v)
        rw [Equiv.piCongrLeft_apply]
        rfl
      · rw [Function.comp_apply, Function.comp_apply]
        change (Equiv.piCongrLeft (fun _ => X) e₂ g) ⟨false, v⟩ = g (false, v)
        rw [Equiv.piCongrLeft_apply]
        rfl
    have hmeas_b : Measurable (fun g : Bool → (ℕ → X) => (g true, g false)) :=
      Measurable.prodMk (measurable_pi_apply true) (measurable_pi_apply false)
    rw [← hc, Measure.map_map hmeas_ψ₂ (MeasurableEquiv.measurable _), hψ₂',
      ← Measure.map_map hmeas_b (MeasurableEquiv.measurable _),
      Measure.infinitePi_map_curry (fun _ _ => vertexLaw ν), infinitePi_bool_map]
    rfl
  rw [hpi]
  exact (hmp₁.prod hmp₂).map_eq

private lemma truncatedSample_heapLeft {Regime : Type*} (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (u : Noise Regime) (d v : ℕ) (i : Regime) (t : ℝ) :
    truncatedSample birth death η f u d (heapLeft v) i t =
      truncatedSample birth death η f (fun w => u (heapLeft w)) d v i t := by
  induction d generalizing v i t with
  | zero => rfl
  | succ d ih =>
    dsimp [truncatedSample]
    split_ifs
    · rfl
    · rfl
    · rw [← heapLeft_left_child, ← heapLeft_right_child, ih, ih]
    · rfl
    · rw [← heapLeft_left_child, ih]

private lemma truncatedSample_heapRight {Regime : Type*} (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (u : Noise Regime) (d v : ℕ) (i : Regime) (t : ℝ) :
    truncatedSample birth death η f u d (heapRight v) i t =
      truncatedSample birth death η f (fun w => u (heapRight w)) d v i t := by
  induction d generalizing v i t with
  | zero => rfl
  | succ d ih =>
    dsimp [truncatedSample]
    split_ifs
    · rfl
    · rfl
    · rw [← heapRight_left_child, ← heapRight_right_child, ih, ih]
    · rfl
    · rw [← heapRight_left_child, ih]

private lemma truncatedSample_mono {Regime : Type*} (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (u : Noise Regime) {d d' : ℕ} (hd : d ≤ d') (v : ℕ) (i : Regime)
    (t : ℝ) {g : Sample}
    (hg : truncatedSample birth death η f u d v i t = some g) :
    truncatedSample birth death η f u d' v i t = some g := by
  induction d generalizing d' v i t g with
  | zero => simp [truncatedSample] at hg
  | succ d ih =>
    obtain ⟨d'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d' ≠ 0)
    have hd'' : d ≤ d'' := by omega
    dsimp [truncatedSample] at hg ⊢
    by_cases h1 : (birth i : ℝ) + death i + η = 0 ∨
        t < -Real.log (u v).1 / ((birth i : ℝ) + death i + η)
    · simp only [h1, ↓reduceIte] at hg ⊢
      exact hg
    · simp only [h1, ↓reduceIte] at hg ⊢
      by_cases h2 : ((u v).2.1 : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i + η)
      · simp only [h2, ↓reduceIte] at hg ⊢
        cases hl : truncatedSample birth death η f u d (2 * v + 1) i
            (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η)) with
        | none => simp [hl] at hg
        | some gl =>
          cases hr : truncatedSample birth death η f u d (2 * v + 2) i
              (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η)) with
          | none => simp [hl, hr] at hg
          | some gr =>
            rw [hl, hr] at hg
            rw [ih hd'' _ _ _ hl, ih hd'' _ _ _ hr]
            exact hg
      · simp only [h2, ↓reduceIte] at hg ⊢
        by_cases h3 : ((u v).2.1 : ℝ) <
            ((birth i : ℝ) + death i) / ((birth i : ℝ) + death i + η)
        · simp only [h3, ↓reduceIte] at hg ⊢
          exact hg
        · simp only [h3, ↓reduceIte] at hg ⊢
          cases hs : truncatedSample birth death η f u d (2 * v + 1) (u v).2.2.2
              (t - -Real.log (u v).1 / ((birth i : ℝ) + death i + η)) with
          | none => simp [hs] at hg
          | some gs =>
            rw [hs] at hg
            rw [ih hd'' _ _ _ hs]
            exact hg

private lemma sampledGenealogy_eq_of_truncatedSample {Regime : Type*}
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (u : Noise Regime)
    {d : ℕ} (i : Regime) (t : ℝ) {g : Sample}
    (hg : truncatedSample birth death η f u d 0 i t = some g) :
    sampledGenealogy birth death η f i t u = g := by
  have hex : ∃ g' d', truncatedSample birth death η f u d' 0 i t = some g' := ⟨g, d, hg⟩
  dsimp [sampledGenealogy]
  simp only [hex, ↓reduceDIte]
  obtain ⟨d', hd'⟩ := hex.choose_spec
  have h1 := truncatedSample_mono birth death η f u (le_max_left d d') 0 i t hg
  have h2 := truncatedSample_mono birth death η f u (le_max_right d d') 0 i t hd'
  exact Option.some.inj (h2.symm.trans h1)

private lemma sampledGenealogy_root_step {Regime : Type*} (birth death : Regime → ℝ≥0)
    (η : ℝ≥0) (f : unitInterval) (u : Noise Regime) (i : Regime) (t : ℝ)
    (hres : ∃ d g, truncatedSample birth death η f u d 0 i t = some g) :
    let r : ℝ := birth i + death i + η
    let w := -Real.log (u 0).1 / r
    let uL : Noise Regime := fun v => u (heapLeft v)
    let uR : Noise Regime := fun v => u (heapRight v)
    sampledGenealogy birth death η f i t u =
      if r = 0 ∨ t < w then
        if ((u 0).2.2.1 : ℝ) < f then some (true, []) else none
      else if ((u 0).2.1 : ℝ) < (birth i : ℝ) / r then
        joinSamples (t - w)
          (sampledGenealogy birth death η f i (t - w) uL)
          (sampledGenealogy birth death η f i (t - w) uR)
      else if ((u 0).2.1 : ℝ) < ((birth i : ℝ) + death i) / r then
        none
      else
        markShift (sampledGenealogy birth death η f (u 0).2.2.2 (t - w) uL) := by
  obtain ⟨d, g, hg⟩ := hres
  cases d with
  | zero => simp [truncatedSample] at hg
  | succ d =>
    rw [sampledGenealogy_eq_of_truncatedSample birth death η f u i t hg]
    dsimp [truncatedSample] at hg
    dsimp only
    by_cases h1 : (birth i : ℝ) + death i + η = 0 ∨
        t < -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)
    · simp only [h1, ↓reduceIte] at hg ⊢
      exact Option.some.inj hg.symm
    · simp only [h1, ↓reduceIte] at hg ⊢
      by_cases h2 : ((u 0).2.1 : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i + η)
      · simp only [h2, ↓reduceIte] at hg ⊢
        cases hl : truncatedSample birth death η f u d (2 * 0 + 1) i
            (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) with
        | none => simp [hl] at hg
        | some gl =>
          cases hr : truncatedSample birth death η f u d (2 * 0 + 2) i
              (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) with
          | none => simp [hl, hr] at hg
          | some gr =>
            have hgl' : truncatedSample birth death η f (fun v => u (heapLeft v)) d 0 i
                (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) = some gl := by
              rwa [← truncatedSample_heapLeft, heapLeft_zero]
            have hgr' : truncatedSample birth death η f (fun v => u (heapRight v)) d 0 i
                (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) = some gr := by
              rwa [← truncatedSample_heapRight, heapRight_zero]
            rw [sampledGenealogy_eq_of_truncatedSample birth death η f _ i _ hgl',
              sampledGenealogy_eq_of_truncatedSample birth death η f _ i _ hgr']
            rw [hl, hr] at hg
            exact Option.some.inj hg.symm
      · simp only [h2, ↓reduceIte] at hg ⊢
        by_cases h3 : ((u 0).2.1 : ℝ) <
            ((birth i : ℝ) + death i) / ((birth i : ℝ) + death i + η)
        · simp only [h3, ↓reduceIte] at hg ⊢
          exact Option.some.inj hg.symm
        · simp only [h3, ↓reduceIte] at hg ⊢
          cases hs : truncatedSample birth death η f u d (2 * 0 + 1) (u 0).2.2.2
              (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) with
          | none => simp [hs] at hg
          | some gs =>
            have hs' : truncatedSample birth death η f (fun v => u (heapLeft v)) d 0 (u 0).2.2.2
                (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) = some gs := by
              rwa [← truncatedSample_heapLeft, heapLeft_zero]
            rw [sampledGenealogy_eq_of_truncatedSample birth death η f _ (u 0).2.2.2 _ hs']
            rw [hs] at hg
            exact Option.some.inj hg.symm

private lemma integral_unitInterval_eq_Ioo {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) :
    (∫ x : unitInterval, f x) = ∫ x in Ioo (0 : ℝ) 1, f x := by
  have hmp := unitInterval.measurePreserving_coe
  have h1 : (∫ x : unitInterval, f x) = ∫ x in unitInterval, f x := by
    rw [← hmp.map_eq, integral_map (by fun_prop) (hmp.map_eq.symm ▸ hf)]
  rw [h1]
  exact setIntegral_congr_set Ioo_ae_eq_Icc.symm

private lemma integral_unitInterval_exp_wait {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : Measurable g) :
    (∫ x : unitInterval, g (-Real.log x / r)) =
      ∫ w in Ioi (0 : ℝ), (r * Real.exp (-r * w)) * g w := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => g (-Real.log x / r))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hg.comp ((Real.measurable_log.neg).div_const r)).aestronglyMeasurable
  rw [integral_unitInterval_eq_Ioo hmeas]
  let φ : ℝ → ℝ := fun w => Real.exp (-r * w)
  have himg : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨-Real.log x / r, div_pos (neg_pos.mpr (Real.log_neg hx0 hx1)) hr, ?_⟩
      have : -r * (-Real.log x / r) = Real.log x := by field_simp
      rw [this, Real.exp_log hx0]
  have hinj : InjOn φ (Ioi (0 : ℝ)) := by
    intro w₁ _ w₂ _ h
    dsimp [φ] at h
    have := Real.exp_injective h
    nlinarith
  have hderiv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (-r * Real.exp (-r * w)) (Ioi 0) w := by
    intro w _
    have h1 : HasDerivAt (fun t => -r * t) (-r) w := by
      simpa using (hasDerivAt_id w).const_mul (-r)
    have h2 : HasDerivAt φ (Real.exp (-r * w) * (-r)) w := h1.exp
    rw [mul_comm] at h2
    exact h2.hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  have habs : |-r * Real.exp (-r * w)| = r * Real.exp (-r * w) := by
    rw [abs_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (Real.exp_pos _)), neg_mul, neg_neg]
  have hlog : -Real.log (φ w) / r = w := by
    simp only [φ, Real.log_exp]
    field_simp
  rw [smul_eq_mul, habs, hlog]

private lemma measurable_truncatedSample_isSome_and_none {Regime : Type*} [MeasurableSpace Regime]
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (hbirth : Measurable birth)
    (hdeath : Measurable death) (d v : ℕ) :
    MeasurableSet {p : Noise Regime × Regime × ℝ |
      ∃ g, truncatedSample birth death η f p.1 d v p.2.1 p.2.2 = some g} ∧
    MeasurableSet {p : Noise Regime × Regime × ℝ |
      truncatedSample birth death η f p.1 d v p.2.1 p.2.2 = some none} := by
  induction d generalizing v with
  | zero =>
    simp [truncatedSample]
  | succ d ih =>
    let rFn : Regime × ℝ → ℝ := fun q => (birth q.1 : ℝ) + death q.1 + η
    let wFn : Noise Regime × Regime × ℝ → ℝ := fun p => -Real.log (p.1 v).1 / rFn p.2
    have hrFn : Measurable (fun p : Noise Regime × Regime × ℝ => rFn p.2) := by
      have hb : Measurable fun p : Noise Regime × Regime × ℝ => (birth p.2.1 : ℝ) :=
        NNReal.continuous_coe.measurable.comp (hbirth.comp (measurable_fst.comp measurable_snd))
      have hd : Measurable fun p : Noise Regime × Regime × ℝ => (death p.2.1 : ℝ) :=
        NNReal.continuous_coe.measurable.comp (hdeath.comp (measurable_fst.comp measurable_snd))
      exact (hb.add hd).add measurable_const
    have hu1 : Measurable fun p : Noise Regime × Regime × ℝ => ((p.1 v).1 : ℝ) :=
      continuous_subtype_val.measurable.comp
        (measurable_fst.comp ((measurable_pi_apply v).comp measurable_fst))
    have hu2 : Measurable fun p : Noise Regime × Regime × ℝ => ((p.1 v).2.1 : ℝ) :=
      continuous_subtype_val.measurable.comp
        (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply v).comp measurable_fst)))
    have hu3 : Measurable fun p : Noise Regime × Regime × ℝ => ((p.1 v).2.2.1 : ℝ) :=
      continuous_subtype_val.measurable.comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          ((measurable_pi_apply v).comp measurable_fst))))
    have huj : Measurable fun p : Noise Regime × Regime × ℝ => (p.1 v).2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply v).comp measurable_fst)))
    have hwFn : Measurable wFn := (Real.measurable_log.comp hu1).neg.div hrFn
    have htFn : Measurable fun p : Noise Regime × Regime × ℝ => p.2.2 :=
      measurable_snd.comp measurable_snd
    have hm1 : MeasurableSet {p : Noise Regime × Regime × ℝ | rFn p.2 = 0 ∨ p.2.2 < wFn p} :=
      ((measurableSet_singleton (0 : ℝ)).preimage hrFn).union (measurableSet_lt htFn hwFn)
    have hm2 : MeasurableSet {p : Noise Regime × Regime × ℝ |
        ((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / rFn p.2} :=
      measurableSet_lt hu2 ((NNReal.continuous_coe.measurable.comp
        (hbirth.comp (measurable_fst.comp measurable_snd))).div hrFn)
    have hm3 : MeasurableSet {p : Noise Regime × Regime × ℝ |
        ((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) / rFn p.2} :=
      measurableSet_lt hu2 (((NNReal.continuous_coe.measurable.comp
        (hbirth.comp (measurable_fst.comp measurable_snd))).add
        (NNReal.continuous_coe.measurable.comp
          (hdeath.comp (measurable_fst.comp measurable_snd)))).div hrFn)
    have hm_f : MeasurableSet {p : Noise Regime × Regime × ℝ | ((p.1 v).2.2.1 : ℝ) < (f : ℝ)} :=
      measurableSet_lt hu3 measurable_const
    let mapL : Noise Regime × Regime × ℝ → Noise Regime × Regime × ℝ :=
      fun p => (p.1, p.2.1, p.2.2 - wFn p)
    let mapS : Noise Regime × Regime × ℝ → Noise Regime × Regime × ℝ :=
      fun p => (p.1, (p.1 v).2.2.2, p.2.2 - wFn p)
    have hmapL : Measurable mapL :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (htFn.sub hwFn))
    have hmapS : Measurable mapS :=
      measurable_fst.prodMk (huj.prodMk (htFn.sub hwFn))
    have hL_some : MeasurableSet {p : Noise Regime × Regime × ℝ |
        ∃ g, truncatedSample birth death η f p.1 d (2 * v + 1) p.2.1 (p.2.2 - wFn p) = some g} :=
      (ih (2 * v + 1)).1.preimage hmapL
    have hR_some : MeasurableSet {p : Noise Regime × Regime × ℝ |
        ∃ g, truncatedSample birth death η f p.1 d (2 * v + 2) p.2.1 (p.2.2 - wFn p) = some g} :=
      (ih (2 * v + 2)).1.preimage hmapL
    have hS_some : MeasurableSet {p : Noise Regime × Regime × ℝ |
        ∃ g, truncatedSample birth death η f p.1 d (2 * v + 1) (p.1 v).2.2.2
          (p.2.2 - wFn p) = some g} :=
      (ih (2 * v + 1)).1.preimage hmapS
    have hL_none : MeasurableSet {p : Noise Regime × Regime × ℝ |
        truncatedSample birth death η f p.1 d (2 * v + 1) p.2.1 (p.2.2 - wFn p) = some none} :=
      (ih (2 * v + 1)).2.preimage hmapL
    have hR_none : MeasurableSet {p : Noise Regime × Regime × ℝ |
        truncatedSample birth death η f p.1 d (2 * v + 2) p.2.1 (p.2.2 - wFn p) = some none} :=
      (ih (2 * v + 2)).2.preimage hmapL
    have hS_none : MeasurableSet {p : Noise Regime × Regime × ℝ |
        truncatedSample birth death η f p.1 d (2 * v + 1) (p.1 v).2.2.2
          (p.2.2 - wFn p) = some none} :=
      (ih (2 * v + 1)).2.preimage hmapS
    constructor
    · have heq : {p : Noise Regime × Regime × ℝ |
          ∃ g, truncatedSample birth death η f p.1 (d + 1) v p.2.1 p.2.2 = some g} =
          {p | rFn p.2 = 0 ∨ p.2.2 < wFn p} ∪
          ({p | ¬ (rFn p.2 = 0 ∨ p.2.2 < wFn p)} ∩
            (({p | ((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / rFn p.2} ∩
                ({p | ∃ g, truncatedSample birth death η f p.1 d (2 * v + 1)
                    p.2.1 (p.2.2 - wFn p) = some g} ∩
                 {p | ∃ g, truncatedSample birth death η f p.1 d (2 * v + 2)
                    p.2.1 (p.2.2 - wFn p) = some g})) ∪
             ({p | ¬ ((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / rFn p.2} ∩
               ({p | ((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) / rFn p.2} ∪
                ({p | ¬ ((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) / rFn p.2} ∩
                  {p | ∃ g, truncatedSample birth death η f p.1 d (2 * v + 1)
                    (p.1 v).2.2.2 (p.2.2 - wFn p) = some g}))))) := by
        ext p
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, truncatedSample, rFn, wFn]
        by_cases h1 : (birth p.2.1 : ℝ) + death p.2.1 + η = 0 ∨
            p.2.2 < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)
        · simp only [h1, ↓reduceIte, true_or, iff_true]
          exact ⟨_, rfl⟩
        · simp only [h1, ↓reduceIte, false_or, true_and, not_false_eq_true]
          by_cases h2 : ((p.1 v).2.1 : ℝ) <
              (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η)
          · simp only [h2, ↓reduceIte, true_and]
            cases hL : truncatedSample birth death η f p.1 d (2 * v + 1) p.2.1
                (p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) <;>
              cases hR : truncatedSample birth death η f p.1 d (2 * v + 2) p.2.1
                (p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) <;>
              simp
          · simp only [h2, ↓reduceIte, false_and, false_or, true_and, not_false_eq_true]
            by_cases h3 : ((p.1 v).2.1 : ℝ) <
                ((birth p.2.1 : ℝ) + death p.2.1) / ((birth p.2.1 : ℝ) + death p.2.1 + η)
            · simp [h3]
            · simp only [h3, ↓reduceIte, false_or, true_and, not_false_eq_true]
              cases hS : truncatedSample birth death η f p.1 d (2 * v + 1) (p.1 v).2.2.2
                  (p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) <;>
                simp [markShift]
      rw [heq]
      exact hm1.union (hm1.compl.inter ((hm2.inter (hL_some.inter hR_some)).union
        (hm2.compl.inter (hm3.union (hm3.compl.inter hS_some)))))
    · have heq : {p : Noise Regime × Regime × ℝ |
          truncatedSample birth death η f p.1 (d + 1) v p.2.1 p.2.2 = some none} =
          ({p | rFn p.2 = 0 ∨ p.2.2 < wFn p} ∩ {p | ¬ ((p.1 v).2.2.1 : ℝ) < (f : ℝ)}) ∪
          ({p | ¬ (rFn p.2 = 0 ∨ p.2.2 < wFn p)} ∩
            (({p | ((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / rFn p.2} ∩
                ({p | truncatedSample birth death η f p.1 d (2 * v + 1)
                    p.2.1 (p.2.2 - wFn p) = some none} ∩
                 {p | truncatedSample birth death η f p.1 d (2 * v + 2)
                    p.2.1 (p.2.2 - wFn p) = some none})) ∪
             ({p | ¬ ((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / rFn p.2} ∩
               ({p | ((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) / rFn p.2} ∪
                ({p | ¬ ((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) / rFn p.2} ∩
                  {p | truncatedSample birth death η f p.1 d (2 * v + 1)
                    (p.1 v).2.2.2 (p.2.2 - wFn p) = some none}))))) := by
        ext p
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, truncatedSample, rFn, wFn]
        by_cases h1 : (birth p.2.1 : ℝ) + death p.2.1 + η = 0 ∨
            p.2.2 < -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)
        · simp only [h1, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
          by_cases hf : ((p.1 v).2.2.1 : ℝ) < (f : ℝ) <;> simp [hf]
        · simp only [h1, ↓reduceIte, false_and, false_or, true_and, not_false_eq_true]
          by_cases h2 : ((p.1 v).2.1 : ℝ) <
              (birth p.2.1 : ℝ) / ((birth p.2.1 : ℝ) + death p.2.1 + η)
          · simp only [h2, ↓reduceIte, true_and]
            cases hL : truncatedSample birth death η f p.1 d (2 * v + 1) p.2.1
                (p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) <;>
              cases hR : truncatedSample birth death η f p.1 d (2 * v + 2) p.2.1
                (p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η))
            · simp
            · simp
            · simp
            · rename_i gl gr
              cases gl <;> cases gr <;> simp [joinSamples]
          · simp only [h2, ↓reduceIte, false_and, false_or, true_and, not_false_eq_true]
            by_cases h3 : ((p.1 v).2.1 : ℝ) <
                ((birth p.2.1 : ℝ) + death p.2.1) / ((birth p.2.1 : ℝ) + death p.2.1 + η)
            · simp [h3]
            · simp only [h3, ↓reduceIte, false_or, true_and, not_false_eq_true]
              cases hS : truncatedSample birth death η f p.1 d (2 * v + 1) (p.1 v).2.2.2
                  (p.2.2 - -Real.log (p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)) with
              | none => simp
              | some gs => cases gs <;> simp [markShift]
      rw [heq]
      exact (hm1.inter hm_f.compl).union
        (hm1.compl.inter ((hm2.inter (hL_none.inter hR_none)).union
          (hm2.compl.inter (hm3.union (hm3.compl.inter hS_none)))))

private instance instIsProbabilityMeasure_noiseLaw {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] : IsProbabilityMeasure (noiseLaw ν) := by
  dsimp [noiseLaw]
  infer_instance

private lemma measurableSet_truncatedSample_none_iUnion {Regime : Type*} [MeasurableSpace Regime]
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (hbirth : Measurable birth)
    (hdeath : Measurable death) :
    MeasurableSet {p : Noise Regime × Regime × ℝ |
      ∃ d, truncatedSample birth death η f p.1 d 0 p.2.1 p.2.2 = some none} := by
  have heq : {p : Noise Regime × Regime × ℝ |
      ∃ d, truncatedSample birth death η f p.1 d 0 p.2.1 p.2.2 = some none} =
      ⋃ d : ℕ, {p : Noise Regime × Regime × ℝ |
        truncatedSample birth death η f p.1 d 0 p.2.1 p.2.2 = some none} := by
    ext p; simp
  rw [heq]
  exact MeasurableSet.iUnion fun d =>
    (measurable_truncatedSample_isSome_and_none birth death η f hbirth hdeath d 0).2

private noncomputable def E_aux {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (i : Regime) (t : ℝ) : ℝ :=
  (noiseLaw ν {u | ∃ d, truncatedSample birth death η f u d 0 i t = some none}).toReal

private lemma measurable_E_aux {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (hbirth : Measurable birth) (hdeath : Measurable death) :
    Measurable (fun q : Regime × ℝ => E_aux ν birth death η f q.1 q.2) := by
  let S : Set (Noise Regime × Regime × ℝ) :=
    {p | ∃ d, truncatedSample birth death η f p.1 d 0 p.2.1 p.2.2 = some none}
  have hS : MeasurableSet S :=
    measurableSet_truncatedSample_none_iUnion birth death η f hbirth hdeath
  have hmeas : Measurable (fun q : Regime × ℝ =>
      ∫⁻ u : Noise Regime, S.indicator 1 (u, q) ∂noiseLaw ν) :=
    (measurable_const.indicator hS).lintegral_prod_left'
  convert hmeas.ennreal_toReal using 1
  ext q
  dsimp [E_aux]
  have hpre : {u : Noise Regime | ∃ d, truncatedSample birth death η f u d 0 q.1 q.2 = some none} =
      (fun u => (u, q)) ⁻¹' S := rfl
  have hm_pre : MeasurableSet ((fun u : Noise Regime => (u, q)) ⁻¹' S) :=
    hS.preimage (Measurable.prodMk measurable_id measurable_const)
  rw [hpre, ← lintegral_indicator_one hm_pre]
  rfl

private lemma E_eq_E_aux {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    {i : Regime} {t : ℝ} (ht : 0 ≤ t) :
    E ν birth death η f i t = E_aux ν birth death η f i t := by
  dsimp [E, E_aux]
  congr 1
  apply measure_congr
  filter_upwards [hfinite i t ht] with u ⟨d, g, hg⟩
  change (sampledGenealogy birth death η f i t u = none) ↔
    (∃ d, truncatedSample birth death η f u d 0 i t = some none)
  rw [sampledGenealogy_eq_of_truncatedSample birth death η f u i t hg]
  constructor
  · rintro rfl; exact ⟨d, hg⟩
  · rintro ⟨d', hd'⟩
    have h1 := truncatedSample_mono birth death η f u (le_max_left d d') 0 i t hg
    have h2 := truncatedSample_mono birth death η f u (le_max_right d d') 0 i t hd'
    exact Option.some.inj (h1.symm.trans h2)

private lemma E_nonneg {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (i : Regime) (t : ℝ) :
    0 ≤ E ν birth death η f i t :=
  ENNReal.toReal_nonneg

private lemma E_le_one {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (i : Regime) (t : ℝ) :
    E ν birth death η f i t ≤ 1 := by
  dsimp [E]
  calc (noiseLaw ν {u | sampledGenealogy birth death η f i t u = none}).toReal
      ≤ (noiseLaw ν univ).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
        (subset_univ _))
    _ = 1 := by rw [measure_univ, ENNReal.toReal_one]

private lemma E_eq_of_rate_zero {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    {i : Regime} (hr : (birth i : ℝ) + death i + η = 0) (t : ℝ) :
    E ν birth death η f i t = 1 - (f : ℝ) := by
  dsimp [E]
  have heq : {u : Noise Regime | sampledGenealogy birth death η f i t u = none} =
      {u : Noise Regime | ¬ ((u 0).2.2.1 : ℝ) < (f : ℝ)} := by
    ext u
    have h1 : truncatedSample birth death η f u 1 0 i t =
        some (if ((u 0).2.2.1 : ℝ) < (f : ℝ) then some (true, []) else none) := by
      simp [truncatedSample, hr]
    rw [mem_ofPred_eq, mem_ofPred_eq,
      sampledGenealogy_eq_of_truncatedSample birth death η f u i t h1]
    by_cases hf : ((u 0).2.2.1 : ℝ) < (f : ℝ) <;> simp [hf]
  rw [heq]
  let proj : Noise Regime → unitInterval := fun u => (u 0).2.2.1
  have hmp : MeasurePreserving proj (noiseLaw ν) (volume : Measure unitInterval) := by
    have h0 := measurePreserving_eval_infinitePi (fun _ : ℕ => vertexLaw ν) 0
    have h1 : MeasurePreserving (fun x : unitInterval × unitInterval × unitInterval × Regime =>
        x.2.2.1) (vertexLaw ν) (volume : Measure unitInterval) :=
      measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
    exact h1.comp h0
  have hpre : {u : Noise Regime | ¬ ((u 0).2.2.1 : ℝ) < (f : ℝ)} =
      proj ⁻¹' (Ici f) := by
    ext u; simp [proj]
  rw [hpre, hmp.measure_preimage (measurableSet_Ici.nullMeasurableSet), unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr f.2.2)]

private lemma E_zero {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (i : Regime) :
    E ν birth death η f i 0 = 1 - (f : ℝ) := by
  by_cases hr : (birth i : ℝ) + death i + η = 0
  · exact E_eq_of_rate_zero ν birth death η f hr 0
  · have hrpos : 0 < (birth i : ℝ) + death i + η := by
      have : 0 ≤ (birth i : ℝ) + death i + η := by positivity
      exact lt_of_le_of_ne this (Ne.symm hr)
    have hae : ∀ᵐ u ∂noiseLaw ν,
        sampledGenealogy birth death η f i 0 u =
          (if ((u 0).2.2.1 : ℝ) < (f : ℝ) then some (true, []) else none) := by
      let proj1 : Noise Regime → unitInterval := fun u => (u 0).1
      have hmp1 : MeasurePreserving proj1 (noiseLaw ν) (volume : Measure unitInterval) := by
        have h0 := measurePreserving_eval_infinitePi (fun _ : ℕ => vertexLaw ν) 0
        exact measurePreserving_fst.comp h0
      have hpos1 : ∀ᵐ u ∂noiseLaw ν, (0 : ℝ) < ((u 0).1 : ℝ) ∧ ((u 0).1 : ℝ) < 1 := by
        have h01 : ∀ᵐ x : unitInterval ∂volume, (0 : ℝ) < (x : ℝ) ∧ (x : ℝ) < 1 := by
          rw [ae_iff]
          have : {x : unitInterval | ¬ ((0 : ℝ) < (x : ℝ) ∧ (x : ℝ) < 1)} ⊆
              ({(0 : unitInterval), (1 : unitInterval)} : Set unitInterval) := by
            intro x hx
            simp only [mem_ofPred_eq, not_and, not_lt, mem_insert_iff, mem_singleton_iff] at hx ⊢
            by_cases h0 : (x : ℝ) ≤ 0
            · left; exact Subtype.ext (le_antisymm h0 x.2.1)
            · right; exact Subtype.ext (le_antisymm x.2.2 (hx (lt_of_not_ge h0)))
          exact measure_mono_null this
            (measure_union_null (measure_singleton _) (measure_singleton _))
        exact hmp1.quasiMeasurePreserving.ae h01
      filter_upwards [hpos1] with u ⟨hu0, hu1⟩
      have hw : 0 < -Real.log (u 0).1 / ((birth i : ℝ) + death i + η) :=
        div_pos (neg_pos.mpr (Real.log_neg hu0 hu1)) hrpos
      have h1 : truncatedSample birth death η f u 1 0 i 0 =
          some (if ((u 0).2.2.1 : ℝ) < (f : ℝ) then some (true, []) else none) := by
        simp [truncatedSample, hw]
      exact sampledGenealogy_eq_of_truncatedSample birth death η f u i 0 h1
    have hmeas_eq : noiseLaw ν {u | sampledGenealogy birth death η f i 0 u = none} =
        noiseLaw ν {u | ¬ ((u 0).2.2.1 : ℝ) < (f : ℝ)} := by
      apply measure_congr
      filter_upwards [hae] with u hu
      simp only [hu]
      by_cases hf : ((u 0).2.2.1 : ℝ) < (f : ℝ) <;> simp [hf]
    dsimp [E]
    rw [hmeas_eq]
    let proj : Noise Regime → unitInterval := fun u => (u 0).2.2.1
    have hmp : MeasurePreserving proj (noiseLaw ν) (volume : Measure unitInterval) := by
      have h0 := measurePreserving_eval_infinitePi (fun _ : ℕ => vertexLaw ν) 0
      exact (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)).comp h0
    have hpre : {u : Noise Regime | ¬ ((u 0).2.2.1 : ℝ) < (f : ℝ)} = proj ⁻¹' (Ici f) := by
      ext u; simp [proj]
    rw [hpre, hmp.measure_preimage (measurableSet_Ici.nullMeasurableSet), unitInterval.volume_Ici,
      ENNReal.toReal_ofReal (sub_nonneg.mpr f.2.2)]

private lemma integrableOn_Ioi_exp_mul {r : ℝ} (hr : 0 < r) (t : ℝ) :
    IntegrableOn (fun w => r * Real.exp (-r * w)) (Ioi t) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun w => -Real.exp (-r * w)) (l := 0) ?_ ?_ ?_
  · intro w _
    have hd : HasDerivAt (fun w => -Real.exp (-r * w)) (-(Real.exp (-r * w) * (-r * 1))) w :=
      ((hasDerivAt_id w).const_mul (-r)).exp.neg
    have hd' : -(Real.exp (-r * w) * (-r * 1)) = r * Real.exp (-r * w) := by ring
    rwa [hd'] at hd
  · intro w _
    exact mul_nonneg hr.le (Real.exp_pos _).le
  · have : Tendsto (fun w => -r * w) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
    simpa using (Real.tendsto_exp_atBot.comp this).neg

private lemma integral_Ioi_exp_mul {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ w in Ioi t, r * Real.exp (-r * w)) = Real.exp (-r * t) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := t) (g := fun w => -Real.exp (-r * w))
    (g' := fun w => r * Real.exp (-r * w)) (l := 0) ?_ ?_ ?_
  · rw [h]; ring
  · intro w _
    have hd : HasDerivAt (fun w => -Real.exp (-r * w)) (-(Real.exp (-r * w) * (-r * 1))) w :=
      ((hasDerivAt_id w).const_mul (-r)).exp.neg
    have hd' : -(Real.exp (-r * w) * (-r * 1)) = r * Real.exp (-r * w) := by ring
    rwa [hd'] at hd
  · intro w _
    exact mul_nonneg hr.le (Real.exp_pos _).le
  · have : Tendsto (fun w => -r * w) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)
    simpa using (Real.tendsto_exp_atBot.comp this).neg

private lemma E_renewal_eq {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    {i : Regime} {t : ℝ} (ht : 0 ≤ t) (hr : 0 < (birth i : ℝ) + death i + η) :
    E ν birth death η f i t = Real.exp (-((birth i : ℝ) + death i + η) * t) * (1 - (f : ℝ)) +
      ∫ w in Ioc 0 t, Real.exp (-((birth i : ℝ) + death i + η) * w) *
        ((death i : ℝ) + birth i * E ν birth death η f i (t - w) ^ 2 +
          η * Φ ν birth death f (t - w) η) := by
  let r : ℝ := birth i + death i + η
  let noneSet : Regime → ℝ → Set (Noise Regime) := fun j s =>
    {u | ∃ d, truncatedSample birth death η f u d 0 j s = some none}
  let P : (unitInterval × unitInterval × unitInterval × Regime) × Noise Regime × Noise Regime →
      Prop := fun p =>
    let x₀ := p.1
    let uL := p.2.1
    let uR := p.2.2
    let w := -Real.log x₀.1 / r
    (t < w ∧ ¬ ((x₀.2.2.1 : ℝ) < f)) ∨
    (¬ (t < w) ∧
      (((x₀.2.1 : ℝ) < (birth i : ℝ) / r ∧ uL ∈ noneSet i (t - w) ∧ uR ∈ noneSet i (t - w)) ∨
       (¬ ((x₀.2.1 : ℝ) < (birth i : ℝ) / r) ∧
          ((x₀.2.1 : ℝ) < ((birth i : ℝ) + death i) / r)) ∨
       (¬ ((x₀.2.1 : ℝ) < ((birth i : ℝ) + death i) / r) ∧ uL ∈ noneSet x₀.2.2.2 (t - w))))
  have hS_none := measurableSet_truncatedSample_none_iUnion birth death η f hbirth hdeath
  have hP_meas : MeasurableSet {p | P p} := by
    let Q := (unitInterval × unitInterval × unitInterval × Regime) × Noise Regime × Noise Regime
    have hu1 : Measurable fun p : Q => (p.1.1 : ℝ) :=
      continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_fst)
    have hu2 : Measurable fun p : Q => (p.1.2.1 : ℝ) :=
      continuous_subtype_val.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hu3 : Measurable fun p : Q => (p.1.2.2.1 : ℝ) :=
      continuous_subtype_val.measurable.comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    have huj : Measurable fun p : Q => p.1.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have hw : Measurable fun p : Q => -Real.log (p.1.1 : ℝ) / r :=
      (Real.measurable_log.comp hu1).neg.div_const r
    have hL_map : Measurable fun p : Q => (p.2.1, i, t - (-Real.log (p.1.1 : ℝ) / r)) :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_const.sub hw))
    have hR_map : Measurable fun p : Q => (p.2.2, i, t - (-Real.log (p.1.1 : ℝ) / r)) :=
      (measurable_snd.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_const.sub hw))
    have hS_map : Measurable fun p : Q =>
        (p.2.1, p.1.2.2.2, t - (-Real.log (p.1.1 : ℝ) / r)) :=
      (measurable_fst.comp measurable_snd).prodMk
        (huj.prodMk (measurable_const.sub hw))
    have hm_tw : MeasurableSet {p : Q | t < -Real.log (p.1.1 : ℝ) / r} :=
      measurableSet_lt measurable_const hw
    have hm_f : MeasurableSet {p : Q | ((p.1.2.2.1 : ℝ) < (f : ℝ))} :=
      measurableSet_lt hu3 measurable_const
    have hm_b : MeasurableSet {p : Q | (p.1.2.1 : ℝ) < (birth i : ℝ) / r} :=
      measurableSet_lt hu2 measurable_const
    have hm_bd : MeasurableSet {p : Q | (p.1.2.1 : ℝ) < ((birth i : ℝ) + death i) / r} :=
      measurableSet_lt hu2 measurable_const
    have hm_L : MeasurableSet {p : Q | p.2.1 ∈ noneSet i (t - (-Real.log (p.1.1 : ℝ) / r))} :=
      hS_none.preimage hL_map
    have hm_R : MeasurableSet {p : Q | p.2.2 ∈ noneSet i (t - (-Real.log (p.1.1 : ℝ) / r))} :=
      hS_none.preimage hR_map
    have hm_S : MeasurableSet
        {p : Q | p.2.1 ∈ noneSet p.1.2.2.2 (t - (-Real.log (p.1.1 : ℝ) / r))} :=
      hS_none.preimage hS_map
    exact (hm_tw.inter hm_f.compl).union (hm_tw.compl.inter
      ((hm_b.inter (hm_L.inter hm_R)).union
        ((hm_b.compl.inter hm_bd).union (hm_bd.compl.inter hm_S))))
  have hae_set : {u | sampledGenealogy birth death η f i t u = none} =ᵐ[noiseLaw ν]
      splitNoise ⁻¹' {p | P p} := by
    filter_upwards [hfinite i t ht] with u ⟨d, g, hg⟩
    simp only [mem_ofPred_eq, mem_preimage]
    have hstep := sampledGenealogy_root_step birth death η f u i t ⟨d, g, hg⟩
    have hr0 : r ≠ 0 := hr.ne'
    dsimp only [r] at hr0
    dsimp only at hstep
    rw [hstep]
    cases d with
    | zero => simp [truncatedSample] at hg
    | succ d =>
      dsimp [truncatedSample] at hg
      simp only [hr0, false_or] at hg
      dsimp only [P, splitNoise, noneSet, r]
      by_cases htw : t < -Real.log (u 0).1 / r
      · dsimp only [r] at htw
        simp only [hr0, htw, or_true, ↓reduceIte, not_true_eq_false, false_and, true_and]
        by_cases hf : ((u 0).2.2.1 : ℝ) < f <;> simp [hf]
      · dsimp only [r] at htw
        simp only [hr0, htw, false_or, ↓reduceIte, false_and, true_and, not_false_eq_true]
        by_cases hb : ((u 0).2.1 : ℝ) < (birth i : ℝ) / r
        · dsimp only [r] at hb
          have hbd' : ((u 0).2.1 : ℝ) <
              ((birth i : ℝ) + death i) / ((birth i : ℝ) + death i + η) :=
            lt_of_lt_of_le hb (div_le_div_of_nonneg_right (le_add_of_nonneg_right (death i).2)
              hr.le)
          simp only [hb, ↓reduceIte, true_and, not_true_eq_false, false_and]
          simp only [htw, hb, ↓reduceIte] at hg
          cases hl : truncatedSample birth death η f u d (2 * 0 + 1) i
              (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) with
          | none => simp [hl] at hg
          | some gl =>
            cases hr' : truncatedSample birth death η f u d (2 * 0 + 2) i
                (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) with
            | none => simp [hl, hr'] at hg
            | some gr =>
              have hgl' : truncatedSample birth death η f (fun v => u (heapLeft v)) d 0 i
                  (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) = some gl := by
                rwa [← truncatedSample_heapLeft, heapLeft_zero]
              have hgr' : truncatedSample birth death η f (fun v => u (heapRight v)) d 0 i
                  (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) = some gr := by
                rwa [← truncatedSample_heapRight, heapRight_zero]
              rw [sampledGenealogy_eq_of_truncatedSample birth death η f _ i _ hgl',
                sampledGenealogy_eq_of_truncatedSample birth death η f _ i _ hgr']
              have hiffL : gl = none ↔ ∃ d₁, truncatedSample birth death η f
                  (fun v => u (heapLeft v)) d₁ 0 i
                  (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) = some none := by
                constructor
                · rintro rfl; exact ⟨d, hgl'⟩
                · rintro ⟨d₁, hd₁⟩
                  exact Option.some.inj
                    ((truncatedSample_mono birth death η f _ (le_max_left d d₁) 0 i _
                      hgl').symm.trans
                     (truncatedSample_mono birth death η f _ (le_max_right d d₁) 0 i _ hd₁))
              have hiffR : gr = none ↔ ∃ d₁, truncatedSample birth death η f
                  (fun v => u (heapRight v)) d₁ 0 i
                  (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) = some none := by
                constructor
                · rintro rfl; exact ⟨d, hgr'⟩
                · rintro ⟨d₁, hd₁⟩
                  exact Option.some.inj
                    ((truncatedSample_mono birth death η f _ (le_max_left d d₁) 0 i _
                      hgr').symm.trans
                     (truncatedSample_mono birth death η f _ (le_max_right d d₁) 0 i _ hd₁))
              simp only [mem_ofPred_eq, ← hiffL, ← hiffR]
              cases gl <;> cases gr <;> simp [joinSamples, hbd']
        · dsimp only [r] at hb
          simp only [hb, ↓reduceIte, false_and, false_or, true_and, not_false_eq_true]
          by_cases hbd : ((u 0).2.1 : ℝ) < ((birth i : ℝ) + death i) / r
          · dsimp only [r] at hbd
            simp [hbd]
          · dsimp only [r] at hbd
            simp only [hbd, ↓reduceIte, false_or, true_and, not_false_eq_true]
            simp only [htw, hb, hbd, ↓reduceIte] at hg
            cases hs : truncatedSample birth death η f u d (2 * 0 + 1) (u 0).2.2.2
                (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) with
            | none => simp [hs] at hg
            | some gs =>
              have hgs' : truncatedSample birth death η f (fun v => u (heapLeft v)) d 0
                  (u 0).2.2.2 (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) =
                  some gs := by
                rwa [← truncatedSample_heapLeft, heapLeft_zero]
              rw [sampledGenealogy_eq_of_truncatedSample birth death η f _ (u 0).2.2.2 _ hgs']
              have hiffS : gs = none ↔ ∃ d₁, truncatedSample birth death η f
                  (fun v => u (heapLeft v)) d₁ 0 (u 0).2.2.2
                  (t - -Real.log (u 0).1 / ((birth i : ℝ) + death i + η)) = some none := by
                constructor
                · rintro rfl; exact ⟨d, hgs'⟩
                · rintro ⟨d₁, hd₁⟩
                  exact Option.some.inj
                    ((truncatedSample_mono birth death η f _ (le_max_left d d₁) 0 _ _
                      hgs').symm.trans
                     (truncatedSample_mono birth death η f _ (le_max_right d d₁) 0 _ _ hd₁))
              simp only [mem_ofPred_eq, ← hiffS]
              cases gs <;> simp [markShift]
  have hE_meas : E ν birth death η f i t =
      ((vertexLaw ν).prod ((noiseLaw ν).prod (noiseLaw ν)) {p | P p}).toReal := by
    dsimp [E]
    rw [measure_congr hae_set,
      (measurePreserving_splitNoise ν).measure_preimage hP_meas.nullMeasurableSet]
  rw [hE_meas]
  let gP : (unitInterval × unitInterval × unitInterval × Regime) ×
      Noise Regime × Noise Regime → ℝ :=
    {p | P p}.indicator 1
  have hgP_int : Integrable gP ((vertexLaw ν).prod ((noiseLaw ν).prod (noiseLaw ν))) :=
    Integrable.indicator (integrable_const 1) hP_meas
  have htoReal : ((vertexLaw ν).prod ((noiseLaw ν).prod (noiseLaw ν)) {p | P p}).toReal =
      ∫ p, gP p ∂((vertexLaw ν).prod ((noiseLaw ν).prod (noiseLaw ν))) :=
    (integral_indicator_one hP_meas).symm
  rw [htoReal, integral_prod _ hgP_int]
  have hinner : ∀ x₀ : unitInterval × unitInterval × unitInterval × Regime,
      (∫ q : Noise Regime × Noise Regime, gP (x₀, q) ∂((noiseLaw ν).prod (noiseLaw ν))) =
      let w := -Real.log x₀.1 / r
      if t < w then (if ((x₀.2.2.1 : ℝ) < f) then 0 else 1)
      else if ((x₀.2.1 : ℝ) < (birth i : ℝ) / r) then E ν birth death η f i (t - w) ^ 2
      else if ((x₀.2.1 : ℝ) < ((birth i : ℝ) + death i) / r) then 1
      else E ν birth death η f x₀.2.2.2 (t - w) := by
    classical
    intro x₀
    by_cases htw : t < -Real.log x₀.1 / r
    · simp only [htw, ↓reduceIte]
      by_cases hf : ((x₀.2.2.1 : ℝ) < f)
      · have h0 : ∀ q : Noise Regime × Noise Regime, gP (x₀, q) = 0 := by
          intro q; dsimp only [gP]
          rw [indicator_of_notMem (by dsimp only [mem_ofPred_eq, P]; tauto)]
        simp [hf, h0]
      · have h1 : ∀ q : Noise Regime × Noise Regime, gP (x₀, q) = 1 := by
          intro q; dsimp only [gP]
          rw [indicator_of_mem (by dsimp only [mem_ofPred_eq, P]; exact Or.inl ⟨htw, hf⟩)]
          rfl
        simp [hf, h1, integral_const]
    · simp only [htw, ↓reduceIte]
      have htw_le : 0 ≤ t - -Real.log x₀.1 / r := sub_nonneg.mpr (le_of_not_gt htw)
      by_cases hb : ((x₀.2.1 : ℝ) < (birth i : ℝ) / r)
      · simp only [hb, ↓reduceIte]
        have hmL : MeasurableSet (noneSet i (t - -Real.log x₀.1 / r)) :=
          hS_none.preimage (measurable_id.prodMk (measurable_const.prodMk measurable_const))
        have hmul : ∀ q : Noise Regime × Noise Regime,
            gP (x₀, q) =
            (noneSet i (t - -Real.log x₀.1 / r)).indicator (fun _ => (1 : ℝ)) q.1 *
              (noneSet i (t - -Real.log x₀.1 / r)).indicator (fun _ => (1 : ℝ)) q.2 := by
          intro q
          dsimp only [gP]
          have hbd' : (x₀.2.1 : ℝ) < ((birth i : ℝ) + death i) / r :=
            lt_of_lt_of_le hb (div_le_div_of_nonneg_right (le_add_of_nonneg_right (death i).2)
              hr.le)
          by_cases h1 : q.1 ∈ noneSet i (t - -Real.log x₀.1 / r) <;>
            by_cases h2 : q.2 ∈ noneSet i (t - -Real.log x₀.1 / r)
          · have hp : (x₀, q) ∈ {p | P p} := Or.inr ⟨htw, Or.inl ⟨hb, h1, h2⟩⟩
            rw [indicator_of_mem hp]; simp [h1, h2]
          · have hp : (x₀, q) ∉ {p | P p} := by
              rintro (⟨h, _⟩ | ⟨_, (⟨_, _, h2'⟩ | ⟨hnb, _⟩ | ⟨hnbd, _⟩)⟩)
              · exact htw h
              · exact h2 h2'
              · exact hnb hb
              · exact hnbd hbd'
            rw [indicator_of_notMem hp]; simp [h1, h2]
          · have hp : (x₀, q) ∉ {p | P p} := by
              rintro (⟨h, _⟩ | ⟨_, (⟨_, h1', _⟩ | ⟨hnb, _⟩ | ⟨hnbd, _⟩)⟩)
              · exact htw h
              · exact h1 h1'
              · exact hnb hb
              · exact hnbd hbd'
            rw [indicator_of_notMem hp]; simp [h1, h2]
          · have hp : (x₀, q) ∉ {p | P p} := by
              rintro (⟨h, _⟩ | ⟨_, (⟨_, h1', _⟩ | ⟨hnb, _⟩ | ⟨hnbd, _⟩)⟩)
              · exact htw h
              · exact h1 h1'
              · exact hnb hb
              · exact hnbd hbd'
            rw [indicator_of_notMem hp]; simp [h1, h2]
        simp_rw [hmul]
        rw [integral_prod_mul, show (fun _ : Noise Regime => (1 : ℝ)) = 1 from rfl,
          integral_indicator_one hmL]
        change E_aux ν birth death η f i (t - -Real.log x₀.1 / r) *
          E_aux ν birth death η f i (t - -Real.log x₀.1 / r) = _
        rw [← E_eq_E_aux ν birth death η f hfinite htw_le, sq]
      · simp only [hb, ↓reduceIte]
        by_cases hbd : ((x₀.2.1 : ℝ) < ((birth i : ℝ) + death i) / r)
        · have h1 : ∀ q : Noise Regime × Noise Regime, gP (x₀, q) = 1 := by
            intro q; dsimp only [gP]
            rw [indicator_of_mem (by
              dsimp only [mem_ofPred_eq, P]
              exact Or.inr ⟨htw, Or.inr (Or.inl ⟨hb, hbd⟩)⟩)]
            rfl
          simp [hbd, h1, integral_const]
        · simp only [hbd, ↓reduceIte]
          have hmS : MeasurableSet (noneSet x₀.2.2.2 (t - -Real.log x₀.1 / r)) :=
            hS_none.preimage (measurable_id.prodMk (measurable_const.prodMk measurable_const))
          have hfst : ∀ q : Noise Regime × Noise Regime,
              gP (x₀, q) =
              (noneSet x₀.2.2.2 (t - -Real.log x₀.1 / r)).indicator (fun _ => (1 : ℝ)) q.1 *
                (fun _ => (1 : ℝ)) q.2 := by
            intro q
            dsimp only [gP]
            rw [indicator_apply]
            simp only [mem_ofPred_eq, P, htw, hb, hbd, false_and, false_or, true_and,
              not_false_eq_true]
            by_cases h1 : q.1 ∈ noneSet x₀.2.2.2 (t - -Real.log x₀.1 / r) <;> simp [h1]
          trans ∫ q : Noise Regime × Noise Regime,
              (noneSet x₀.2.2.2 (t - -Real.log x₀.1 / r)).indicator (fun _ => (1 : ℝ)) q.1 *
                (fun _ : Noise Regime => (1 : ℝ)) q.2 ∂((noiseLaw ν).prod (noiseLaw ν))
          · exact integral_congr_ae (ae_of_all _ hfst)
          · rw [integral_prod_mul (f := (noneSet x₀.2.2.2 (t - -Real.log x₀.1 / r)).indicator
                (fun _ => (1 : ℝ))) (g := fun _ : Noise Regime => (1 : ℝ)),
              integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
              mul_one, show (fun _ : Noise Regime => (1 : ℝ)) = 1 from rfl,
              integral_indicator_one hmS]
            exact (E_eq_E_aux ν birth death η f hfinite htw_le).symm
  simp_rw [hinner]
  let G : unitInterval × unitInterval × unitInterval × Regime → ℝ := fun x₀ =>
    let w := -Real.log x₀.1 / r
    if t < w then (if ((x₀.2.2.1 : ℝ) < f) then 0 else 1)
    else if ((x₀.2.1 : ℝ) < (birth i : ℝ) / r) then E_aux ν birth death η f i (t - w) ^ 2
    else if ((x₀.2.1 : ℝ) < ((birth i : ℝ) + death i) / r) then 1
    else E_aux ν birth death η f x₀.2.2.2 (t - w)
  have hG_eq : ∀ x₀, (let w := -Real.log x₀.1 / r;
      if t < w then (if ((x₀.2.2.1 : ℝ) < f) then 0 else 1)
      else if ((x₀.2.1 : ℝ) < (birth i : ℝ) / r) then E ν birth death η f i (t - w) ^ 2
      else if ((x₀.2.1 : ℝ) < ((birth i : ℝ) + death i) / r) then 1
      else E ν birth death η f x₀.2.2.2 (t - w)) = G x₀ := by
    intro x₀
    dsimp only [G]
    by_cases htw : t < -Real.log x₀.1 / r
    · simp [htw]
    · have htw_le : 0 ≤ t - -Real.log x₀.1 / r := sub_nonneg.mpr (le_of_not_gt htw)
      simp only [htw, ↓reduceIte]
      split_ifs
      · rw [E_eq_E_aux ν birth death η f hfinite htw_le]
      · rfl
      · rw [E_eq_E_aux ν birth death η f hfinite htw_le]
  simp_rw [hG_eq]
  have hE_aux_meas := measurable_E_aux ν birth death η f hbirth hdeath
  have hG_meas : Measurable G := by
    have hu1 : Measurable fun x₀ : unitInterval × unitInterval × unitInterval × Regime =>
        (x₀.1 : ℝ) :=
      continuous_subtype_val.measurable.comp measurable_fst
    have hu2 : Measurable fun x₀ : unitInterval × unitInterval × unitInterval × Regime =>
        (x₀.2.1 : ℝ) :=
      continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd)
    have hu3 : Measurable fun x₀ : unitInterval × unitInterval × unitInterval × Regime =>
        (x₀.2.2.1 : ℝ) :=
      continuous_subtype_val.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have huj : Measurable fun x₀ : unitInterval × unitInterval × unitInterval × Regime =>
        x₀.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hw : Measurable fun x₀ : unitInterval × unitInterval × unitInterval × Regime =>
        -Real.log (x₀.1 : ℝ) / r :=
      (Real.measurable_log.comp hu1).neg.div_const r
    refine Measurable.ite (measurableSet_lt measurable_const hw)
      (Measurable.ite (measurableSet_lt hu3 measurable_const) measurable_const measurable_const)
      (Measurable.ite (measurableSet_lt hu2 measurable_const)
        ((hE_aux_meas.comp (measurable_const.prodMk (measurable_const.sub hw))).pow_const 2)
        (Measurable.ite (measurableSet_lt hu2 measurable_const) measurable_const
          (hE_aux_meas.comp (huj.prodMk (measurable_const.sub hw)))))
  have hG_bound : ∀ x₀, ‖G x₀‖ ≤ 1 := by
    intro x₀
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_le]
    have hE_aux_01 : ∀ j s, 0 ≤ E_aux ν birth death η f j s ∧ E_aux ν birth death η f j s ≤ 1 := by
      intro j s
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      calc (noiseLaw ν _).toReal ≤ (noiseLaw ν univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
        _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
    by_cases htw : t < -Real.log x₀.1 / r
    · simp only [htw, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [htw, ↓reduceIte]
      split_ifs
      · obtain ⟨h0, h1⟩ := hE_aux_01 i (t - -Real.log x₀.1 / r)
        constructor <;> nlinarith
      · norm_num
      · obtain ⟨h0, h1⟩ := hE_aux_01 x₀.2.2.2 (t - -Real.log x₀.1 / r)
        constructor <;> linarith
  have hG_int : Integrable G (vertexLaw ν) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ hG_bound)
  dsimp only [vertexLaw] at hG_int ⊢
  rw [integral_prod G hG_int]
  let H : ℝ → ℝ := fun w =>
    if t < w then 1 - (f : ℝ)
    else (birth i : ℝ) / r * E ν birth death η f i (t - w) ^ 2 +
      (death i : ℝ) / r + (η : ℝ) / r * Φ ν birth death f (t - w) η
  have houter : ∀ u₁ : unitInterval,
      (∫ y : unitInterval × unitInterval × Regime, G (u₁, y)
        ∂((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod ν))) =
      H (-Real.log u₁ / r) := by
    intro u₁
    let w := -Real.log u₁ / r
    by_cases htw : t < w
    · have hconst : ∀ y : unitInterval × unitInterval × Regime,
          G (u₁, y) = if (y.2.1 : ℝ) < f then 0 else 1 := by
        intro y; simp [G, w, htw]
      simp_rw [hconst]
      have hmeas_f : Measurable (fun y : unitInterval × unitInterval × Regime =>
          if (y.2.1 : ℝ) < f then (0 : ℝ) else 1) :=
        Measurable.ite (measurableSet_lt (continuous_subtype_val.measurable.comp
          (measurable_fst.comp measurable_snd)) measurable_const) measurable_const measurable_const
      have hint_f : Integrable (fun y : unitInterval × unitInterval × Regime =>
          if (y.2.1 : ℝ) < f then (0 : ℝ) else 1)
          ((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod ν)) :=
        Integrable.of_bound hmeas_f.aestronglyMeasurable 1
          (ae_of_all _ fun y => by split_ifs <;> norm_num)
      rw [integral_prod _ hint_f]
      have hinner_f : ∀ u₂ : unitInterval,
          (∫ z : unitInterval × Regime, (if (z.1 : ℝ) < f then (0 : ℝ) else 1)
            ∂((volume : Measure unitInterval).prod ν)) = 1 - (f : ℝ) := by
        intro u₂
        have hint_z : Integrable (fun z : unitInterval × Regime =>
            if (z.1 : ℝ) < f then (0 : ℝ) else (1 : ℝ))
            ((volume : Measure unitInterval).prod ν) :=
          Integrable.of_bound (Measurable.ite (measurableSet_lt
            (continuous_subtype_val.measurable.comp measurable_fst) measurable_const)
            measurable_const measurable_const).aestronglyMeasurable 1
            (ae_of_all _ fun z => by split_ifs <;> norm_num)
        rw [integral_prod _ hint_z]
        have hI : (fun u₃ : unitInterval => if (u₃ : ℝ) < f then (0 : ℝ) else (1 : ℝ)) =
            (Ici f).indicator (fun _ => (1 : ℝ)) := by
          ext u₃
          by_cases h : u₃ < f
          · simp [Subtype.coe_lt_coe.mpr h, notMem_Ici.mpr h]
          · simp [show ¬ ((u₃ : ℝ) < f) by simpa [Subtype.coe_lt_coe] using h,
              mem_Ici.mpr (le_of_not_gt h)]
        have hcon : ∀ x : unitInterval,
            (∫ _ : Regime, (if (x : ℝ) < f then (0 : ℝ) else 1) ∂ν) =
            if (x : ℝ) < f then 0 else 1 := fun x => by
          rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
        simp_rw [hcon]
        rw [hI, show (fun _ : unitInterval => (1 : ℝ)) = 1 from rfl,
          integral_indicator_one measurableSet_Ici, Measure.real_def, unitInterval.volume_Ici,
          ENNReal.toReal_ofReal (sub_nonneg.mpr f.2.2)]
      have hinner_f' : (∫ z : unitInterval × Regime,
          (if (z.1 : ℝ) < f then (0 : ℝ) else (1 : ℝ))
          ∂((volume : Measure unitInterval).prod ν)) = 1 - (f : ℝ) := hinner_f 0
      simp_rw [hinner_f']
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      dsimp only [H]
      simp only [show t < -Real.log ↑u₁ / r from htw, ↓reduceIte]
    · have htw_le : 0 ≤ t - w := sub_nonneg.mpr (le_of_not_gt htw)
      have hG_notw : ∀ y : unitInterval × unitInterval × Regime,
          G (u₁, y) = if (y.1 : ℝ) < (birth i : ℝ) / r then
              E ν birth death η f i (t - w) ^ 2
            else if (y.1 : ℝ) < ((birth i : ℝ) + death i) / r then 1
            else E ν birth death η f y.2.2 (t - w) := by
        intro y
        dsimp only [G]
        change (if t < w then _ else _) = _
        simp only [htw, ↓reduceIte]
        split_ifs
        · rw [E_eq_E_aux ν birth death η f hfinite htw_le]
        · rfl
        · rw [E_eq_E_aux ν birth death η f hfinite htw_le]
      simp_rw [hG_notw]
      have hmeas_E : Measurable (fun j : Regime => E ν birth death η f j (t - w)) := by
        convert hE_aux_meas.comp (measurable_id.prodMk measurable_const) using 1
        · ext j; exact E_eq_E_aux ν birth death η f hfinite htw_le
      have hint_y : Integrable (fun y : unitInterval × unitInterval × Regime =>
          if (y.1 : ℝ) < (birth i : ℝ) / r then E ν birth death η f i (t - w) ^ 2
          else if (y.1 : ℝ) < ((birth i : ℝ) + death i) / r then 1
          else E ν birth death η f y.2.2 (t - w))
          ((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod ν)) := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y => ?_)
        · refine (Measurable.ite (measurableSet_lt (continuous_subtype_val.measurable.comp
            measurable_fst) measurable_const) measurable_const
            (Measurable.ite (measurableSet_lt (continuous_subtype_val.measurable.comp
              measurable_fst) measurable_const) measurable_const
              (hmeas_E.comp (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_le]
          split_ifs
          · have h0 := E_nonneg ν birth death η f i (t - w)
            have h1 := E_le_one ν birth death η f i (t - w)
            exact ⟨by nlinarith, by nlinarith⟩
          · norm_num
          · exact ⟨by linarith [E_nonneg ν birth death η f y.2.2 (t - w)],
              E_le_one ν birth death η f y.2.2 (t - w)⟩
      rw [integral_prod _ hint_y]
      have hinner_u2 : ∀ u₂ : unitInterval,
          (∫ z : unitInterval × Regime,
            (if (u₂ : ℝ) < (birth i : ℝ) / r then E ν birth death η f i (t - w) ^ 2
             else if (u₂ : ℝ) < ((birth i : ℝ) + death i) / r then 1
             else E ν birth death η f z.2 (t - w))
            ∂((volume : Measure unitInterval).prod ν)) =
          (if (u₂ : ℝ) < (birth i : ℝ) / r then E ν birth death η f i (t - w) ^ 2
           else if (u₂ : ℝ) < ((birth i : ℝ) + death i) / r then 1
           else Φ ν birth death f (t - w) η) := by
        intro u₂
        split_ifs
        · simp [integral_const]
        · simp [integral_const]
        · have hint_z : Integrable (fun z : unitInterval × Regime =>
              E ν birth death η f z.2 (t - w))
              ((volume : Measure unitInterval).prod ν) :=
            Integrable.of_bound (hmeas_E.comp measurable_snd).aestronglyMeasurable 1
              (ae_of_all _ fun z => by
                rw [Real.norm_eq_abs, abs_le]
                exact ⟨by linarith [E_nonneg ν birth death η f z.2 (t - w)],
                  E_le_one ν birth death η f z.2 (t - w)⟩)
          rw [integral_prod_symm _ hint_z]
          simp [Φ, integral_const]
      simp_rw [hinner_u2]
      have hI₁ : (∫ u₂ : unitInterval,
          if (u₂ : ℝ) < (birth i : ℝ) / r then E ν birth death η f i (t - w) ^ 2
          else if (u₂ : ℝ) < ((birth i : ℝ) + death i) / r then 1
          else Φ ν birth death f (t - w) η) =
          (birth i : ℝ) / r * E ν birth death η f i (t - w) ^ 2 +
          (death i : ℝ) / r + (η : ℝ) / r * Φ ν birth death f (t - w) η := by
        let c₁ := E ν birth death η f i (t - w) ^ 2
        let c₃ := Φ ν birth death f (t - w) η
        let h_le_r : (birth i : ℝ) ≤ r := by
          dsimp [r]; linarith [NNReal.coe_nonneg (death i), NNReal.coe_nonneg η]
        let a : unitInterval := ⟨(birth i : ℝ) / r,
          div_nonneg (NNReal.coe_nonneg _) hr.le,
          div_le_one_of_le₀ h_le_r hr.le⟩
        let b : unitInterval := ⟨((birth i : ℝ) + death i) / r,
          div_nonneg (by positivity) hr.le,
          div_le_one_of_le₀ (by dsimp [r]; linarith [NNReal.coe_nonneg η]) hr.le⟩
        have hsplit : (fun u₂ : unitInterval =>
            if (u₂ : ℝ) < (birth i : ℝ) / r then c₁
            else if (u₂ : ℝ) < ((birth i : ℝ) + death i) / r then (1 : ℝ)
            else c₃) =
            fun u₂ => (Iio a).indicator (fun _ => c₁) u₂ +
              (Ico a b).indicator (fun _ => (1 : ℝ)) u₂ +
              (Ici b).indicator (fun _ => c₃) u₂ := by
          ext u₂
          have ha : (u₂ : ℝ) < (birth i : ℝ) / r ↔ u₂ ∈ Iio a := Iff.rfl
          have hb : (u₂ : ℝ) < ((birth i : ℝ) + death i) / r ↔ u₂ ∈ Iio b := Iff.rfl
          have hab : a ≤ b := by
            change (birth i : ℝ) / r ≤ ((birth i : ℝ) + death i) / r
            exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (death i).2) hr.le
          by_cases h1 : u₂ < a <;> by_cases h2 : u₂ < b
          · simp [ha, h1, h2, not_le.mpr h1, not_le.mpr h2]
          · exfalso; exact h2 (lt_of_lt_of_le h1 hab)
          · simp [ha, hb, h1, h2, le_of_not_gt h1, not_le.mpr h2]
          · simp [ha, hb, h1, h2, le_of_not_gt h1, le_of_not_gt h2]
        rw [hsplit, integral_add, integral_add]
        · rw [integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ico,
            integral_indicator measurableSet_Ici, setIntegral_const, setIntegral_const,
            setIntegral_const]
          simp only [Measure.real_def, unitInterval.volume_Iio, unitInterval.volume_Ico,
            unitInterval.volume_Ici]
          have hba : (b : ℝ) - (a : ℝ) = (death i : ℝ) / r := by
            dsimp [a, b]; ring
          have h1b : 1 - (b : ℝ) = (η : ℝ) / r := by
            dsimp [b, r]; field_simp; ring
          rw [ENNReal.toReal_ofReal a.2.1,
            ENNReal.toReal_ofReal (by rw [hba]; exact div_nonneg (death i).2 hr.le),
            ENNReal.toReal_ofReal (by rw [h1b]; exact div_nonneg η.2 hr.le),
            hba, h1b]
          simp [smul_eq_mul, a, c₁, c₃]
        · exact Integrable.indicator (integrable_const _) measurableSet_Iio
        · exact Integrable.indicator (integrable_const _) measurableSet_Ico
        · exact (Integrable.indicator (integrable_const _) measurableSet_Iio).add
            (Integrable.indicator (integrable_const _) measurableSet_Ico)
        · exact Integrable.indicator (integrable_const _) measurableSet_Ici
      rw [hI₁]
      simp [H, w, htw]
  simp_rw [houter]
  have hH_meas : Measurable H := by
    have hE_meas : Measurable (fun w : ℝ => E_aux ν birth death η f i (t - w)) :=
      hE_aux_meas.comp (measurable_const.prodMk (measurable_const.sub measurable_id))
    have hΦ_meas : Measurable (fun w : ℝ =>
        ∫ j, E_aux ν birth death η f j (t - w) ∂ν) :=
      (hE_aux_meas.comp
        (measurable_snd.prodMk (measurable_const.sub
          measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable
    have hΦ_eq : (fun w => if t < w then 1 - (f : ℝ)
        else (birth i : ℝ) / r * E ν birth death η f i (t - w) ^ 2 +
          (death i : ℝ) / r + (η : ℝ) / r * Φ ν birth death f (t - w) η) =
        fun w => if t < w then 1 - (f : ℝ)
        else (birth i : ℝ) / r * E_aux ν birth death η f i (t - w) ^ 2 +
          (death i : ℝ) / r + (η : ℝ) / r * ∫ j, E_aux ν birth death η f j (t - w) ∂ν := by
      ext w
      by_cases htw : t < w
      · simp [htw]
      · have htw_le : 0 ≤ t - w := sub_nonneg.mpr (le_of_not_gt htw)
        simp only [htw, ↓reduceIte, E_eq_E_aux ν birth death η f hfinite htw_le, Φ]
    dsimp only [H]
    rw [hΦ_eq]
    exact Measurable.ite (measurableSet_Ioi : MeasurableSet (Ioi t)) measurable_const
      ((((measurable_const.mul (hE_meas.pow_const 2)).add measurable_const).add
        (measurable_const.mul hΦ_meas)))
  rw [integral_unitInterval_exp_wait hr hH_meas]
  have hsplit_Ioi : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := Ioc_disjoint_Ioi_same
  have hint_Ioc : IntegrableOn (fun w => r * Real.exp (-r * w) * H w) (Ioc 0 t) := by
    refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
    refine Integrable.of_bound ?_ r ?_
    · exact ((measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id))).mul hH_meas).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with w ⟨hw0, hwt⟩
      have hexp : 0 ≤ Real.exp (-r * w) ∧ Real.exp (-r * w) ≤ 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
      have hH_b : 0 ≤ H w ∧ H w ≤ 1 := by
        dsimp only [H]
        split_ifs with htw
        · exact ⟨sub_nonneg.mpr f.2.2, by linarith [f.2.1]⟩
        · have htw_le : 0 ≤ t - w := sub_nonneg.mpr (le_of_not_gt htw)
          have hE0 := E_nonneg ν birth death η f i (t - w)
          have hE1 := E_le_one ν birth death η f i (t - w)
          have hΦ0 : 0 ≤ Φ ν birth death f (t - w) η :=
            integral_nonneg fun j => E_nonneg ν birth death η f j (t - w)
          have hΦ1 : Φ ν birth death f (t - w) η ≤ 1 := by
            calc ∫ j, E ν birth death η f j (t - w) ∂ν
                ≤ ∫ _ : Regime, (1 : ℝ) ∂ν := by
                  refine integral_mono_of_nonneg
                    (ae_of_all _ fun j => E_nonneg ν birth death η f j (t - w))
                    (integrable_const 1)
                    (ae_of_all _ fun j => E_le_one ν birth death η f j (t - w))
              _ = 1 := by simp
          constructor
          · positivity
          · calc (birth i : ℝ) / r * E ν birth death η f i (t - w) ^ 2 +
                  (death i : ℝ) / r + (η : ℝ) / r * Φ ν birth death f (t - w) η
                ≤ (birth i : ℝ) / r * 1 + (death i : ℝ) / r + (η : ℝ) / r * 1 := by
                  gcongr; nlinarith
              _ = 1 := by dsimp [r]; field_simp
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le)
        hH_b.1)]
      calc ((birth i : ℝ) + death i + η) * Real.exp (-r * w) * H w
          = r * (Real.exp (-r * w) * H w) := by dsimp [r]; ring
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left (by nlinarith [hexp.1, hexp.2, hH_b.1, hH_b.2]) hr.le
        _ = r := mul_one r
  have hint_Ioi : IntegrableOn (fun w => r * Real.exp (-r * w) * H w) (Ioi t) := by
    have h1 := (integrableOn_Ioi_exp_mul hr t).mul_const (1 - (f : ℝ))
    refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_)
    dsimp only [H]
    simp only [show t < w from hw, ↓reduceIte]
    rfl
  rw [hsplit_Ioi, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi, add_comm]
  congr 1
  · have hIoi_eq : (∫ w in Ioi t, r * Real.exp (-r * w) * H w) =
        ∫ w in Ioi t, (r * Real.exp (-r * w)) * (1 - (f : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      dsimp only [H]; simp only [show t < w from hw, ↓reduceIte]
    rw [hIoi_eq, integral_mul_const, integral_Ioi_exp_mul hr t]
  · refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
    have hnot : ¬ t < w := not_lt.mpr hw.2
    dsimp only [H]
    simp only [hnot, ↓reduceIte]
    have hr0 : r ≠ 0 := hr.ne'
    dsimp only [r]
    field_simp
    ring_nf

private lemma E_renewal_eq_sub {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    {i : Regime} {t : ℝ} (ht : 0 ≤ t) (hr : 0 < (birth i : ℝ) + death i + η) :
    let r : ℝ := birth i + death i + η
    E ν birth death η f i t = Real.exp (-r * t) * ((1 - (f : ℝ)) +
      ∫ s in (0 : ℝ)..t, Real.exp (r * s) *
        ((death i : ℝ) + birth i * E ν birth death η f i s ^ 2 +
          η * Φ ν birth death f s η)) := by
  intro r
  rw [E_renewal_eq ν birth death η f hbirth hdeath hfinite ht hr]
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  have h1 : (∫ w in Ioc 0 t, Real.exp (-r * w) *
      ((death i : ℝ) + birth i * E ν birth death η f i (t - w) ^ 2 +
        η * Φ ν birth death f (t - w) η)) =
      ∫ w in (0 : ℝ)..t, Real.exp (-r * w) *
        ((death i : ℝ) + birth i * E ν birth death η f i (t - w) ^ 2 +
          η * Φ ν birth death f (t - w) η) :=
    (intervalIntegral.integral_of_le ht).symm
  rw [h1]
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun s => Real.exp (-r * (t - s)) *
      ((death i : ℝ) + birth i * E ν birth death η f i s ^ 2 + η * Φ ν birth death f s η)) t
  simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
  rw [hsub]
  dsimp only [r]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [show -r * (t - s) = -r * t + r * s by ring, Real.exp_add]
  ring

private lemma E_continuousOn {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g) (i : Regime) :
    ContinuousOn (E ν birth death η f i) (Ici 0) := by
  by_cases hr : (birth i : ℝ) + death i + η = 0
  · exact continuousOn_const.congr fun t _ => E_eq_of_rate_zero ν birth death η f hr t
  · have hrpos : 0 < (birth i : ℝ) + death i + η :=
      lt_of_le_of_ne (by positivity) (Ne.symm hr)
    let r : ℝ := birth i + death i + η
    let ψ_aux : ℝ → ℝ := fun s => Real.exp (r * s) *
      ((death i : ℝ) + birth i * E_aux ν birth death η f i s ^ 2 +
        η * ∫ j, E_aux ν birth death η f j s ∂ν)
    have hE_aux_meas := measurable_E_aux ν birth death η f hbirth hdeath
    have hψ_meas : Measurable ψ_aux := by
      have hEm : Measurable (fun s => E_aux ν birth death η f i s) :=
        hE_aux_meas.comp (measurable_const.prodMk measurable_id)
      have hΦm : Measurable (fun s => ∫ j, E_aux ν birth death η f j s ∂ν) :=
        (hE_aux_meas.comp
          (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable
      exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        ((measurable_const.add (measurable_const.mul (hEm.pow_const 2))).add
          (measurable_const.mul hΦm))
    have hψ_int : ∀ a b : ℝ, IntervalIntegrable ψ_aux volume a b := by
      intro a b
      refine IntegrableOn.intervalIntegrable ?_
      change IntegrableOn ψ_aux (Icc (min a b) (max a b)) volume
      refine Integrable.of_bound hψ_meas.aestronglyMeasurable (Real.exp (r * max a b) * r) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs_le : s ≤ max a b := hs.2
      have hE_aux_01 : ∀ j, 0 ≤ E_aux ν birth death η f j s ∧ E_aux ν birth death η f j s ≤ 1 := by
        intro j
        refine ⟨ENNReal.toReal_nonneg, ?_⟩
        calc (noiseLaw ν _).toReal ≤ (noiseLaw ν univ).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
          _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
      have hΦ_b : 0 ≤ (∫ j, E_aux ν birth death η f j s ∂ν) ∧
          (∫ j, E_aux ν birth death η f j s ∂ν) ≤ 1 := by
        constructor
        · exact integral_nonneg fun j => (hE_aux_01 j).1
        · calc ∫ j, E_aux ν birth death η f j s ∂ν
              ≤ ∫ _ : Regime, (1 : ℝ) ∂ν :=
                integral_mono_of_nonneg (ae_of_all _ fun j => (hE_aux_01 j).1)
                  (integrable_const 1) (ae_of_all _ fun j => (hE_aux_01 j).2)
            _ = 1 := by simp
      have hrate : 0 ≤ (death i : ℝ) + birth i * E_aux ν birth death η f i s ^ 2 +
            η * ∫ j, E_aux ν birth death η f j s ∂ν ∧
          (death i : ℝ) + birth i * E_aux ν birth death η f i s ^ 2 +
            η * ∫ j, E_aux ν birth death η f j s ∂ν ≤ r := by
        obtain ⟨h0, h1⟩ := hE_aux_01 i
        have hΦ0 := hΦ_b.1
        have hΦ1 := hΦ_b.2
        have hsq1 : E_aux ν birth death η f i s ^ 2 ≤ 1 := by nlinarith
        constructor
        · positivity
        · calc (death i : ℝ) + birth i * E_aux ν birth death η f i s ^ 2 +
                η * ∫ j, E_aux ν birth death η f j s ∂ν
              ≤ (death i : ℝ) + birth i * 1 + η * 1 :=
                add_le_add (add_le_add_right
                  (mul_le_mul_of_nonneg_left hsq1 (NNReal.coe_nonneg (birth i))) (death i : ℝ))
                  (mul_le_mul_of_nonneg_left hΦ1 (NNReal.coe_nonneg η))
            _ = r := by dsimp [r]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hrate.1)]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hrpos.le))
        hrate.2 hrate.1 (Real.exp_pos _).le
    have hcont_prim : Continuous (fun t => ∫ s in (0 : ℝ)..t, ψ_aux s) :=
      intervalIntegral.continuous_primitive hψ_int 0
    have hcont_exp : Continuous (fun t => Real.exp (-r * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hcont_rhs : Continuous (fun t => Real.exp (-r * t) *
        ((1 - (f : ℝ)) + ∫ s in (0 : ℝ)..t, ψ_aux s)) :=
      hcont_exp.mul (continuous_const.add hcont_prim)
    refine hcont_rhs.continuousOn.congr ?_
    intro t ht
    rw [E_renewal_eq_sub ν birth death η f hbirth hdeath hfinite ht hrpos]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : 0 ≤ s := by
      rw [uIcc_of_le ht] at hs
      exact hs.1
    dsimp only [ψ_aux, r]
    simp only [E_eq_E_aux ν birth death η f hfinite hs0, Φ]

private lemma Phi_continuousOn {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g) :
    ContinuousOn (fun t => Φ ν birth death f t η) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u t hu
  have hE_aux_meas := measurable_E_aux ν birth death η f hbirth hdeath
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => by
      have hm : Measurable (fun j => E ν birth death η f j (u n)) := by
        convert hE_aux_meas.comp (measurable_id.prodMk measurable_const) using 1
        · ext j; exact E_eq_E_aux ν birth death η f hfinite (u n).2
      exact hm.aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun j => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [E_nonneg ν birth death η f j (u n)],
        E_le_one ν birth death η f j (u n)⟩)
    (ae_of_all _ fun j => ?_)
  have hc := (E_continuousOn ν birth death η f hbirth hdeath hfinite j).domRestrict
  exact (hc.tendsto t).comp hu

private lemma E_hasDerivWithinAt {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (i : Regime) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (E ν birth death η f i)
      ((death i : ℝ) - ((birth i : ℝ) + death i + η) * E ν birth death η f i t +
        birth i * E ν birth death η f i t ^ 2 + η * Φ ν birth death f t η) (Ici 0) t := by
  by_cases hr : (birth i : ℝ) + death i + η = 0
  · have hb0 : (birth i : ℝ) = 0 := by
      have := NNReal.coe_nonneg (birth i)
      have := NNReal.coe_nonneg (death i)
      have := NNReal.coe_nonneg η
      linarith
    have hd0 : (death i : ℝ) = 0 := by
      have := NNReal.coe_nonneg (birth i)
      have := NNReal.coe_nonneg (death i)
      have := NNReal.coe_nonneg η
      linarith
    have hη0 : (η : ℝ) = 0 := by
      have := NNReal.coe_nonneg (birth i)
      have := NNReal.coe_nonneg (death i)
      have := NNReal.coe_nonneg η
      linarith
    have h0 : (death i : ℝ) - ((birth i : ℝ) + death i + η) * E ν birth death η f i t +
        birth i * E ν birth death η f i t ^ 2 + η * Φ ν birth death f t η = 0 := by
      simp [hb0, hd0, hη0]
    rw [h0]
    exact (hasDerivWithinAt_const t (Ici 0) (1 - (f : ℝ))).congr
      (fun s _ => E_eq_of_rate_zero ν birth death η f hr s)
      (E_eq_of_rate_zero ν birth death η f hr t)
  · have hrpos : 0 < (birth i : ℝ) + death i + η :=
      lt_of_le_of_ne (by positivity) (Ne.symm hr)
    let r : ℝ := birth i + death i + η
    let ψ : ℝ → ℝ := fun s => Real.exp (r * s) *
      ((death i : ℝ) + birth i * E ν birth death η f i s ^ 2 + η * Φ ν birth death f s η)
    have hE_cont := E_continuousOn ν birth death η f hbirth hdeath hfinite i
    have hΦ_cont := Phi_continuousOn ν birth death η f hbirth hdeath hfinite
    have hψ_cont : ContinuousOn ψ (Ici 0) := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      exact (continuousOn_const.add (continuousOn_const.mul (hE_cont.pow 2))).add
        (continuousOn_const.mul hΦ_cont)
    have hprim_deriv : HasDerivWithinAt (fun s => ∫ u in (0 : ℝ)..s, ψ u) (ψ t) (Ici 0) t := by
      have hint_s : ∀ s ∈ Ici (0 : ℝ), IntervalIntegrable ψ volume 0 s := fun s hs =>
        (hψ_cont.mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hcont_at : ContinuousWithinAt ψ (Ici 0) t := hψ_cont t ht
      by_cases ht0 : t = 0
      · subst ht0
        exact intervalIntegral.integral_hasDerivWithinAt_right (hint_s 0 ht)
          ((hψ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici 0).filter_mono
            (nhdsWithin_mono 0 Ioi_subset_Ici_self))
          (hcont_at.mono Ioi_subset_Ici_self)
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hnhds : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds htpos
        have hsm : StronglyMeasurableAtFilter ψ (𝓝 t) volume := by
          rw [← nhdsWithin_eq_nhds.mpr hnhds]
          exact hψ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t
        exact (intervalIntegral.integral_hasDerivAt_right (hint_s t ht) hsm
          (hcont_at.continuousAt hnhds)).hasDerivWithinAt
    have hexp_deriv : HasDerivWithinAt (fun s => Real.exp (-r * s))
        (-r * Real.exp (-r * t)) (Ici 0) t := by
      have hd : HasDerivAt (fun s => Real.exp (-r * s)) (Real.exp (-r * t) * (-r * 1)) t :=
        ((hasDerivAt_id t).const_mul (-r)).exp
      rw [show Real.exp (-r * t) * (-r * 1) = -r * Real.exp (-r * t) by ring] at hd
      exact hd.hasDerivWithinAt
    have hprod_deriv : HasDerivWithinAt
        (fun s => Real.exp (-r * s) * ((1 - (f : ℝ)) + ∫ u in (0 : ℝ)..s, ψ u))
        ((-r * Real.exp (-r * t)) * ((1 - (f : ℝ)) + ∫ u in (0 : ℝ)..t, ψ u) +
          Real.exp (-r * t) * ψ t) (Ici 0) t :=
      hexp_deriv.mul (hprim_deriv.const_add (1 - (f : ℝ)))
    have heq_on : ∀ s ∈ Ici (0 : ℝ),
        E ν birth death η f i s =
        Real.exp (-r * s) * ((1 - (f : ℝ)) + ∫ u in (0 : ℝ)..s, ψ u) :=
      fun s hs => E_renewal_eq_sub ν birth death η f hbirth hdeath hfinite hs hrpos
    have hprod_eq := hprod_deriv.congr heq_on (heq_on t ht)
    convert hprod_eq using 1
    have hEt := E_renewal_eq_sub ν birth death η f hbirth hdeath hfinite ht hrpos
    dsimp only [ψ]
    rw [← mul_assoc, ← Real.exp_add, show -r * t + r * t = 0 by ring, Real.exp_zero, one_mul]
    rw [mul_assoc, ← heq_on t ht]
    dsimp only [r]
    ring

private lemma E_riccati {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (hη : η = 0) (hf : (f : ℝ) = 1) (i : Regime) {t : ℝ} (ht : 0 ≤ t)
    (hbd : birth i ≠ death i) :
    E ν birth death η f i t =
      (death i : ℝ) * (1 - Real.exp (-(((birth i : ℝ) - death i) * t))) /
        ((birth i : ℝ) - death i * Real.exp (-(((birth i : ℝ) - death i) * t))) := by
  let b : ℝ := birth i
  let d : ℝ := death i
  have hb0 : 0 ≤ b := NNReal.coe_nonneg _
  have hd0 : 0 ≤ d := NNReal.coe_nonneg _
  have hne : b ≠ d := fun h => hbd (NNReal.coe_injective h)
  let denom : ℝ → ℝ := fun s => b - d * Real.exp (-((b - d) * s))
  have hdenom_ne : ∀ s ≥ 0, denom s ≠ 0 := by
    intro s hs
    dsimp only [denom]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hexp : 1 ≤ Real.exp (-((b - d) * s)) :=
        Real.one_le_exp (by nlinarith)
      have : b < d * Real.exp (-((b - d) * s)) := by nlinarith
      linarith
    · have hexp : Real.exp (-((b - d) * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have : d * Real.exp (-((b - d) * s)) < b := by nlinarith
      linarith
  let g : ℝ → ℝ := fun s => d * (1 - Real.exp (-((b - d) * s))) / denom s
  have hg_deriv : ∀ s ≥ 0, HasDerivAt g (d - (b + d) * g s + b * g s ^ 2) s := by
    intro s hs
    have hd1 : HasDerivAt (fun x => Real.exp (-((b - d) * x)))
        (Real.exp (-((b - d) * s)) * (-(b - d) * 1)) s := by
      have hd0 := ((hasDerivAt_id s).const_mul (d - b)).exp
      rw [show (fun x => Real.exp ((d - b) * id x)) = fun x => Real.exp (-((b - d) * x)) by
        ext x; simp only [id_eq]; ring_nf] at hd0
      rw [show Real.exp (-((b - d) * s)) * (-(b - d) * 1) =
        Real.exp ((d - b) * id s) * ((d - b) * 1) by simp only [id_eq]; ring_nf]
      exact hd0
    have hd_num : HasDerivAt (fun x => d * (1 - Real.exp (-((b - d) * x))))
        (d * (0 - Real.exp (-((b - d) * s)) * (-(b - d) * 1))) s :=
      HasDerivAt.const_mul d ((hasDerivAt_const s 1).sub hd1)
    have hd_den : HasDerivAt denom (0 - d * (Real.exp (-((b - d) * s)) * (-(b - d) * 1))) s :=
      (hasDerivAt_const s b).sub (HasDerivAt.const_mul d hd1)
    have hq := hd_num.div hd_den (hdenom_ne s hs)
    convert hq using 1
    dsimp only [g, denom]
    have hne_d := hdenom_ne s hs
    dsimp only [denom] at hne_d
    field_simp
    ring
  let K : ℝ := 3 * b + d + 1
  have hK : 0 < K := by positivity
  let h : ℝ → ℝ := fun s => E ν birth death η f i s - g s
  let φ : ℝ → ℝ := fun s => h s ^ 2 * Real.exp (-2 * K * s)
  have hE_cont := E_continuousOn ν birth death η f hbirth hdeath hfinite i
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuousOn_of_forall_continuousAt fun s hs => (hg_deriv s hs).continuousAt
  have h_cont : ContinuousOn h (Ici 0) := hE_cont.sub hg_cont
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    ((h_cont.mono Icc_subset_Ici_self).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hφ_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt φ
      (2 * h s ^ 2 * Real.exp (-2 * K * s) * (b * (E ν birth death η f i s + g s) - (b + d) - K))
      (Ico 0 t) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hEd := E_hasDerivWithinAt ν birth death η f hbirth hdeath hfinite i hs0
    have hEd' : HasDerivWithinAt (E ν birth death η f i)
        (d - (b + d) * E ν birth death η f i s + b * E ν birth death η f i s ^ 2)
        (Ici 0) s := by
      convert hEd using 1
      simp [hη, b, d]
    have hh : HasDerivWithinAt h
        ((b * (E ν birth death η f i s + g s) - (b + d)) * h s) (Ici 0) s := by
      convert hEd'.sub (hg_deriv s hs0).hasDerivWithinAt using 1
      dsimp only [h]
      ring
    have hsq : HasDerivWithinAt (fun x => h x ^ 2)
        (2 * h s * ((b * (E ν birth death η f i s + g s) - (b + d)) * h s)) (Ici 0) s := by
      convert hh.mul hh using 1
      · ext x; simp [pow_two]
      · ring
    have hexp : HasDerivWithinAt (fun x => Real.exp (-2 * K * x))
        (Real.exp (-2 * K * s) * (-2 * K * 1)) (Ici 0) s :=
      (((hasDerivAt_id s).const_mul (-2 * K)).exp).hasDerivWithinAt
    have hprod := (hsq.mono (fun _ (hx : _ ∈ Ico 0 t) => hx.1)).mul
      (hexp.mono (fun _ (hx : _ ∈ Ico 0 t) => hx.1))
    convert hprod using 1
    ring
  have hφ_nonpos : ∀ s ∈ Ico 0 t,
      2 * h s ^ 2 * Real.exp (-2 * K * s) *
        (b * (E ν birth death η f i s + g s) - (b + d) - K) ≤ 0 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hg01 : 0 ≤ g s ∧ g s ≤ 1 := by
      dsimp only [g, denom]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hexp : 1 ≤ Real.exp (-((b - d) * s)) := Real.one_le_exp (by nlinarith)
        have hden : b - d * Real.exp (-((b - d) * s)) < 0 := by nlinarith
        have hnum : d * (1 - Real.exp (-((b - d) * s))) ≤ 0 := by nlinarith
        constructor
        · exact div_nonneg_of_nonpos hnum hden.le
        · rw [div_le_one_of_neg hden]; nlinarith
      · have hexp : Real.exp (-((b - d) * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hden : 0 < b - d * Real.exp (-((b - d) * s)) := by nlinarith
        have hnum : 0 ≤ d * (1 - Real.exp (-((b - d) * s))) := by nlinarith
        constructor
        · exact div_nonneg hnum hden.le
        · rw [div_le_one hden]; nlinarith
    have hE0 := E_nonneg ν birth death η f i s
    have hE1 := E_le_one ν birth death η f i s
    have hcoeff : b * (E ν birth death η f i s + g s) - (b + d) - K ≤ 0 := by
      dsimp only [K]
      nlinarith [hg01.1, hg01.2]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le) hcoeff
  have hanti : AntitoneOn φ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hφ_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact ((hφ_deriv s ⟨hs.1.le, hs.2⟩).differentiableWithinAt.differentiableAt
        (Ico_mem_nhds hs.1 hs.2)).differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [((hφ_deriv s ⟨hs.1.le, hs.2⟩).hasDerivAt (Ico_mem_nhds hs.1 hs.2)).deriv]
      exact hφ_nonpos s ⟨hs.1.le, hs.2⟩
  have hφt_le : φ t ≤ φ 0 := hanti (⟨le_refl 0, ht⟩) (⟨ht, le_refl t⟩) ht
  have hφ0 : φ 0 = 0 := by
    have hE0 := E_zero ν birth death η f i
    have hg0 : g 0 = 0 := by simp [g]
    simp [φ, h, hE0, hf, hg0]
  have hφt_nonneg : 0 ≤ φ t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hφt_eq : φ t = 0 := le_antisymm (hφt_le.trans hφ0.le) hφt_nonneg
  have hht_sq : h t ^ 2 = 0 := (mul_eq_zero.mp hφt_eq).resolve_right (Real.exp_pos _).ne'
  have hht : h t = 0 := sq_eq_zero_iff.mp hht_sq
  exact sub_eq_zero.mp hht

private abbrev CodedSample := Unit ⊕ (Bool × (Σ n : ℕ, Fin n → ℝ))

private def encodeSample : Sample → CodedSample
  | none => Sum.inl ()
  | some (b, h) => Sum.inr (b, ⟨h.length, fun k => h.getD k.val 0⟩)

private def joinVec {m k : ℕ} (l : Fin m → ℝ) (a : ℝ) (r : Fin k → ℝ) :
    Fin (m + 1 + k) → ℝ :=
  fun idx =>
    if h1 : idx.val < m then l ⟨idx.val, h1⟩
    else if h2 : idx.val = m then a
    else r ⟨idx.val - (m + 1), by have hlt : idx.val < m + 1 + k := idx.isLt; omega⟩

private def joinCoded (a : ℝ) : CodedSample → CodedSample → CodedSample
  | Sum.inl (), r => r
  | l, Sum.inl () => l
  | Sum.inr (b, ⟨m, l⟩), Sum.inr (c, ⟨k, r⟩) =>
      Sum.inr (b && c, ⟨m + 1 + k, joinVec l a r⟩)

private def markShiftCoded : CodedSample → CodedSample
  | Sum.inl () => Sum.inl ()
  | Sum.inr (_, v) => Sum.inr (false, v)

private lemma encodeSample_joinSamples (a : ℝ) (l r : Sample) :
    encodeSample (joinSamples a l r) = joinCoded a (encodeSample l) (encodeSample r) := by
  cases l with
  | none => cases r <;> rfl
  | some p =>
    cases r with
    | none => rfl
    | some q =>
      rcases p with ⟨b, l⟩
      rcases q with ⟨c, r⟩
      simp only [joinSamples, encodeSample, joinCoded]
      congr 2
      have hlen : (l ++ [a] ++ r).length = l.length + 1 + r.length := by
        simp [List.length_append]; ring
      refine Sigma.ext hlen ?_
      refine (Fin.heq_fun_iff hlen).mpr fun idx => ?_
      simp only [joinVec]
      by_cases h1 : idx.val < l.length
      · simp only [h1, ↓reduceDIte]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : idx.val = l.length
        · simp only [h2]
          simp [List.getD_eq_getElem?_getD, List.append_assoc]
        · simp only [h2]
          simp only [List.getD_eq_getElem?_getD, List.append_assoc]
          rw [List.getElem?_append_right (by omega : l.length ≤ idx.val)]
          cases h4 : idx.val - l.length with
          | zero => omega
          | succ j =>
            have hj : j = idx.val - (l.length + 1) := by omega
            simp [hj]

private lemma encodeSample_markShift (s : Sample) :
    encodeSample (markShift s) = markShiftCoded (encodeSample s) := by
  cases s with
  | none => rfl
  | some p => rcases p with ⟨b, h⟩; rfl

private lemma measurable_sigma_mk (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun k => Fin k → ℝ) n) :=
  fun _ hs => (MeasurableSpace.measurableSet_iInf.mp hs) n

private lemma measurable_coded_out {α : Type*} [MeasurableSpace α]
    (f₀ : Unit → α) (f₁ : Bool → ∀ n : ℕ, (Fin n → ℝ) → α)
    (hf₁ : ∀ b n, Measurable (f₁ b n)) :
    Measurable (Sum.elim f₀ (fun p : Bool × (Σ n : ℕ, Fin n → ℝ) => f₁ p.1 p.2.1 p.2.2)) := by
  refine Measurable.sumElim (measurable_of_countable f₀) ?_
  intro s hs
  have heq : (fun p : Bool × (Σ n : ℕ, Fin n → ℝ) => f₁ p.1 p.2.1 p.2.2) ⁻¹' s =
      ({false} ×ˢ {sg : Σ n : ℕ, Fin n → ℝ | f₁ false sg.1 sg.2 ∈ s}) ∪
      ({true} ×ˢ {sg : Σ n : ℕ, Fin n → ℝ | f₁ true sg.1 sg.2 ∈ s}) := by
    ext ⟨b, sg⟩
    cases b <;> simp
  rw [heq]
  have hsg : ∀ b : Bool, MeasurableSet {sg : Σ n : ℕ, Fin n → ℝ | f₁ b sg.1 sg.2 ∈ s} := by
    intro b
    exact MeasurableSpace.measurableSet_iInf.mpr fun n => hs.preimage (hf₁ b n)
  exact ((measurableSet_singleton false).prod (hsg false)).union
    ((measurableSet_singleton true).prod (hsg true))

private lemma measurable_coded_inl_singleton :
    MeasurableSet ({Sum.inl ()} : Set CodedSample) := by
  have heq : ({Sum.inl ()} : Set CodedSample) =
      (Sum.elim (fun _ => true) (fun _ => false)) ⁻¹' {true} := by
    ext x; rcases x with ⟨⟩ | ⟨b, sg⟩ <;> simp
  rw [heq]
  exact (measurableSet_singleton true).preimage
    (Measurable.sumElim measurable_const measurable_const)

private lemma measurable_markShiftCoded : Measurable markShiftCoded := by
  classical
  have hrec : markShiftCoded =
      Sum.elim (fun _ => Sum.inl ())
        (fun p : Bool × (Σ n : ℕ, Fin n → ℝ) => Sum.inr (false, p.2)) := by
    ext x; rcases x with ⟨⟩ | ⟨b, sg⟩ <;> rfl
  rw [hrec]
  refine measurable_coded_out _ (fun _ n v => (Sum.inr (false, ⟨n, v⟩) : CodedSample))
    (fun _ n => ?_)
  exact measurable_inr.comp (measurable_const.prodMk (measurable_sigma_mk n))

private lemma measurable_joinCoded :
    Measurable (fun p : ℝ × CodedSample × CodedSample => joinCoded p.1 p.2.1 p.2.2) := by
  classical
  intro s hs
  let isR : CodedSample → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let getB : CodedSample → Bool := Sum.elim (fun _ => false) Prod.fst
  let getN : CodedSample → ℕ := Sum.elim (fun _ => 0) (fun p => p.2.1)
  let getV (n : ℕ) : CodedSample → Fin n → ℝ :=
    Sum.elim (fun _ => 0) (fun p => if h : p.2.1 = n then h ▸ p.2.2 else 0)
  have hisR : Measurable isR := Measurable.sumElim measurable_const measurable_const
  have hgetB : Measurable getB :=
    measurable_coded_out _ (fun b _ _ => b) (fun _ _ => measurable_const)
  have hgetN : Measurable getN :=
    measurable_coded_out _ (fun _ n _ => n) (fun _ _ => measurable_const)
  have hgetV : ∀ n, Measurable (getV n) := fun n =>
    measurable_coded_out _ (fun _ n' v => if h : n' = n then h ▸ v else 0) fun _ n' => by
      by_cases h : n' = n
      · subst h; simp only [↓reduceDIte]; exact measurable_id
      · simp [h, measurable_const]
  let A₀ : Set (ℝ × CodedSample × CodedSample) :=
    {p | p.2.1 = Sum.inl () ∧ p.2.2 ∈ s}
  let A₁ : Set (ℝ × CodedSample × CodedSample) :=
    {p | p.2.2 = Sum.inl () ∧ p.2.1 ∈ s}
  let A₂ (b c : Bool) (m k : ℕ) : Set (ℝ × CodedSample × CodedSample) :=
    {p | ∃ l : Fin m → ℝ, ∃ r : Fin k → ℝ,
      p.2.1 = Sum.inr (b, ⟨m, l⟩) ∧ p.2.2 = Sum.inr (c, ⟨k, r⟩) ∧
      (Sum.inr (b && c, ⟨m + 1 + k, joinVec l p.1 r⟩) : CodedSample) ∈ s}
  have heq : (fun p : ℝ × CodedSample × CodedSample => joinCoded p.1 p.2.1 p.2.2) ⁻¹' s =
      A₀ ∪ A₁ ∪ ⋃ (b : Bool) (c : Bool) (m : ℕ) (k : ℕ), A₂ b c m k := by
    ext ⟨a, x, y⟩
    simp only [mem_preimage, mem_union, mem_iUnion, mem_ofPred_eq, A₀, A₁, A₂]
    rcases x with ⟨⟩ | ⟨b, ⟨m, l⟩⟩ <;> rcases y with ⟨⟩ | ⟨c, ⟨k, r⟩⟩
    · simp [joinCoded]
    · simp [joinCoded]
    · simp [joinCoded]
    · simp only [joinCoded, reduceCtorEq, false_and, false_or]
      constructor
      · intro h; exact ⟨b, c, m, k, l, r, rfl, rfl, h⟩
      · rintro ⟨b', c', m', k', l', r', h1, h2, h3⟩
        rcases Prod.mk.inj (Sum.inr.inj h1) with ⟨rfl, h1'⟩
        rcases Prod.mk.inj (Sum.inr.inj h2) with ⟨rfl, h2'⟩
        rcases Sigma.ext_iff.mp h1' with ⟨rfl, h1''⟩
        rcases Sigma.ext_iff.mp h2' with ⟨rfl, h2''⟩
        cases h1''; cases h2''
        exact h3
  rw [heq]
  have hA₀ : MeasurableSet A₀ :=
    (measurable_coded_inl_singleton.preimage (measurable_fst.comp measurable_snd)).inter
      (hs.preimage (measurable_snd.comp measurable_snd))
  have hA₁ : MeasurableSet A₁ :=
    (measurable_coded_inl_singleton.preimage (measurable_snd.comp measurable_snd)).inter
      (hs.preimage (measurable_fst.comp measurable_snd))
  refine (hA₀.union hA₁).union (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun c =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k => ?_)
  let T : Set (ℝ × (Fin m → ℝ) × (Fin k → ℝ)) :=
    {q | (Sum.inr (b && c, ⟨m + 1 + k, joinVec q.2.1 q.1 q.2.2⟩) : CodedSample) ∈ s}
  have hT : MeasurableSet T := by
    have hjv : Measurable (fun q : ℝ × (Fin m → ℝ) × (Fin k → ℝ) =>
        joinVec q.2.1 q.1 q.2.2) := by
      refine measurable_pi_iff.mpr fun idx => ?_
      dsimp only [joinVec]
      split_ifs
      · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
      · exact measurable_fst
      · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have hmap : Measurable (fun q : ℝ × (Fin m → ℝ) × (Fin k → ℝ) =>
        (Sum.inr (b && c, ⟨m + 1 + k, joinVec q.2.1 q.1 q.2.2⟩) : CodedSample)) :=
      measurable_inr.comp (measurable_const.prodMk
        ((measurable_sigma_mk (m + 1 + k)).comp hjv))
    exact hs.preimage hmap
  let proj : ℝ × CodedSample × CodedSample → ℝ × (Fin m → ℝ) × (Fin k → ℝ) :=
    fun p => (p.1, getV m p.2.1, getV k p.2.2)
  have hproj : Measurable proj :=
    measurable_fst.prodMk (((hgetV m).comp (measurable_fst.comp measurable_snd)).prodMk
      ((hgetV k).comp (measurable_snd.comp measurable_snd)))
  let inL : Set (ℝ × CodedSample × CodedSample) :=
    {p | isR p.2.1 = true ∧ getB p.2.1 = b ∧ getN p.2.1 = m}
  let inR : Set (ℝ × CodedSample × CodedSample) :=
    {p | isR p.2.2 = true ∧ getB p.2.2 = c ∧ getN p.2.2 = k}
  have hinL : MeasurableSet inL := by
    convert
      (((measurableSet_singleton true).preimage (hisR.comp (measurable_fst.comp
        measurable_snd))).inter
        ((measurableSet_singleton b).preimage (hgetB.comp (measurable_fst.comp
          measurable_snd)))).inter
        ((measurableSet_singleton m).preimage (hgetN.comp (measurable_fst.comp measurable_snd)))
    ext p; simp [inL, and_assoc]
  have hinR : MeasurableSet inR := by
    convert
      (((measurableSet_singleton true).preimage (hisR.comp (measurable_snd.comp
        measurable_snd))).inter
        ((measurableSet_singleton c).preimage (hgetB.comp (measurable_snd.comp
          measurable_snd)))).inter
        ((measurableSet_singleton k).preimage (hgetN.comp (measurable_snd.comp measurable_snd)))
    ext p; simp [inR, and_assoc]
  have hA2 : A₂ b c m k = (inL ∩ inR) ∩ (proj ⁻¹' T) := by
    ext ⟨a, x, y⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, A₂, inL, inR, proj, T]
    rcases x with ⟨⟩ | ⟨bx, ⟨mx, lx⟩⟩ <;> rcases y with ⟨⟩ | ⟨cy, ⟨ky, ry⟩⟩
    · simp [isR]
    · simp [isR]
    · simp [isR]
    · simp only [isR, getB, getN, getV, Sum.elim_inr, true_and]
      constructor
      · rintro ⟨l, r, h1, h2, h3⟩
        rcases Prod.mk.inj (Sum.inr.inj h1) with ⟨rfl, h1'⟩
        rcases Prod.mk.inj (Sum.inr.inj h2) with ⟨rfl, h2'⟩
        rcases Sigma.ext_iff.mp h1' with ⟨rfl, h1''⟩
        rcases Sigma.ext_iff.mp h2' with ⟨rfl, h2''⟩
        cases h1''; cases h2''
        refine ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_⟩
        simpa using h3
      · rintro ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, h⟩
        refine ⟨lx, ry, rfl, rfl, ?_⟩
        simpa using h
  rw [hA2]
  exact (hinL.inter hinR).inter (hT.preimage hproj)

private abbrev CodedOptSample := Unit ⊕ CodedSample

private def encodeOptSample : Option Sample → CodedOptSample
  | none => Sum.inl ()
  | some g => Sum.inr (encodeSample g)

private def joinOptCoded (a : ℝ) : CodedOptSample → CodedOptSample → CodedOptSample
  | Sum.inr l, Sum.inr r => Sum.inr (joinCoded a l r)
  | _, _ => Sum.inl ()

private def markShiftOptCoded : CodedOptSample → CodedOptSample
  | Sum.inl () => Sum.inl ()
  | Sum.inr g => Sum.inr (markShiftCoded g)

private lemma encodeOptSample_join (a : ℝ) (l r : Option Sample) :
    encodeOptSample (match l, r with
      | some l', some r' => some (joinSamples a l' r')
      | _, _ => none) =
      joinOptCoded a (encodeOptSample l) (encodeOptSample r) := by
  cases l <;> cases r <;> simp [encodeOptSample, joinOptCoded, encodeSample_joinSamples]

private lemma encodeOptSample_markShift (o : Option Sample) :
    encodeOptSample (o.map markShift) = markShiftOptCoded (encodeOptSample o) := by
  cases o <;> simp [encodeOptSample, markShiftOptCoded, encodeSample_markShift]

private lemma measurable_markShiftOptCoded : Measurable markShiftOptCoded := by
  have hrec : markShiftOptCoded =
      Sum.elim (fun _ => Sum.inl ()) (fun g => Sum.inr (markShiftCoded g)) := by
    ext x; rcases x with ⟨⟩ | g <;> rfl
  rw [hrec]
  exact Measurable.sumElim (measurable_of_countable _)
    (measurable_inr.comp measurable_markShiftCoded)

private lemma measurable_joinOptCoded :
    Measurable (fun p : ℝ × CodedOptSample × CodedOptSample =>
      joinOptCoded p.1 p.2.1 p.2.2) := by
  classical
  intro s hs
  let S : Set (ℝ × CodedSample × CodedSample) :=
    {q | (Sum.inr (joinCoded q.1 q.2.1 q.2.2) : CodedOptSample) ∈ s}
  have hS : MeasurableSet S := hs.preimage (measurable_inr.comp measurable_joinCoded)
  let isR : CodedOptSample → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let getC : CodedOptSample → CodedSample := Sum.elim (fun _ => Sum.inl ()) id
  have hisR : Measurable isR := Measurable.sumElim measurable_const measurable_const
  have hgetC : Measurable getC := Measurable.sumElim (measurable_of_countable _) measurable_id
  let P : Set (ℝ × CodedOptSample × CodedOptSample) :=
    {p | isR p.2.1 = true ∧ isR p.2.2 = true}
  have hP : MeasurableSet P := by
    convert ((measurableSet_singleton true).preimage (hisR.comp (measurable_fst.comp
      measurable_snd))).inter
      ((measurableSet_singleton true).preimage (hisR.comp (measurable_snd.comp measurable_snd)))
    ext p; simp [P]
  let proj : ℝ × CodedOptSample × CodedOptSample → ℝ × CodedSample × CodedSample :=
    fun p => (p.1, getC p.2.1, getC p.2.2)
  have hproj : Measurable proj :=
    measurable_fst.prodMk ((hgetC.comp (measurable_fst.comp measurable_snd)).prodMk
      (hgetC.comp (measurable_snd.comp measurable_snd)))
  have heq : (fun p : ℝ × CodedOptSample × CodedOptSample =>
      joinOptCoded p.1 p.2.1 p.2.2) ⁻¹' s =
      (P ∩ proj ⁻¹' S) ∪ (if (Sum.inl () : CodedOptSample) ∈ s then Pᶜ else ∅) := by
    ext ⟨a, x, y⟩
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · simp [joinOptCoded, P, isR]
    · simp [joinOptCoded, P, isR]
    · simp [joinOptCoded, P, isR]
    · simp [joinOptCoded, P, isR, proj, S, getC]
  rw [heq]
  exact (hP.inter (hS.preimage hproj)).union
    (by split_ifs <;> [exact hP.compl; exact MeasurableSet.empty])

private lemma measurable_truncatedSample_coded {Regime : Type*} [MeasurableSpace Regime]
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (hbirth : Measurable birth) (hdeath : Measurable death) :
    ∀ d v : ℕ, Measurable (fun p : Noise Regime × Regime × ℝ =>
      encodeOptSample (truncatedSample birth death η f p.1 d v p.2.1 p.2.2))
  | 0, _ => measurable_const
  | d + 1, v => by
    classical
    have ih1 := measurable_truncatedSample_coded birth death η f hbirth hdeath d (2 * v + 1)
    have ih2 := measurable_truncatedSample_coded birth death η f hbirth hdeath d (2 * v + 2)
    let u_proj : Noise Regime × Regime × ℝ → unitInterval × unitInterval × unitInterval × Regime :=
      fun p => p.1 v
    have hu : Measurable u_proj := (measurable_pi_apply v).comp measurable_fst
    have hi : Measurable (fun p : Noise Regime × Regime × ℝ => p.2.1) :=
      measurable_fst.comp measurable_snd
    have ht : Measurable (fun p : Noise Regime × Regime × ℝ => p.2.2) :=
      measurable_snd.comp measurable_snd
    have hbirth_p : Measurable (fun p : Noise Regime × Regime × ℝ => (birth p.2.1 : ℝ)) :=
      measurable_coe_nnreal_real.comp (hbirth.comp hi)
    have hdeath_p : Measurable (fun p : Noise Regime × Regime × ℝ => (death p.2.1 : ℝ)) :=
      measurable_coe_nnreal_real.comp (hdeath.comp hi)
    let r : Noise Regime × Regime × ℝ → ℝ :=
      fun p => (birth p.2.1 : ℝ) + death p.2.1 + η
    have hr : Measurable r := (hbirth_p.add hdeath_p).add measurable_const
    let u1 : Noise Regime × Regime × ℝ → ℝ :=
      fun p => ((p.1 v).1 : ℝ)
    have hu1 : Measurable u1 :=
      measurable_subtype_coe.comp (measurable_fst.comp hu)
    let w : Noise Regime × Regime × ℝ → ℝ :=
      fun p => -Real.log (u1 p) / r p
    have hw : Measurable w := ((Real.measurable_log.comp hu1).neg).div hr
    let rem : Noise Regime × Regime × ℝ → ℝ := fun p => p.2.2 - w p
    have hrem : Measurable rem := ht.sub hw
    have hu21 : Measurable (fun p : Noise Regime × Regime × ℝ => ((p.1 v).2.1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp hu))
    have hu221 : Measurable (fun p : Noise Regime × Regime × ℝ => ((p.1 v).2.2.1 : ℝ)) :=
      measurable_subtype_coe.comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hu)))
    have hu222 : Measurable (fun p : Noise Regime × Regime × ℝ => (p.1 v).2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hu))
    have hcond1 : MeasurableSet {p : Noise Regime × Regime × ℝ | r p = 0 ∨ p.2.2 < w p} :=
      (measurableSet_eq_fun hr measurable_const).union (measurableSet_lt ht hw)
    have hcond2 : MeasurableSet
        {p : Noise Regime × Regime × ℝ | ((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / r p} :=
      measurableSet_lt hu21 (hbirth_p.div hr)
    have hcond3 : MeasurableSet
        {p : Noise Regime × Regime × ℝ |
          ((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) / r p} :=
      measurableSet_lt hu21 ((hbirth_p.add hdeath_p).div hr)
    have hbranch1 : Measurable (fun p : Noise Regime × Regime × ℝ =>
        encodeOptSample (some (if ((p.1 v).2.2.1 : ℝ) < f then some (true, []) else none))) := by
      have hite : (fun p : Noise Regime × Regime × ℝ =>
          encodeOptSample (some (if ((p.1 v).2.2.1 : ℝ) < f then some (true, []) else none))) =
          fun p => if ((p.1 v).2.2.1 : ℝ) < f then encodeOptSample (some (some (true, [])))
            else encodeOptSample (some none) := by
        ext p; split_ifs <;> rfl
      rw [hite]
      exact Measurable.ite (measurableSet_lt hu221 measurable_const)
        measurable_const measurable_const
    have hbranch2 : Measurable (fun p : Noise Regime × Regime × ℝ =>
        joinOptCoded (rem p)
          (encodeOptSample (truncatedSample birth death η f p.1 d (2 * v + 1) p.2.1 (rem p)))
          (encodeOptSample (truncatedSample birth death η f p.1 d (2 * v + 2) p.2.1 (rem p)))) := by
      have hp1 : Measurable (fun p : Noise Regime × Regime × ℝ => (p.1, p.2.1, rem p)) :=
        measurable_fst.prodMk (hi.prodMk hrem)
      exact measurable_joinOptCoded.comp (hrem.prodMk ((ih1.comp hp1).prodMk (ih2.comp hp1)))
    have hbranch4 : Measurable (fun p : Noise Regime × Regime × ℝ =>
        markShiftOptCoded (encodeOptSample
          (truncatedSample birth death η f p.1 d (2 * v + 1) (p.1 v).2.2.2 (rem p)))) := by
      have hp2 : Measurable (fun p : Noise Regime × Regime × ℝ =>
          (p.1, (p.1 v).2.2.2, rem p)) :=
        measurable_fst.prodMk (hu222.prodMk hrem)
      exact measurable_markShiftOptCoded.comp (ih1.comp hp2)
    have hfun : (fun p : Noise Regime × Regime × ℝ =>
        encodeOptSample (truncatedSample birth death η f p.1 (d + 1) v p.2.1 p.2.2)) =
        fun p => if r p = 0 ∨ p.2.2 < w p then
          encodeOptSample (some (if ((p.1 v).2.2.1 : ℝ) < f then some (true, []) else none))
        else if ((p.1 v).2.1 : ℝ) < (birth p.2.1 : ℝ) / r p then
          joinOptCoded (rem p)
            (encodeOptSample (truncatedSample birth death η f p.1 d (2 * v + 1) p.2.1 (rem p)))
            (encodeOptSample (truncatedSample birth death η f p.1 d (2 * v + 2) p.2.1 (rem p)))
        else if ((p.1 v).2.1 : ℝ) < ((birth p.2.1 : ℝ) + death p.2.1) / r p then
          encodeOptSample (some none)
        else
          markShiftOptCoded (encodeOptSample
            (truncatedSample birth death η f p.1 d (2 * v + 1) (p.1 v).2.2.2 (rem p))) := by
      ext p
      dsimp only [truncatedSample, r, w, rem, u1]
      by_cases h1 : (birth p.2.1 : ℝ) + death p.2.1 + η = 0 ∨
          p.2.2 < -Real.log ↑(p.1 v).1 / ((birth p.2.1 : ℝ) + death p.2.1 + η)
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : ↑(p.1 v).2.1 < ↑(birth p.2.1) / ((birth p.2.1 : ℝ) + death p.2.1 + η)
        · simp only [h2, ↓reduceIte]
          exact encodeOptSample_join _ _ _
        · simp only [h2, ↓reduceIte]
          by_cases h3 : ↑(p.1 v).2.1 <
              (↑(birth p.2.1) + ↑(death p.2.1)) / ((birth p.2.1 : ℝ) + death p.2.1 + η)
          · simp only [h3, ↓reduceIte]
          · simp only [h3, ↓reduceIte]
            exact encodeOptSample_markShift _
    rw [hfun]
    exact Measurable.ite hcond1 hbranch1
      (Measurable.ite hcond2 hbranch2 (Measurable.ite hcond3 measurable_const hbranch4))

private lemma measurable_coded_true_vec (n : ℕ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    MeasurableSet {x : CodedSample |
      ∃ v : Fin n → ℝ, x = Sum.inr (true, ⟨n, v⟩) ∧ v ∈ A} := by
  let isR : CodedSample → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let getB : CodedSample → Bool := Sum.elim (fun _ => false) Prod.fst
  let getN : CodedSample → ℕ := Sum.elim (fun _ => 0) (fun p => p.2.1)
  let getV : CodedSample → Fin n → ℝ :=
    Sum.elim (fun _ => 0) (fun p => if h : p.2.1 = n then h ▸ p.2.2 else 0)
  have hisR : Measurable isR := Measurable.sumElim measurable_const measurable_const
  have hgetB : Measurable getB :=
    measurable_coded_out _ (fun b _ _ => b) (fun _ _ => measurable_const)
  have hgetN : Measurable getN :=
    measurable_coded_out _ (fun _ k _ => k) (fun _ _ => measurable_const)
  have hgetV : Measurable getV :=
    measurable_coded_out _ (fun _ k v => if h : k = n then h ▸ v else 0) fun _ k => by
      by_cases h : k = n
      · subst h; simp only [↓reduceDIte]; exact measurable_id
      · simp [h, measurable_const]
  have heq : {x : CodedSample | ∃ v : Fin n → ℝ, x = Sum.inr (true, ⟨n, v⟩) ∧ v ∈ A} =
      {x | isR x = true} ∩ {x | getB x = true} ∩ {x | getN x = n} ∩ (getV ⁻¹' A) := by
    ext x
    rcases x with ⟨⟩ | ⟨b, ⟨k, v⟩⟩
    · simp [isR]
    · simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, isR, getB, getN, getV, Sum.elim_inr]
      constructor
      · rintro ⟨v', h1, hv'⟩
        rcases Prod.mk.inj (Sum.inr.inj h1) with ⟨rfl, h2⟩
        rcases Sigma.ext_iff.mp h2 with ⟨rfl, h3⟩
        cases h3
        refine ⟨⟨⟨trivial, rfl⟩, rfl⟩, ?_⟩
        simpa using hv'
      · rintro ⟨⟨⟨_, rfl⟩, rfl⟩, hv⟩
        exact ⟨v, rfl, by simpa using hv⟩
  rw [heq]
  exact (((measurableSet_singleton true).preimage hisR).inter
    ((measurableSet_singleton true).preimage hgetB)).inter
    ((measurableSet_singleton n).preimage hgetN) |>.inter (hA.preimage hgetV)

private lemma nullMeasurable_sampledGenealogy_event {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (i : Regime) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    NullMeasurableSet {u | ∃ h : List ℝ, h.length = n ∧
      sampledGenealogy birth death η f i t u = some (true, h) ∧
      (fun k : Fin n => h.getD k.val 0) ∈ A} (noiseLaw ν) := by
  let S : Set CodedSample :=
    {x | ∃ v : Fin n → ℝ, x = Sum.inr (true, ⟨n, v⟩) ∧ v ∈ A}
  have hS : MeasurableSet S := measurable_coded_true_vec n hA
  let T : Set CodedOptSample :=
    {y | Sum.elim (fun _ => False) (· ∈ S) y}
  have hT : MeasurableSet T :=
    measurableSet_setOfPred.mpr (Measurable.sumElim measurable_const (measurable_mem.mpr hS))
  let U : Set (Noise Regime) := ⋃ d : ℕ,
    {u | encodeOptSample (truncatedSample birth death η f u d 0 i t) ∈ T}
  have hU : MeasurableSet U := MeasurableSet.iUnion fun d =>
    hT.preimage ((measurable_truncatedSample_coded birth death η f hbirth hdeath d 0).comp
      (measurable_id.prodMk (measurable_const : Measurable (fun _ : Noise Regime => (i, t)))))
  refine ⟨U, hU, ?_⟩
  filter_upwards [hfinite i t ht] with u hu
  simp only [mem_ofPred_eq, mem_iUnion, U, T, S]
  constructor
  · rintro ⟨h, hlen, hsg, hmem⟩
    rcases hu with ⟨d, g, hd⟩
    have hsg_eq : sampledGenealogy birth death η f i t u = g := by
      have hex : ∃ g' d', truncatedSample birth death η f u d' 0 i t = some g' := ⟨g, d, hd⟩
      simp only [sampledGenealogy, hex, ↓reduceDIte]
      have hch := hex.choose_spec
      rcases hch with ⟨d', hd'⟩
      have h1 := truncatedSample_mono birth death η f u (Nat.le_add_right d d') 0 i t hd
      have h2 := truncatedSample_mono birth death η f u (Nat.le_add_left d' d) 0 i t hd'
      exact Option.some.inj (h2.symm.trans h1)
    subst hsg_eq
    refine ⟨d, ?_⟩
    rw [hd]
    simp only [encodeOptSample, Sum.elim_inr, encodeSample, hsg]
    refine ⟨fun k => h.getD k.val 0, ?_, hmem⟩
    subst hlen
    rfl
  · rintro ⟨d, hdT⟩
    cases htr : truncatedSample birth death η f u d 0 i t with
    | none => rw [htr] at hdT; simp [encodeOptSample] at hdT
    | some g =>
      have hsg_eq : sampledGenealogy birth death η f i t u = g := by
        have hex : ∃ g' d', truncatedSample birth death η f u d' 0 i t = some g' := ⟨g, d, htr⟩
        simp only [sampledGenealogy, hex, ↓reduceDIte]
        rcases hex.choose_spec with ⟨d', hd'⟩
        have h1 := truncatedSample_mono birth death η f u (Nat.le_add_right d d') 0 i t htr
        have h2 := truncatedSample_mono birth death η f u (Nat.le_add_left d' d) 0 i t hd'
        exact Option.some.inj (h2.symm.trans h1)
      rw [htr] at hdT
      simp only [encodeOptSample, Sum.elim_inr] at hdT
      rcases hdT with ⟨v, hv, hvA⟩
      cases g with
      | none => simp [encodeSample] at hv
      | some p =>
        rcases p with ⟨b, h⟩
        simp only [encodeSample] at hv
        rcases Prod.mk.inj (Sum.inr.inj hv) with ⟨rfl, hσ⟩
        rcases Sigma.ext_iff.mp hσ with ⟨hlen, hfn⟩
        dsimp only at hlen hfn
        subst hlen
        refine ⟨h, rfl, hsg_eq, ?_⟩
        convert hvA using 1
        ext k
        exact congr_fun (eq_of_heq hfn) k

private lemma observedLaw_apply {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (i : Regime) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    observedLaw ν birth death η f i t n A =
      noiseLaw ν {u | ∃ h : List ℝ, h.length = n ∧
        sampledGenealogy birth death η f i t u = some (true, h) ∧
        (fun k : Fin n => h.getD k.val 0) ∈ A} := by
  let R : Set (Noise Regime) :=
    {u | ∃ h : List ℝ, h.length = n ∧ sampledGenealogy birth death η f i t u = some (true, h)}
  let mapFn : Noise Regime → Fin n → ℝ :=
    fun u k => ((sampledGenealogy birth death η f i t u).getD (false, [])).2.getD k.val 0
  have hR_null : NullMeasurableSet R (noiseLaw ν) := by
    simpa [R] using nullMeasurable_sampledGenealogy_event ν birth death η f hbirth hdeath
      hfinite i t ht n MeasurableSet.univ
  have hmap_null : NullMeasurable mapFn ((noiseLaw ν).restrict R) := by
    intro B hB
    have hEB : NullMeasurableSet (R ∩ mapFn ⁻¹' B) (noiseLaw ν) := by
      have heq : R ∩ mapFn ⁻¹' B = {u | ∃ h : List ℝ, h.length = n ∧
          sampledGenealogy birth death η f i t u = some (true, h) ∧
          (fun k : Fin n => h.getD k.val 0) ∈ B} := by
        ext u
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, R, mapFn]
        constructor
        · rintro ⟨⟨h, hlen, hsg⟩, hB'⟩
          refine ⟨h, hlen, hsg, ?_⟩
          simpa [hsg] using hB'
        · rintro ⟨h, hlen, hsg, hB'⟩
          refine ⟨⟨h, hlen, hsg⟩, ?_⟩
          simpa [hsg] using hB'
      rw [heq]
      exact nullMeasurable_sampledGenealogy_event ν birth death η f hbirth hdeath
        hfinite i t ht n hB
    have hEB_res : NullMeasurableSet (R ∩ mapFn ⁻¹' B) ((noiseLaw ν).restrict R) := by
      rcases hEB with ⟨U, hU, hUeq⟩
      exact ⟨U, hU, hUeq.filter_mono (ae_mono Measure.restrict_le_self)⟩
    have hRc_res : NullMeasurableSet (Rᶜ ∩ mapFn ⁻¹' B) ((noiseLaw ν).restrict R) := by
      refine NullMeasurableSet.of_null ?_
      refine measure_mono_null inter_subset_left ?_
      exact ae_iff.mp (ae_restrict_mem₀ hR_null)
    have hunion : mapFn ⁻¹' B = (R ∩ mapFn ⁻¹' B) ∪ (Rᶜ ∩ mapFn ⁻¹' B) := by
      ext u; by_cases hu : u ∈ R <;> simp [hu]
    rw [hunion]
    exact hEB_res.union hRc_res
  have hmap_ae : AEMeasurable mapFn ((noiseLaw ν).restrict R) := hmap_null.aemeasurable
  dsimp only [observedLaw]
  rw [Measure.map_apply₀ hmap_ae hA.nullMeasurableSet]
  rw [Measure.restrict_apply₀ (hmap_null hA)]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, R, mapFn]
  constructor
  · rintro ⟨hB, h, hlen, hsg⟩
    refine ⟨h, hlen, hsg, ?_⟩
    simpa [hsg] using hB
  · rintro ⟨h, hlen, hsg, hB⟩
    refine ⟨?_, h, hlen, hsg⟩
    simpa [hsg] using hB

private lemma eqOn_of_withDensity_eq (n : ℕ) {t : ℝ} (_ht : 0 < t)
    {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁_cont : ContinuousOn g₁ {x : Fin n → ℝ | ∀ k, x k ∈ Icc 0 t})
    (hg₂_cont : ContinuousOn g₂ {x : Fin n → ℝ | ∀ k, x k ∈ Icc 0 t})
    (hg₁_nn : ∀ x, (∀ k, x k ∈ Icc 0 t) → 0 ≤ g₁ x)
    (hg₂_nn : ∀ x, (∀ k, x k ∈ Icc 0 t) → 0 ≤ g₂ x)
    (heq : (volume.restrict {x : Fin n → ℝ | ∀ k, x k ∈ Ioo 0 t}).withDensity
        (fun x => ENNReal.ofReal (g₁ x)) =
      (volume.restrict {x : Fin n → ℝ | ∀ k, x k ∈ Ioo 0 t}).withDensity
        (fun x => ENNReal.ofReal (g₂ x))) :
    ∀ x, (∀ k, x k ∈ Ioo 0 t) → g₁ x = g₂ x := by
  let U : Set (Fin n → ℝ) := {x | ∀ k, x k ∈ Ioo 0 t}
  have hU_open : IsOpen U := by
    have heqU : U = Set.pi univ (fun _ : Fin n => Ioo (0 : ℝ) t) := by
      ext x; simp [U]
    rw [heqU]
    exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hU_sub : U ⊆ {x : Fin n → ℝ | ∀ k, x k ∈ Icc 0 t} :=
    fun _ hx k => Ioo_subset_Icc_self (hx k)
  suffices hle : ∀ (f₁ f₂ : (Fin n → ℝ) → ℝ),
      ContinuousOn f₁ {x | ∀ k, x k ∈ Icc 0 t} →
      ContinuousOn f₂ {x | ∀ k, x k ∈ Icc 0 t} →
      (∀ x, (∀ k, x k ∈ Icc 0 t) → 0 ≤ f₁ x) →
      (∀ x, (∀ k, x k ∈ Icc 0 t) → 0 ≤ f₂ x) →
      (volume.restrict U).withDensity (fun x => ENNReal.ofReal (f₁ x)) =
        (volume.restrict U).withDensity (fun x => ENNReal.ofReal (f₂ x)) →
      ∀ x ∈ U, f₁ x ≤ f₂ x by
    intro x hx
    exact le_antisymm (hle g₁ g₂ hg₁_cont hg₂_cont hg₁_nn hg₂_nn heq x hx)
      (hle g₂ g₁ hg₂_cont hg₁_cont hg₂_nn hg₁_nn heq.symm x hx)
  intro f₁ f₂ hf₁ hf₂ hf₁_nn hf₂_nn hdens x hx
  by_contra hlt
  push Not at hlt
  set δ := (f₁ x - f₂ x) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hf₁x_pos : 0 < f₁ x - δ := by
    have hf₂x := hf₂_nn x (hU_sub hx)
    dsimp [δ]; linarith
  have hf₁_at : ContinuousAt f₁ x := (hf₁.mono hU_sub).continuousAt (hU_open.mem_nhds hx)
  have hf₂_at : ContinuousAt f₂ x := (hf₂.mono hU_sub).continuousAt (hU_open.mem_nhds hx)
  have hnhds : ∀ᶠ y in 𝓝 x, y ∈ U ∧ f₂ y < f₂ x + δ ∧ f₁ x - δ < f₁ y :=
    (Filter.eventually_mem_set.mpr (hU_open.mem_nhds hx)).and
      ((hf₂_at.eventually (gt_mem_nhds (by linarith))).and
        (hf₁_at.eventually (lt_mem_nhds (by linarith))))
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hr, hball⟩
  let B := Metric.ball x r
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_sub : B ⊆ U := fun y hy => (hball hy).1
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume x hr
  have hB_lt_top : volume B < ⊤ := MeasureTheory.measure_ball_lt_top
  have h1 := congrArg (fun μ => μ B) hdens
  rw [withDensity_apply _ hB_meas, withDensity_apply _ hB_meas,
    Measure.restrict_restrict hB_meas, inter_eq_self_of_subset_left hB_sub] at h1
  have hlow : ENNReal.ofReal (f₁ x - δ) * volume B ≤
      ∫⁻ y in B, ENNReal.ofReal (f₁ y) ∂volume := by
    calc ENNReal.ofReal (f₁ x - δ) * volume B
        = ∫⁻ _ in B, ENNReal.ofReal (f₁ x - δ) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in B, ENNReal.ofReal (f₁ y) ∂volume := by
          refine setLIntegral_mono' hB_meas fun y hy => ?_
          exact ENNReal.ofReal_le_ofReal (le_of_lt (hball hy).2.2)
  have hhigh : ∫⁻ y in B, ENNReal.ofReal (f₂ y) ∂volume ≤
      ENNReal.ofReal (f₂ x + δ) * volume B := by
    calc ∫⁻ y in B, ENNReal.ofReal (f₂ y) ∂volume
        ≤ ∫⁻ _ in B, ENNReal.ofReal (f₂ x + δ) ∂volume := by
          refine setLIntegral_mono' hB_meas fun y hy => ?_
          exact ENNReal.ofReal_le_ofReal (le_of_lt (hball hy).2.1)
      _ = ENNReal.ofReal (f₂ x + δ) * volume B := by rw [setLIntegral_const]
  have hstrict : ENNReal.ofReal (f₂ x + δ) * volume B <
      ENNReal.ofReal (f₁ x - δ) * volume B :=
    ENNReal.mul_lt_mul_left hB_pos.ne' hB_lt_top.ne
      ((ENNReal.ofReal_lt_ofReal_iff hf₁x_pos).mpr (by dsimp [δ]; linarith))
  exact absurd (hlow.trans_eq h1) (not_le_of_gt (hhigh.trans_lt hstrict))

private lemma D_zero_nil {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (D : Regime → ℝ → List ℝ → ℝ) (hD : IsLikelihood ν birth death η f D) (i : Regime) :
    D i 0 [] = (f : ℝ) := by
  have hmeas := congrArg (fun μ => μ (univ : Set (Fin 0 → ℝ))) (hD.2.2 i 0 0 le_rfl)
  rw [observedLaw_apply ν birth death η f hbirth hdeath hfinite i 0 le_rfl 0 MeasurableSet.univ]
    at hmeas
  have hU : {x : Fin 0 → ℝ | ∀ k, x k ∈ Ioo (0 : ℝ) 0} = univ := by
    ext x; simp
  rw [hU, Measure.restrict_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hmeas
  have hrhs : ∫⁻ x : Fin 0 → ℝ, ENNReal.ofReal (D i 0 (List.ofFn x)) ∂volume =
      ENNReal.ofReal (D i 0 []) := by
    have hconst : (fun x : Fin 0 → ℝ => ENNReal.ofReal (D i 0 (List.ofFn x))) =
        fun _ => ENNReal.ofReal (D i 0 []) := by
      ext x; simp [List.ofFn_zero]
    rw [hconst, lintegral_const, volume_pi, Measure.pi_univ,
      Fintype.prod_empty, mul_one]
  rw [hrhs] at hmeas
  have hlhs : noiseLaw ν {u | ∃ h : List ℝ, h.length = 0 ∧
      sampledGenealogy birth death η f i 0 u = some (true, h) ∧
      (fun k : Fin 0 => h.getD k.val 0) ∈ (univ : Set (Fin 0 → ℝ))} =
      ENNReal.ofReal (f : ℝ) := by
    have hset : {u | ∃ h : List ℝ, h.length = 0 ∧
        sampledGenealogy birth death η f i 0 u = some (true, h) ∧
        (fun k : Fin 0 => h.getD k.val 0) ∈ (univ : Set (Fin 0 → ℝ))} =ᵐ[noiseLaw ν]
        {u | ((u 0).2.2.1 : ℝ) < f} := by
      have hw_pos : ∀ᵐ u ∂noiseLaw ν,
          (birth i : ℝ) + death i + η = 0 ∨
            (0 : ℝ) < -Real.log ((u 0).1 : ℝ) / ((birth i : ℝ) + death i + η) := by
        by_cases hr : (birth i : ℝ) + death i + η = 0
        · exact Filter.Eventually.of_forall (fun _ => Or.inl hr)
        · have hrpos : 0 < (birth i : ℝ) + death i + η :=
            lt_of_le_of_ne (by positivity) (Ne.symm hr)
          have hlog : ∀ᵐ u ∂noiseLaw ν, (0 : ℝ) < -Real.log ((u 0).1 : ℝ) := by
            have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => vertexLaw ν) 0
            have h01R : ∀ᵐ y : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 < y ∧ y < 1 := by
              have hne0 : ∀ᵐ y : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)), y ≠ 0 :=
                ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))
              have hne1 : ∀ᵐ y : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)), y ≠ 1 :=
                ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 1))
              filter_upwards [ae_restrict_mem measurableSet_Icc, hne0, hne1] with y hy h0 h1
              exact ⟨lt_of_le_of_ne hy.1 h0.symm, lt_of_le_of_ne hy.2 h1⟩
            have h01 : ∀ᵐ x : unitInterval ∂volume, (0 : ℝ) < (x : ℝ) ∧ (x : ℝ) < 1 :=
              unitInterval.measurePreserving_coe.quasiMeasurePreserving.ae h01R
            have hfst : ∀ᵐ p : unitInterval × unitInterval × unitInterval × Regime
                ∂((volume : Measure unitInterval).prod
                  ((volume : Measure unitInterval).prod
                    ((volume : Measure unitInterval).prod ν))),
                (0 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 :=
              measurePreserving_fst.quasiMeasurePreserving.ae h01
            filter_upwards [hmp.quasiMeasurePreserving.ae hfst] with u hu
            exact neg_pos.mpr (Real.log_neg hu.1 hu.2)
          filter_upwards [hlog] with u hu
          exact Or.inr (div_pos hu hrpos)
      filter_upwards [hw_pos] with u hu
      have htr : truncatedSample birth death η f u 1 0 i 0 =
          some (if ((u 0).2.2.1 : ℝ) < f then some (true, []) else none) := by
        simp only [truncatedSample, hu, ↓reduceIte]
      have hsg : sampledGenealogy birth death η f i 0 u =
          if ((u 0).2.2.1 : ℝ) < f then some (true, []) else none :=
        sampledGenealogy_eq_of_truncatedSample birth death η f u i 0 htr
      change (∃ h : List ℝ, h.length = 0 ∧
          sampledGenealogy birth death η f i 0 u = some (true, h) ∧
          (fun k : Fin 0 => h.getD k.val 0) ∈ (univ : Set (Fin 0 → ℝ))) ↔
          ((u 0).2.2.1 : ℝ) < f
      rw [hsg]
      split_ifs with hf
      · simp only [hf, iff_true]
        exact ⟨[], rfl, rfl, trivial⟩
      · simp only [hf, iff_false, not_exists, not_and]
        intro h _ hcontra
        cases hcontra
    rw [measure_congr hset]
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => vertexLaw ν) 0
    have hpre : {u : Noise Regime | ((u 0).2.2.1 : ℝ) < f} =
        (fun u => (u 0).2.2.1) ⁻¹' {x : unitInterval | (x : ℝ) < f} := rfl
    have h221 : MeasurePreserving (fun u : Noise Regime => (u 0).2.2.1) (noiseLaw ν) volume := by
      have hp1 : MeasurePreserving (fun p : unitInterval × unitInterval × unitInterval × Regime =>
        p.2.2.1)
          ((volume : Measure unitInterval).prod
            ((volume : Measure unitInterval).prod
              ((volume : Measure unitInterval).prod ν))) volume :=
        measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
      exact hp1.comp hmp
    rw [hpre, h221.measure_preimage (measurableSet_lt measurable_subtype_coe
      measurable_const).nullMeasurableSet]
    have heqI : {x : unitInterval | (x : ℝ) < f} =
        Subtype.val ⁻¹' Iio (f : ℝ) := rfl
    rw [heqI, unitInterval.measurePreserving_coe.measure_preimage
      measurableSet_Iio.nullMeasurableSet,
      Measure.restrict_apply measurableSet_Iio]
    have hinter : Iio (f : ℝ) ∩ Icc (0 : ℝ) 1 = Ico 0 (f : ℝ) := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      constructor
      · rintro ⟨hf', ⟨h0, _⟩⟩; exact ⟨h0, hf'⟩
      · rintro ⟨h0, hf'⟩; exact ⟨hf', ⟨h0, le_of_lt (lt_of_lt_of_le hf' f.2.2)⟩⟩
    rw [hinter, Real.volume_Ico, sub_zero]
  rw [hlhs] at hmeas
  have hDnn : 0 ≤ D i 0 [] := by
    have := hD.2.1 i 0 0 (fun _ => 0) le_rfl (fun k => Fin.elim0 k)
    simpa [List.ofFn_zero] using this
  exact (ENNReal.ofReal_eq_ofReal_iff hDnn f.2.1).mp hmeas.symm

private lemma D_eq_of_rate_zero {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (D : Regime → ℝ → List ℝ → ℝ) (hD : IsLikelihood ν birth death η f D)
    (i : Regime) (hr : (birth i : ℝ) + death i + η = 0) :
    (∀ t, 0 ≤ t → D i t [] = (f : ℝ)) ∧
    (∀ n t (x : Fin n → ℝ), 0 < n → 0 ≤ t → (∀ k, x k ∈ Icc 0 t) →
      D i t (List.ofFn x) = 0) := by
  have hsg : ∀ t u, sampledGenealogy birth death η f i t u =
      if ((u 0).2.2.1 : ℝ) < f then some (true, []) else none := by
    intro t u
    have htr : truncatedSample birth death η f u 1 0 i t =
        some (if ((u 0).2.2.1 : ℝ) < f then some (true, []) else none) := by
      simp [truncatedSample, hr]
    exact sampledGenealogy_eq_of_truncatedSample birth death η f u i t htr
  constructor
  · intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact D_zero_nil ν birth death η f hbirth hdeath hfinite D hD i
    · have hmeas := congrArg (fun μ => μ (univ : Set (Fin 0 → ℝ))) (hD.2.2 i 0 t ht)
      rw [observedLaw_apply ν birth death η f hbirth hdeath hfinite i t ht 0 MeasurableSet.univ]
        at hmeas
      have hU : {x : Fin 0 → ℝ | ∀ k, x k ∈ Ioo 0 t} = univ := by ext x; simp
      rw [hU, Measure.restrict_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at hmeas
      have hrhs : ∫⁻ x : Fin 0 → ℝ, ENNReal.ofReal (D i t (List.ofFn x)) ∂volume =
          ENNReal.ofReal (D i t []) := by
        have hconst : (fun x : Fin 0 → ℝ => ENNReal.ofReal (D i t (List.ofFn x))) =
            fun _ => ENNReal.ofReal (D i t []) := by
          ext x; simp [List.ofFn_zero]
        rw [hconst, lintegral_const, volume_pi, Measure.pi_univ,
          Fintype.prod_empty, mul_one]
      rw [hrhs] at hmeas
      have hset : {u | ∃ h : List ℝ, h.length = 0 ∧
          sampledGenealogy birth death η f i t u = some (true, h) ∧
          (fun k : Fin 0 => h.getD k.val 0) ∈ (univ : Set (Fin 0 → ℝ))} =
          {u | ((u 0).2.2.1 : ℝ) < f} := by
        ext u
        simp only [mem_ofPred_eq, hsg]
        split_ifs with hf
        · simp only [hf, iff_true]
          exact ⟨[], rfl, rfl, trivial⟩
        · simp only [hf, iff_false, not_exists, not_and]
          intro h _ hcontra
          cases hcontra
      rw [hset] at hmeas
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => vertexLaw ν) 0
      have h221 : MeasurePreserving (fun u : Noise Regime => (u 0).2.2.1) (noiseLaw ν) volume :=
        (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)).comp hmp
      have hvol : noiseLaw ν {u | ((u 0).2.2.1 : ℝ) < f} = ENNReal.ofReal (f : ℝ) := by
        have hpre : {u : Noise Regime | ((u 0).2.2.1 : ℝ) < f} =
            (fun u => (u 0).2.2.1) ⁻¹' {x : unitInterval | (x : ℝ) < f} := rfl
        rw [hpre, h221.measure_preimage
          (measurableSet_lt measurable_subtype_coe measurable_const).nullMeasurableSet]
        have heqI : {x : unitInterval | (x : ℝ) < f} = Subtype.val ⁻¹' Iio (f : ℝ) := rfl
        rw [heqI, unitInterval.measurePreserving_coe.measure_preimage
          measurableSet_Iio.nullMeasurableSet, Measure.restrict_apply measurableSet_Iio]
        have hinter : Iio (f : ℝ) ∩ Icc (0 : ℝ) 1 = Ico 0 (f : ℝ) := by
          ext x; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
          constructor
          · rintro ⟨hf', ⟨h0, _⟩⟩; exact ⟨h0, hf'⟩
          · rintro ⟨h0, hf'⟩; exact ⟨hf', ⟨h0, le_of_lt (lt_of_lt_of_le hf' f.2.2)⟩⟩
        rw [hinter, Real.volume_Ico, sub_zero]
      rw [hvol] at hmeas
      have hDnn : 0 ≤ D i t [] := by
        have := hD.2.1 i 0 t (fun _ => 0) ht (fun k => Fin.elim0 k)
        simpa [List.ofFn_zero] using this
      exact (ENNReal.ofReal_eq_ofReal_iff hDnn f.2.1).mp hmeas.symm
  · intro n t x hn ht hx
    by_cases ht0 : t = 0
    · subst ht0
      have hx0 : x = 0 := by
        ext k
        have hk := hx k
        simp only [mem_Icc] at hk
        exact le_antisymm hk.2 hk.1
      subst hx0
      -- Use continuity from t > 0: let t_k = 1 / (k + 1) -> 0
      have hcont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => D i p.1 (List.ofFn p.2))
          {p | 0 ≤ p.1 ∧ ∀ k, p.2 k ∈ Icc 0 p.1} := hD.1 i n
      have htend : Filter.Tendsto (fun k : ℕ => ((1 : ℝ) / (k + 1), (0 : Fin n → ℝ)))
          Filter.atTop (𝓝 (0, (0 : Fin n → ℝ))) := by
        refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      have hmem : ∀ k : ℕ, ((1 : ℝ) / (k + 1), (0 : Fin n → ℝ)) ∈
          {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ ∀ j, p.2 j ∈ Icc 0 p.1} := fun k =>
        ⟨by positivity, fun _ => ⟨le_rfl, by positivity⟩⟩
      have h0mem : (0, (0 : Fin n → ℝ)) ∈
          {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ ∀ j, p.2 j ∈ Icc 0 p.1} :=
        ⟨le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
      have hlim := (hcont.continuousWithinAt h0mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
          (Filter.Eventually.of_forall hmem))
      have hzero : ∀ k : ℕ, D i ((1 : ℝ) / (k + 1)) (List.ofFn (0 : Fin n → ℝ)) = 0 := by
        intro k
        have hkpos : (0 : ℝ) < 1 / (k + 1) := by positivity
        have hobs := hD.2.2 i n (1 / (k + 1)) hkpos.le
        have hobs0 : observedLaw ν birth death η f i (1 / (k + 1)) n = 0 := by
          refine Measure.ext fun A hA => ?_
          rw [observedLaw_apply ν birth death η f hbirth hdeath hfinite i (1 / (k + 1))
            hkpos.le n hA]
          have hempty : {u | ∃ h : List ℝ, h.length = n ∧
              sampledGenealogy birth death η f i (1 / (k + 1)) u = some (true, h) ∧
              (fun j : Fin n => h.getD j.val 0) ∈ A} = ∅ := by
            ext u
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
            intro h hlen hsg' _
            rw [hsg] at hsg'
            split_ifs at hsg'
            · simp_all
          simp only [List.getD_eq_getElem?_getD] at hempty ⊢
          rw [hempty, measure_empty, FunLike.coe_zero, Pi.zero_apply]
        rw [hobs0] at hobs
        have hUeq := eqOn_of_withDensity_eq n hkpos
          (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => ⟨hkpos.le, hy⟩))
          continuousOn_const
          (fun y hy => hD.2.1 i n (1 / (k + 1)) y hkpos.le hy)
          (fun _ _ => le_rfl)
          (by simpa [withDensity_zero] using hobs.symm)
        have hlim_y : Filter.Tendsto
            (fun m : ℕ => ((1 : ℝ) / (k + 1), fun _ : Fin n => (1 : ℝ) / ((k + 1) * (m + 2))))
            Filter.atTop (𝓝 ((1 : ℝ) / (k + 1), (0 : Fin n → ℝ))) := by
          refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
          refine tendsto_pi_nhds.mpr fun _ => ?_
          have h1 : (fun m : ℕ => (1 : ℝ) / ((k + 1) * (m + 2))) =
              fun m : ℕ => (1 / ((k : ℝ) + 1)) * (1 / (((m + 1 : ℕ) : ℝ) + 1)) := by
            ext m
            simp only [Nat.cast_add, Nat.cast_one]
            field_simp
            ring
          rw [h1]
          simpa [one_div] using (tendsto_const_nhds (x := (1 / ((k : ℝ) + 1)))).mul
            ((tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1))
        have hmem_y : ∀ m : ℕ, (fun _ : Fin n => (1 : ℝ) / ((k + 1) * (m + 2))) ∈
            {y : Fin n → ℝ | ∀ j, y j ∈ Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))} := fun m _ => by
          refine ⟨by positivity, ?_⟩
          rw [one_div_lt_one_div (by positivity) (by positivity)]
          nlinarith
        have hkmem : ((1 : ℝ) / (k + 1), (0 : Fin n → ℝ)) ∈
            {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ ∀ j, p.2 j ∈ Icc 0 p.1} :=
          ⟨hkpos.le, fun _ => ⟨le_rfl, hkpos.le⟩⟩
        have hlim2 := (hcont.continuousWithinAt hkmem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_y
            (Filter.Eventually.of_forall fun m =>
              ⟨hkpos.le, fun j => Ioo_subset_Icc_self (hmem_y m j)⟩))
        have hev : ∀ m : ℕ, D i (1 / (k + 1)) (List.ofFn fun _ : Fin n =>
            (1 : ℝ) / ((k + 1) * (m + 2))) = 0 := fun m =>
          hUeq _ (by simpa using hmem_y m)
        exact tendsto_nhds_unique hlim2
          (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m => (hev m).symm))
      exact tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => (hzero k).symm))
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hcont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => D i p.1 (List.ofFn p.2))
          {p | 0 ≤ p.1 ∧ ∀ k, p.2 k ∈ Icc 0 p.1} := hD.1 i n
      have hobs := hD.2.2 i n t ht
      have hobs0 : observedLaw ν birth death η f i t n = 0 := by
        refine Measure.ext fun A hA => ?_
        rw [observedLaw_apply ν birth death η f hbirth hdeath hfinite i t ht n hA]
        have hempty : {u | ∃ h : List ℝ, h.length = n ∧
            sampledGenealogy birth death η f i t u = some (true, h) ∧
            (fun j : Fin n => h.getD j.val 0) ∈ A} = ∅ := by
          ext u
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
          intro h hlen hsg' _
          rw [hsg] at hsg'
          split_ifs at hsg'
          · simp_all
        simp only [List.getD_eq_getElem?_getD] at hempty ⊢
        rw [hempty, measure_empty, FunLike.coe_zero, Pi.zero_apply]
      rw [hobs0] at hobs
      have hUeq := eqOn_of_withDensity_eq n htpos
        (hcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht, hy⟩))
        continuousOn_const
        (fun y hy => hD.2.1 i n t y ht hy)
        (fun _ _ => le_rfl)
        (by simpa [withDensity_zero] using hobs.symm)
      -- Approximate x in Icc 0 t from within Ioo 0 t
      let approx (m : ℕ) (k : Fin n) : ℝ :=
        (1 - 1 / ((m : ℝ) + 2)) * x k + (1 / ((m : ℝ) + 2)) * (t / 2)
      have hmem_m : ∀ m : ℕ, ∀ k : Fin n, approx m k ∈ Ioo 0 t := fun m k => by
        have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        have hm1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have hxk := hx k
        dsimp [approx]
        constructor <;> nlinarith [hxk.1, hxk.2]
      have hlim_x : Filter.Tendsto (fun m : ℕ => (t, approx m)) Filter.atTop (𝓝 (t, x)) := by
        refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
        refine tendsto_pi_nhds.mpr fun k => ?_
        have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (𝓝 0) := by
          have h0' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h0'
        have h1 : Filter.Tendsto
            (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) * x k + (1 / ((m : ℝ) + 2)) * (t / 2))
            Filter.atTop (𝓝 ((1 - 0) * x k + 0 * (t / 2))) :=
          ((tendsto_const_nhds.sub h0).mul tendsto_const_nhds).add (h0.mul tendsto_const_nhds)
        simpa [approx] using h1
      have hlimD := (hcont.continuousWithinAt ⟨ht, hx⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_x
          (Filter.Eventually.of_forall fun m =>
            ⟨ht, fun k => Ioo_subset_Icc_self (hmem_m m k)⟩))
      have hev : ∀ m : ℕ, D i t (List.ofFn (approx m)) = 0 := fun m => hUeq _ (hmem_m m)
      exact tendsto_nhds_unique hlimD
        (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m => (hev m).symm))

open Classical in
private lemma observedLaw_split_step {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (i : Regime) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    let r : ℝ := (birth i : ℝ) + death i + η
    0 < r →
    (observedLaw ν birth death η f i t n A).toReal =
      (if n = 0 ∧ (0 : Fin n → ℝ) ∈ A then Real.exp (-r * t) * (f : ℝ) else 0) +
      ∫ w in Ioo 0 t, (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A).toReal +
          ((noiseLaw ν).prod (noiseLaw ν)
            {q : Noise Regime × Noise Regime | ∃ l r : List ℝ,
              l.length + 1 + r.length = n ∧
              sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
              sampledGenealogy birth death η f i (t - w) q.2 = some (true, r) ∧
              (fun k : Fin n => (l ++ [t - w] ++ r).getD k.val 0) ∈ A}).toReal) ∧
    IntervalIntegrable (fun w => (birth i : ℝ) * Real.exp (-r * w) *
      (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A).toReal +
        ((noiseLaw ν).prod (noiseLaw ν)
          {q : Noise Regime × Noise Regime | ∃ l r : List ℝ,
            l.length + 1 + r.length = n ∧
            sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
            sampledGenealogy birth death η f i (t - w) q.2 = some (true, r) ∧
            (fun k : Fin n => (l ++ [t - w] ++ r).getD k.val 0) ∈ A}).toReal)) volume 0 t := by
  intro r hrpos
  classical
  let S_true : Set CodedSample :=
    {x | ∃ v : Fin n → ℝ, x = Sum.inr (true, ⟨n, v⟩) ∧ v ∈ A}
  have hS_true : MeasurableSet S_true := measurable_coded_true_vec n hA
  let T_true : Set CodedOptSample := {y | Sum.elim (fun _ => False) (· ∈ S_true) y}
  have hT_true : MeasurableSet T_true :=
    measurableSet_setOfPred.mpr (Measurable.sumElim measurable_const (measurable_mem.mpr hS_true))
  let T_none : Set CodedOptSample := {Sum.inr (Sum.inl ())}
  have hT_none : MeasurableSet T_none := by
    have heq : T_none = (Sum.elim (fun _ => false)
        (Sum.elim (fun _ => true) (fun _ => false))) ⁻¹' {true} := by
      ext y; rcases y with ⟨⟩ | (⟨⟩ | ⟨b, sg⟩) <;> simp [T_none]
    rw [heq]
    exact (measurableSet_singleton true).preimage
      (Measurable.sumElim measurable_const (Measurable.sumElim measurable_const measurable_const))
  let T_pos : Set CodedOptSample :=
    {y | Sum.elim (fun _ => False)
      (Sum.elim (fun _ => False) (fun p => p.1 = true)) y}
  have hT_pos : MeasurableSet T_pos := by
    have heq : T_pos = (Sum.elim (fun _ => false)
        (Sum.elim (fun _ => false) Prod.fst)) ⁻¹' {true} := by
      ext y; rcases y with ⟨⟩ | (⟨⟩ | ⟨b, sg⟩) <;> simp [T_pos]
    rw [heq]
    exact (measurableSet_singleton true).preimage
      (Measurable.sumElim measurable_const (Measurable.sumElim measurable_const measurable_fst))
  let nonePred (s : ℝ) (u : Noise Regime) : Prop :=
    ∃ d, encodeOptSample (truncatedSample birth death η f u d 0 i s) ∈ T_none
  let truePred (s : ℝ) (u : Noise Regime) : Prop :=
    ∃ d, encodeOptSample (truncatedSample birth death η f u d 0 i s) ∈ T_true
  let bothJoinPred (s : ℝ) (q : Noise Regime × Noise Regime) : Prop :=
    ∃ d₁ d₂,
      encodeOptSample (truncatedSample birth death η f q.1 d₁ 0 i s) ∈ T_pos ∧
      encodeOptSample (truncatedSample birth death η f q.2 d₂ 0 i s) ∈ T_pos ∧
      joinOptCoded s
        (encodeOptSample (truncatedSample birth death η f q.1 d₁ 0 i s))
        (encodeOptSample (truncatedSample birth death η f q.2 d₂ 0 i s)) ∈ T_true
  have hnone_meas : MeasurableSet {p : ℝ × Noise Regime | nonePred p.1 p.2} := by
    have heq : {p : ℝ × Noise Regime | nonePred p.1 p.2} =
        ⋃ d : ℕ, (fun p : ℝ × Noise Regime =>
          encodeOptSample (truncatedSample birth death η f p.2 d 0 i p.1)) ⁻¹' T_none := by
      ext p; simp [nonePred]
    rw [heq]
    refine MeasurableSet.iUnion fun d => hT_none.preimage ?_
    exact (measurable_truncatedSample_coded birth death η f hbirth hdeath d 0).comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have htrue_meas : MeasurableSet {p : ℝ × Noise Regime | truePred p.1 p.2} := by
    have heq : {p : ℝ × Noise Regime | truePred p.1 p.2} =
        ⋃ d : ℕ, (fun p : ℝ × Noise Regime =>
          encodeOptSample (truncatedSample birth death η f p.2 d 0 i p.1)) ⁻¹' T_true := by
      ext p; simp [truePred]
    rw [heq]
    refine MeasurableSet.iUnion fun d => hT_true.preimage ?_
    exact (measurable_truncatedSample_coded birth death η f hbirth hdeath d 0).comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hboth_meas : MeasurableSet {p : ℝ × Noise Regime × Noise Regime | bothJoinPred p.1 p.2} := by
    have heq : {p : ℝ × Noise Regime × Noise Regime | bothJoinPred p.1 p.2} =
        ⋃ (d₁ : ℕ) (d₂ : ℕ),
          ((fun p : ℝ × Noise Regime × Noise Regime =>
              encodeOptSample (truncatedSample birth death η f p.2.1 d₁ 0 i p.1)) ⁻¹' T_pos) ∩
          ((fun p : ℝ × Noise Regime × Noise Regime =>
              encodeOptSample (truncatedSample birth death η f p.2.2 d₂ 0 i p.1)) ⁻¹' T_pos) ∩
          ((fun p : ℝ × Noise Regime × Noise Regime =>
              joinOptCoded p.1
                (encodeOptSample (truncatedSample birth death η f p.2.1 d₁ 0 i p.1))
                (encodeOptSample (truncatedSample birth death η f p.2.2 d₂ 0 i p.1))) ⁻¹'
            T_true) := by
      ext p; simp [bothJoinPred, and_assoc]
    rw [heq]
    refine MeasurableSet.iUnion fun d₁ => MeasurableSet.iUnion fun d₂ => ?_
    have hm1 : Measurable (fun p : ℝ × Noise Regime × Noise Regime =>
        encodeOptSample (truncatedSample birth death η f p.2.1 d₁ 0 i p.1)) :=
      (measurable_truncatedSample_coded birth death η f hbirth hdeath d₁ 0).comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_const.prodMk measurable_fst))
    have hm2 : Measurable (fun p : ℝ × Noise Regime × Noise Regime =>
        encodeOptSample (truncatedSample birth death η f p.2.2 d₂ 0 i p.1)) :=
      (measurable_truncatedSample_coded birth death η f hbirth hdeath d₂ 0).comp
        ((measurable_snd.comp measurable_snd).prodMk (measurable_const.prodMk measurable_fst))
    exact ((hT_pos.preimage hm1).inter (hT_pos.preimage hm2)).inter
      (hT_true.preimage (measurable_joinOptCoded.comp (measurable_fst.prodMk (hm1.prodMk hm2))))
  let P : (unitInterval × unitInterval × unitInterval × Regime) ×
      (Noise Regime × Noise Regime) → Prop := fun p =>
    let x₀ := p.1
    let q := p.2
    let w := -Real.log (x₀.1 : ℝ) / r
    (t < w ∧ ((x₀.2.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A) ∨
    (¬t < w ∧ ((x₀.2.1 : ℝ) < (birth i : ℝ) / r) ∧
      ((nonePred (t - w) q.1 ∧ truePred (t - w) q.2) ∨
       (truePred (t - w) q.1 ∧ nonePred (t - w) q.2) ∨
       bothJoinPred (t - w) q))
  have hP_meas : MeasurableSet {p | P p} := by
    let wfn : (unitInterval × unitInterval × unitInterval × Regime) ×
        (Noise Regime × Noise Regime) → ℝ :=
      fun p => -Real.log (p.1.1 : ℝ) / r
    have hwfn : Measurable wfn :=
      ((Real.measurable_log.comp (measurable_subtype_coe.comp
        (measurable_fst.comp measurable_fst))).neg).div measurable_const
    have hrem : Measurable (fun p => t - wfn p) := measurable_const.sub hwfn
    have htw : MeasurableSet {p | t < wfn p} := measurableSet_lt measurable_const hwfn
    have hf_m : MeasurableSet {p : (unitInterval × unitInterval × unitInterval × Regime) ×
        (Noise Regime × Noise Regime) | ((p.1.2.2.1 : ℝ) < f)} :=
      measurableSet_lt (measurable_subtype_coe.comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
        measurable_const
    have hb_m : MeasurableSet {p : (unitInterval × unitInterval × unitInterval × Regime) ×
        (Noise Regime × Noise Regime) | ((p.1.2.1 : ℝ) < (birth i : ℝ) / r)} :=
      measurableSet_lt (measurable_subtype_coe.comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))) measurable_const
    have hc_m : MeasurableSet {p : (unitInterval × unitInterval × unitInterval × Regime) ×
        (Noise Regime × Noise Regime) | n = 0 ∧ (0 : Fin n → ℝ) ∈ A} := by
      by_cases h : n = 0 ∧ (0 : Fin n → ℝ) ∈ A <;> simp [h]
    have h1L : MeasurableSet {p | nonePred (t - wfn p) p.2.1} :=
      hnone_meas.preimage (hrem.prodMk (measurable_fst.comp measurable_snd))
    have h1R : MeasurableSet {p | truePred (t - wfn p) p.2.2} :=
      htrue_meas.preimage (hrem.prodMk (measurable_snd.comp measurable_snd))
    have h2L : MeasurableSet {p | truePred (t - wfn p) p.2.1} :=
      htrue_meas.preimage (hrem.prodMk (measurable_fst.comp measurable_snd))
    have h2R : MeasurableSet {p | nonePred (t - wfn p) p.2.2} :=
      hnone_meas.preimage (hrem.prodMk (measurable_snd.comp measurable_snd))
    have h3 : MeasurableSet {p | bothJoinPred (t - wfn p) p.2} :=
      hboth_meas.preimage (hrem.prodMk measurable_snd)
    exact (htw.inter (hf_m.inter hc_m)).union
      (htw.compl.inter (hb_m.inter ((h1L.inter h1R).union ((h2L.inter h2R).union h3))))
  have hnone_ae : ∀ s, 0 ≤ s → ∀ᵐ u ∂noiseLaw ν,
      (nonePred s u ↔ sampledGenealogy birth death η f i s u = none) := by
    intro s hs
    filter_upwards [hfinite i s hs] with u ⟨d, g, hd⟩
    have hsg : sampledGenealogy birth death η f i s u = g :=
      sampledGenealogy_eq_of_truncatedSample birth death η f u i s hd
    rw [hsg]
    constructor
    · rintro ⟨d', hd'⟩
      cases htr : truncatedSample birth death η f u d' 0 i s with
      | none => rw [htr] at hd'; simp [encodeOptSample, T_none] at hd'
      | some g' =>
        have h1 := truncatedSample_mono birth death η f u (le_max_left d d') 0 i s hd
        have h2 := truncatedSample_mono birth death η f u (le_max_right d d') 0 i s htr
        have hg_eq : g = g' := Option.some.inj (h1.symm.trans h2)
        subst hg_eq
        rw [htr] at hd'
        simp only [encodeOptSample, T_none, mem_singleton_iff] at hd'
        cases g with
        | none => rfl
        | some p => rcases p with ⟨b, h⟩; simp [encodeSample] at hd'
    · rintro rfl
      refine ⟨d, ?_⟩
      rw [hd]
      simp [encodeOptSample, encodeSample, T_none]
  have htrue_ae : ∀ s, 0 ≤ s → ∀ᵐ u ∂noiseLaw ν,
      (truePred s u ↔ ∃ h : List ℝ, h.length = n ∧
        sampledGenealogy birth death η f i s u = some (true, h) ∧
        (fun k : Fin n => h.getD k.val 0) ∈ A) := by
    intro s hs
    filter_upwards [hfinite i s hs] with u ⟨d, g, hd⟩
    have hsg : sampledGenealogy birth death η f i s u = g :=
      sampledGenealogy_eq_of_truncatedSample birth death η f u i s hd
    rw [hsg]
    constructor
    · rintro ⟨d', hd'⟩
      cases htr : truncatedSample birth death η f u d' 0 i s with
      | none => rw [htr] at hd'; simp [encodeOptSample, T_true] at hd'
      | some g' =>
        have h1 := truncatedSample_mono birth death η f u (le_max_left d d') 0 i s hd
        have h2 := truncatedSample_mono birth death η f u (le_max_right d d') 0 i s htr
        have hg_eq : g = g' := Option.some.inj (h1.symm.trans h2)
        subst hg_eq
        rw [htr] at hd'
        simp only [encodeOptSample, Sum.elim_inr, T_true, S_true, mem_ofPred_eq] at hd'
        rcases hd' with ⟨v, hv, hvA⟩
        cases g with
        | none => simp [encodeSample] at hv
        | some p =>
          rcases p with ⟨b, h⟩
          simp only [encodeSample] at hv
          rcases Prod.mk.inj (Sum.inr.inj hv) with ⟨rfl, hσ⟩
          rcases Sigma.ext_iff.mp hσ with ⟨hlen, hfn⟩
          dsimp only at hlen hfn
          subst hlen
          refine ⟨h, rfl, rfl, ?_⟩
          convert hvA using 1
          ext k
          exact congr_fun (eq_of_heq hfn) k
    · rintro ⟨h, hlen, rfl, hmem⟩
      refine ⟨d, ?_⟩
      rw [hd]
      simp only [encodeOptSample, Sum.elim_inr, encodeSample, T_true, S_true, mem_ofPred_eq]
      refine ⟨fun k => h.getD k.val 0, ?_, hmem⟩
      subst hlen
      rfl
  have hae_set : {u | ∃ h : List ℝ, h.length = n ∧
      sampledGenealogy birth death η f i t u = some (true, h) ∧
      (fun k : Fin n => h.getD k.val 0) ∈ A} =ᵐ[noiseLaw ν]
      splitNoise ⁻¹' {p | P p} := by
    filter_upwards [hfinite i t ht] with u ⟨d, g, hd⟩
    cases d with
    | zero => simp [truncatedSample] at hd
    | succ d =>
      have hsg := sampledGenealogy_root_step birth death η f u i t ⟨d.succ, g, hd⟩
      simp only [mem_ofPred_eq, mem_preimage, P, splitNoise]
      dsimp only [truncatedSample] at hd
      have hr0 : (birth i : ℝ) + death i + η ≠ 0 := hrpos.ne'
      by_cases htw : t < -Real.log ((u 0).1 : ℝ) / r
      · have htw' : (birth i : ℝ) + death i + η = 0 ∨
            t < -Real.log ((u 0).1 : ℝ) / ((birth i : ℝ) + death i + η) := Or.inr htw
        simp only [htw', ↓reduceIte] at hd
        rw [hsg]
        simp only [htw', ↓reduceIte, htw, true_and, not_true_eq_false, false_and, or_false]
        split_ifs with hf
        · constructor
          · rintro ⟨h, hlen, hh, hmem⟩
            cases hh
            refine ⟨hf, hlen.symm, ?_⟩
            subst hlen
            convert hmem using 1
            ext k; exact Fin.elim0 k
          · rintro ⟨_, hn0, hmem⟩
            subst hn0
            refine ⟨[], rfl, rfl, ?_⟩
            convert hmem using 1
        · constructor
          · rintro ⟨h, _, hh, _⟩; cases hh
          · rintro ⟨hf', _⟩; exact absurd hf' hf
      · simp only [htw, false_and, false_or, not_false_eq_true, true_and]
        have htw' : ¬((birth i : ℝ) + death i + η = 0 ∨
            t < -Real.log ((u 0).1 : ℝ) / ((birth i : ℝ) + death i + η)) := by
          rintro (h0 | hlt)
          · exact hr0 h0
          · exact htw hlt
        simp only [htw', ↓reduceIte] at hd
        by_cases hb : ((u 0).2.1 : ℝ) < (birth i : ℝ) / r
        · simp only [hb, true_and]
          simp only [show ((u 0).2.1 : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i + η) from hb,
            ↓reduceIte] at hd
          cases hl : truncatedSample birth death η f u d (2 * 0 + 1) i
              (t - -Real.log ((u 0).1 : ℝ) / ((birth i : ℝ) + death i + η)) with
          | none => simp [hl] at hd
          | some gl =>
            cases hr_tr : truncatedSample birth death η f u d (2 * 0 + 2) i
                (t - -Real.log ((u 0).1 : ℝ) / ((birth i : ℝ) + death i + η)) with
            | none => simp [hl, hr_tr] at hd
            | some gr =>
              have hgl' : truncatedSample birth death η f (fun v => u (heapLeft v)) d 0 i
                  (t - -Real.log ((u 0).1 : ℝ) / r) = some gl := by
                dsimp only [r]
                rwa [← truncatedSample_heapLeft, heapLeft_zero]
              have hgr' : truncatedSample birth death η f (fun v => u (heapRight v)) d 0 i
                  (t - -Real.log ((u 0).1 : ℝ) / r) = some gr := by
                dsimp only [r]
                rwa [← truncatedSample_heapRight, heapRight_zero]
              have hsgL := sampledGenealogy_eq_of_truncatedSample birth death η f
                (fun v => u (heapLeft v)) i (t - -Real.log ((u 0).1 : ℝ) / r) hgl'
              have hsgR := sampledGenealogy_eq_of_truncatedSample birth death η f
                (fun v => u (heapRight v)) i (t - -Real.log ((u 0).1 : ℝ) / r) hgr'
              rw [hsg]
              dsimp only [r] at hsgL hsgR ⊢
              simp only [htw', show ((u 0).2.1 : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i + η)
                from hb, ↓reduceIte, hsgL, hsgR]
              have hnoneL : nonePred (t - -Real.log ((u 0).1 : ℝ) / r) (fun v => u (heapLeft v)) ↔
                  gl = none := by
                constructor
                · rintro ⟨d', hd'⟩
                  have h1 := truncatedSample_mono birth death η f _ (le_max_left d d') 0 i _ hgl'
                  cases htr : truncatedSample birth death η f _ d' 0 i _ with
                  | none => rw [htr] at hd'; simp [encodeOptSample, T_none] at hd'
                  | some g' =>
                    have h2 := truncatedSample_mono birth death η f _ (le_max_right d d') 0 i _ htr
                    have hgg : gl = g' := Option.some.inj (h1.symm.trans h2)
                    subst hgg; rw [htr] at hd'
                    simp only [encodeOptSample, T_none, mem_singleton_iff] at hd'
                    cases gl with | none => rfl | some p => simp [encodeSample] at hd'
                · rintro rfl; exact ⟨d, by rw [hgl']; simp [encodeOptSample, encodeSample, T_none]⟩
              have hnoneR : nonePred (t - -Real.log ((u 0).1 : ℝ) / r) (fun v => u (heapRight v)) ↔
                  gr = none := by
                constructor
                · rintro ⟨d', hd'⟩
                  have h1 := truncatedSample_mono birth death η f _ (le_max_left d d') 0 i _ hgr'
                  cases htr : truncatedSample birth death η f _ d' 0 i _ with
                  | none => rw [htr] at hd'; simp [encodeOptSample, T_none] at hd'
                  | some g' =>
                    have h2 := truncatedSample_mono birth death η f _ (le_max_right d d') 0 i _ htr
                    have hgg : gr = g' := Option.some.inj (h1.symm.trans h2)
                    subst hgg; rw [htr] at hd'
                    simp only [encodeOptSample, T_none, mem_singleton_iff] at hd'
                    cases gr with | none => rfl | some p => simp [encodeSample] at hd'
                · rintro rfl; exact ⟨d, by rw [hgr']; simp [encodeOptSample, encodeSample, T_none]⟩
              have htrueL : truePred (t - -Real.log ((u 0).1 : ℝ) / r) (fun v => u (heapLeft v)) ↔
                  ∃ h : List ℝ, h.length = n ∧ gl = some (true, h) ∧
                    (fun k : Fin n => h.getD k.val 0) ∈ A := by
                constructor
                · rintro ⟨d', hd'⟩
                  have h1 := truncatedSample_mono birth death η f _ (le_max_left d d') 0 i _ hgl'
                  cases htr : truncatedSample birth death η f _ d' 0 i _ with
                  | none => rw [htr] at hd'; simp [encodeOptSample, T_true] at hd'
                  | some g' =>
                    have h2 := truncatedSample_mono birth death η f _ (le_max_right d d') 0 i _ htr
                    have hgg : gl = g' := Option.some.inj (h1.symm.trans h2)
                    subst hgg; rw [htr] at hd'
                    simp only [encodeOptSample, Sum.elim_inr, T_true, S_true, mem_ofPred_eq] at hd'
                    rcases hd' with ⟨v, hv, hvA⟩
                    cases gl with
                    | none => simp [encodeSample] at hv
                    | some p =>
                      rcases p with ⟨b, h⟩; simp only [encodeSample] at hv
                      rcases Prod.mk.inj (Sum.inr.inj hv) with ⟨rfl, hσ⟩
                      rcases Sigma.ext_iff.mp hσ with ⟨hlen, hfn⟩
                      dsimp only at hlen hfn; subst hlen
                      refine ⟨h, rfl, rfl, ?_⟩
                      convert hvA using 1; ext k; exact congr_fun (eq_of_heq hfn) k
                · rintro ⟨h, hlen, rfl, hmem⟩
                  refine ⟨d, ?_⟩
                  rw [hgl']; simp only [encodeOptSample, Sum.elim_inr, encodeSample, T_true, S_true,
                    mem_ofPred_eq]
                  refine ⟨fun k => h.getD k.val 0, ?_, hmem⟩
                  subst hlen; rfl
              have htrueR : truePred (t - -Real.log ((u 0).1 : ℝ) / r) (fun v => u (heapRight v)) ↔
                  ∃ h : List ℝ, h.length = n ∧ gr = some (true, h) ∧
                    (fun k : Fin n => h.getD k.val 0) ∈ A := by
                constructor
                · rintro ⟨d', hd'⟩
                  have h1 := truncatedSample_mono birth death η f _ (le_max_left d d') 0 i _ hgr'
                  cases htr : truncatedSample birth death η f _ d' 0 i _ with
                  | none => rw [htr] at hd'; simp [encodeOptSample, T_true] at hd'
                  | some g' =>
                    have h2 := truncatedSample_mono birth death η f _ (le_max_right d d') 0 i _ htr
                    have hgg : gr = g' := Option.some.inj (h1.symm.trans h2)
                    subst hgg; rw [htr] at hd'
                    simp only [encodeOptSample, Sum.elim_inr, T_true, S_true, mem_ofPred_eq] at hd'
                    rcases hd' with ⟨v, hv, hvA⟩
                    cases gr with
                    | none => simp [encodeSample] at hv
                    | some p =>
                      rcases p with ⟨b, h⟩; simp only [encodeSample] at hv
                      rcases Prod.mk.inj (Sum.inr.inj hv) with ⟨rfl, hσ⟩
                      rcases Sigma.ext_iff.mp hσ with ⟨hlen, hfn⟩
                      dsimp only at hlen hfn; subst hlen
                      refine ⟨h, rfl, rfl, ?_⟩
                      convert hvA using 1; ext k; exact congr_fun (eq_of_heq hfn) k
                · rintro ⟨h, hlen, rfl, hmem⟩
                  refine ⟨d, ?_⟩
                  rw [hgr']; simp only [encodeOptSample, Sum.elim_inr, encodeSample, T_true, S_true,
                    mem_ofPred_eq]
                  refine ⟨fun k => h.getD k.val 0, ?_, hmem⟩
                  subst hlen; rfl
              have hboth : bothJoinPred (t - -Real.log ((u 0).1 : ℝ) / r)
                  (fun v => u (heapLeft v), fun v => u (heapRight v)) ↔
                  ∃ l r_list : List ℝ, l.length + 1 + r_list.length = n ∧
                    gl = some (true, l) ∧ gr = some (true, r_list) ∧
                    (fun k : Fin n => (l ++ [t - -Real.log ((u 0).1 : ℝ) / r] ++ r_list).getD
                      k.val 0) ∈ A := by
                constructor
                · rintro ⟨d₁, d₂, hd1, hd2, hjoin⟩
                  cases htr1 : truncatedSample birth death η f _ d₁ 0 i _ with
                  | none => rw [htr1] at hd1; simp [encodeOptSample, T_pos] at hd1
                  | some gl' =>
                    cases htr2 : truncatedSample birth death η f _ d₂ 0 i _ with
                    | none => rw [htr2] at hd2; simp [encodeOptSample, T_pos] at hd2
                    | some gr' =>
                      have h1L := truncatedSample_mono birth death η f _ (le_max_left d d₁) 0 i _
                        hgl'
                      have h2L := truncatedSample_mono birth death η f _ (le_max_right d d₁) 0 i _
                        htr1
                      have h1R := truncatedSample_mono birth death η f _ (le_max_left d d₂) 0 i _
                        hgr'
                      have h2R := truncatedSample_mono birth death η f _ (le_max_right d d₂) 0 i _
                        htr2
                      have hgl_eq : gl = gl' := Option.some.inj (h1L.symm.trans h2L)
                      have hgr_eq : gr = gr' := Option.some.inj (h1R.symm.trans h2R)
                      subst hgl_eq; subst hgr_eq
                      rw [htr1] at hd1; rw [htr2] at hd2; rw [htr1, htr2] at hjoin
                      cases gl with
                      | none => simp [encodeOptSample, encodeSample, T_pos] at hd1
                      | some pl =>
                        cases gr with
                        | none => simp [encodeOptSample, encodeSample, T_pos] at hd2
                        | some pr =>
                          rcases pl with ⟨bl, l⟩; rcases pr with ⟨br, r_list⟩
                          simp only [encodeOptSample, encodeSample, T_pos, mem_ofPred_eq,
                            Sum.elim_inr] at hd1 hd2
                          subst hd1; subst hd2
                          rw [← encodeOptSample_join] at hjoin
                          simp only [encodeOptSample, Sum.elim_inr, encodeSample, joinSamples,
                            Bool.and_self, T_true, S_true, mem_ofPred_eq] at hjoin
                          rcases hjoin with ⟨v, hv, hvA⟩
                          rcases Prod.mk.inj (Sum.inr.inj hv) with ⟨_, hσ⟩
                          rcases Sigma.ext_iff.mp hσ with ⟨hlen, hfn⟩
                          dsimp only at hlen hfn
                          have hlen' : l.length + 1 + r_list.length = n := by
                            simp only [List.length_append, List.length_singleton] at hlen
                            omega
                          refine ⟨l, r_list, hlen', rfl, rfl, ?_⟩
                          subst hlen
                          convert hvA using 1
                          ext k
                          exact congr_fun (eq_of_heq hfn) k
                · rintro ⟨l, r_list, hlen, rfl, rfl, hmem⟩
                  refine ⟨d, d, ?_, ?_, ?_⟩
                  · rw [hgl']; simp [encodeOptSample, encodeSample, T_pos]
                  · rw [hgr']; simp [encodeOptSample, encodeSample, T_pos]
                  · rw [hgl', hgr', ← encodeOptSample_join]
                    simp only [encodeOptSample, Sum.elim_inr, encodeSample, joinSamples,
                      Bool.and_self, T_true, S_true, mem_ofPred_eq]
                    have hlen' : (l ++ [t - -Real.log ((u 0).1 : ℝ) / r] ++ r_list).length = n := by
                      simp only [List.length_append, List.length_singleton]
                      omega
                    refine ⟨fun k => (l ++ [t - -Real.log ((u 0).1 : ℝ) / r] ++
                      r_list).getD k.val 0, ?_, hmem⟩
                    subst hlen'
                    rfl
              rw [hnoneL, hnoneR, htrueL, htrueR, hboth]
              cases gl with
              | none =>
                cases gr with
                | none =>
                  simp only [joinSamples]
                  constructor
                  · rintro ⟨h, _, hh, _⟩; cases hh
                  · rintro (⟨_, h, _, hh, _⟩ | ⟨⟨h, _, hh, _⟩, _⟩ | ⟨l, r', _, h1, _, _⟩) <;>
                      first | cases hh | cases h1
                | some pr =>
                  rcases pr with ⟨br, r_list⟩
                  cases br
                  · simp only [joinSamples]
                    constructor
                    · rintro ⟨h, _, hh, _⟩; cases hh
                    · rintro (⟨_, h, _, hh, _⟩ | ⟨⟨h, _, hh, _⟩, _⟩ | ⟨l, r', _, h1, _, _⟩) <;>
                        first | cases hh | cases h1
                  · simp only [joinSamples]
                    constructor
                    · rintro ⟨h, hlen, hh, hmem⟩
                      exact Or.inl ⟨trivial, h, hlen, hh, hmem⟩
                    · rintro (⟨_, h, hlen, hh, hmem⟩ | ⟨⟨h, _, hh, _⟩, _⟩ | ⟨l, r', _, h1, _, _⟩)
                      · exact ⟨h, hlen, hh, hmem⟩
                      · cases hh
                      · cases h1
              | some pl =>
                rcases pl with ⟨bl, l⟩
                cases gr with
                | none =>
                  cases bl
                  · simp only [joinSamples]
                    constructor
                    · rintro ⟨h, _, hh, _⟩; cases hh
                    · rintro (⟨_, h, _, hh, _⟩ | ⟨⟨h, _, hh, _⟩, _⟩ | ⟨l', r', _, _, h2, _⟩) <;>
                        first | cases hh | cases h2
                  · simp only [joinSamples]
                    constructor
                    · rintro ⟨h, hlen, hh, hmem⟩
                      exact Or.inr (Or.inl ⟨⟨h, hlen, hh, hmem⟩, trivial⟩)
                    · rintro (⟨_, h, _, hh, _⟩ | ⟨⟨h, hlen, hh, hmem⟩, _⟩ | ⟨l', r', _, _, h2, _⟩)
                      · cases hh
                      · exact ⟨h, hlen, hh, hmem⟩
                      · cases h2
                | some pr =>
                  rcases pr with ⟨br, r_list⟩
                  cases bl <;> cases br
                  · simp only [joinSamples, Bool.false_and]
                    constructor
                    · rintro ⟨h, _, hh, _⟩; cases hh
                    · rintro (⟨h_none, _⟩ | ⟨_, h_none⟩ | ⟨l', r', _, h1, _, _⟩) <;>
                        first | cases h_none | cases h1
                  · simp only [joinSamples, Bool.false_and]
                    constructor
                    · rintro ⟨h, _, hh, _⟩; cases hh
                    · rintro (⟨h_none, _⟩ | ⟨_, h_none⟩ | ⟨l', r', _, h1, _, _⟩) <;>
                        first | cases h_none | cases h1
                  · simp only [joinSamples, Bool.and_false]
                    constructor
                    · rintro ⟨h, _, hh, _⟩; cases hh
                    · rintro (⟨h_none, _⟩ | ⟨_, h_none⟩ | ⟨l', r', _, _, h2, _⟩) <;>
                        first | cases h_none | cases h2
                  · simp only [joinSamples, Bool.and_self, Option.some.injEq, Prod.mk.injEq,
                      true_and, reduceCtorEq, false_and, and_false, false_or]
                    constructor
                    · rintro ⟨h, hlen, rfl, hmem⟩
                      refine ⟨l, r_list, ?_, rfl, rfl, hmem⟩
                      simp only [List.length_append, List.length_singleton] at hlen
                      omega
                    · rintro ⟨l', r', hlen, rfl, rfl, hmem⟩
                      refine ⟨l ++ [t - -Real.log ((u 0).1 : ℝ) / r] ++ r_list, ?_, rfl, hmem⟩
                      simp only [List.length_append, List.length_singleton]
                      omega
        · simp only [hb, false_and, iff_false, not_exists, not_and]
          intro h _ hsg' _
          rw [hsg] at hsg'
          simp only [htw', show ¬((u 0).2.1 : ℝ) < (birth i : ℝ) / ((birth i : ℝ) + death i + η)
            from hb, ↓reduceIte] at hsg'
          by_cases hbd : ((u 0).2.1 : ℝ) < ((birth i : ℝ) + death i) / ((birth i : ℝ) + death i + η)
          · simp only [hbd, ↓reduceIte] at hsg'
            cases hsg'
          · simp only [hbd, ↓reduceIte] at hsg'
            cases hsg_s : sampledGenealogy birth death η f (u 0).2.2.2
                (t - -Real.log ((u 0).1 : ℝ) / ((birth i : ℝ) + death i + η))
                (fun v => u (heapLeft v)) with
            | none => rw [hsg_s] at hsg'; simp [markShift] at hsg'
            | some ps => rw [hsg_s] at hsg'; simp [markShift] at hsg'
  rw [observedLaw_apply ν birth death η f hbirth hdeath hfinite i t ht n hA,
    measure_congr hae_set,
    (measurePreserving_splitNoise ν).measure_preimage hP_meas.nullMeasurableSet]
  let gP : (unitInterval × unitInterval × unitInterval × Regime) ×
      Noise Regime × Noise Regime → ℝ :=
    {p | P p}.indicator 1
  have hgP_int : Integrable gP ((vertexLaw ν).prod ((noiseLaw ν).prod (noiseLaw ν))) :=
    Integrable.indicator (integrable_const 1) hP_meas
  rw [← Measure.real_def, ← integral_indicator_one hP_meas, integral_prod _ hgP_int]
  have hinner : ∀ x₀ : unitInterval × unitInterval × unitInterval × Regime,
      (∫ q : Noise Regime × Noise Regime, gP (x₀, q) ∂((noiseLaw ν).prod (noiseLaw ν))) =
      let w := -Real.log (x₀.1 : ℝ) / r
      if t < w then
        if ((x₀.2.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A then 1 else 0
      else if ((x₀.2.1 : ℝ) < (birth i : ℝ) / r) then
        2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A).toReal +
          ((noiseLaw ν).prod (noiseLaw ν)
            {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
              l.length + 1 + r_list.length = n ∧
              sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
              sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
              (fun k : Fin n => (l ++ [t - w] ++ r_list).getD k.val 0) ∈ A}).toReal
      else 0 := by
    classical
    intro x₀
    by_cases htw : t < -Real.log (x₀.1 : ℝ) / r
    · simp only [htw, ↓reduceIte]
      by_cases hcond : ((x₀.2.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A
      · have h1 : ∀ q, gP (x₀, q) = 1 := fun q => by
          dsimp [gP]
          rw [indicator_of_mem (by dsimp [mem_ofPred_eq, P]; exact Or.inl ⟨htw, hcond⟩)]
          rfl
        simp [hcond, h1, integral_const]
      · have h0 : ∀ q, gP (x₀, q) = 0 := fun q => by
          dsimp [gP]
          rw [indicator_of_notMem (by dsimp [mem_ofPred_eq, P]; tauto)]
        have hcond' : ¬(x₀.2.2.1 < f ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A) :=
          fun ⟨h1, h2, h3⟩ => hcond ⟨Subtype.coe_lt_coe.mpr h1, h2, h3⟩
        simp only [h0, integral_zero]
        simp [hcond']
    · simp only [htw, ↓reduceIte]
      have htw_le : 0 ≤ t - -Real.log (x₀.1 : ℝ) / r := sub_nonneg.mpr (le_of_not_gt htw)
      by_cases hb : ((x₀.2.1 : ℝ) < (birth i : ℝ) / r)
      · simp only [hb, ↓reduceIte]
        set s := t - -Real.log (x₀.1 : ℝ) / r
        let S1 : Set (Noise Regime × Noise Regime) := {q | nonePred s q.1 ∧ truePred s q.2}
        let S2 : Set (Noise Regime × Noise Regime) := {q | truePred s q.1 ∧ nonePred s q.2}
        let S3 : Set (Noise Regime × Noise Regime) := {q | bothJoinPred s q}
        have hS1 : MeasurableSet S1 :=
          (hnone_meas.preimage (measurable_const.prodMk measurable_fst)).inter
            (htrue_meas.preimage (measurable_const.prodMk measurable_snd))
        have hS2 : MeasurableSet S2 :=
          (htrue_meas.preimage (measurable_const.prodMk measurable_fst)).inter
            (hnone_meas.preimage (measurable_const.prodMk measurable_snd))
        have hS3 : MeasurableSet S3 :=
          hboth_meas.preimage (measurable_const.prodMk measurable_id)
        have hdisj12 : Disjoint S1 S2 := by
          rw [Set.disjoint_left]
          rintro ⟨q1, q2⟩ ⟨⟨d1, hd1⟩, _⟩ ⟨⟨d2, hd2⟩, _⟩
          cases h1 : truncatedSample birth death η f q1 d1 0 i s <;>
          cases h2 : truncatedSample birth death η f q1 d2 0 i s
          · rw [h1] at hd1; simp [encodeOptSample, T_none] at hd1
          · rw [h1] at hd1; simp [encodeOptSample, T_none] at hd1
          · rw [h2] at hd2; simp [encodeOptSample, T_true] at hd2
          · have heq := (truncatedSample_mono birth death η f q1 (le_max_left d1 d2) 0 i s
            h1).symm.trans
              (truncatedSample_mono birth death η f q1 (le_max_right d1 d2) 0 i s h2)
            obtain rfl := Option.some.inj heq
            rw [h1] at hd1; rw [h2] at hd2
            dsimp only [encodeOptSample, T_none, T_true, S_true] at hd1 hd2
            have hd1' : encodeSample _ = Sum.inl () :=
              Sum.inr.inj (Set.mem_singleton_iff.mp hd1)
            rcases hd2 with ⟨v, hv, _⟩
            rw [hd1'] at hv; cases hv
        have hdisj13 : Disjoint S1 S3 := by
          rw [Set.disjoint_left]
          rintro ⟨q1, q2⟩ ⟨⟨d1, hd1⟩, _⟩ ⟨d2, _, hd2, _, _⟩
          cases h1 : truncatedSample birth death η f q1 d1 0 i s <;>
          cases h2 : truncatedSample birth death η f q1 d2 0 i s
          · rw [h1] at hd1; simp [encodeOptSample, T_none] at hd1
          · rw [h1] at hd1; simp [encodeOptSample, T_none] at hd1
          · rw [h2] at hd2; simp [encodeOptSample, T_pos] at hd2
          · have heq := (truncatedSample_mono birth death η f q1 (le_max_left d1 d2) 0 i s
              h1).symm.trans
                (truncatedSample_mono birth death η f q1 (le_max_right d1 d2) 0 i s h2)
            obtain rfl := Option.some.inj heq
            rw [h1] at hd1; rw [h2] at hd2
            dsimp only [encodeOptSample, T_none, T_pos] at hd1 hd2
            have hd1' : encodeSample _ = Sum.inl () :=
              Sum.inr.inj (Set.mem_singleton_iff.mp hd1)
            rw [hd1'] at hd2; exact hd2
        have hdisj23 : Disjoint S2 S3 := by
          rw [Set.disjoint_left]
          rintro ⟨q1, q2⟩ ⟨_, ⟨d1, hd1⟩⟩ ⟨_, d2, _, hd2, _⟩
          cases h1 : truncatedSample birth death η f q2 d1 0 i s <;>
          cases h2 : truncatedSample birth death η f q2 d2 0 i s
          · rw [h1] at hd1; simp [encodeOptSample, T_none] at hd1
          · rw [h1] at hd1; simp [encodeOptSample, T_none] at hd1
          · rw [h2] at hd2; simp [encodeOptSample, T_pos] at hd2
          · have heq := (truncatedSample_mono birth death η f q2 (le_max_left d1 d2) 0 i s
              h1).symm.trans
                (truncatedSample_mono birth death η f q2 (le_max_right d1 d2) 0 i s h2)
            obtain rfl := Option.some.inj heq
            rw [h1] at hd1; rw [h2] at hd2
            dsimp only [encodeOptSample, T_none, T_pos] at hd1 hd2
            have hd1' : encodeSample _ = Sum.inl () :=
              Sum.inr.inj (Set.mem_singleton_iff.mp hd1)
            rw [hd1'] at hd2; exact hd2
        have hind : (fun q => gP (x₀, q)) =
            fun q => S1.indicator (1 : Noise Regime × Noise Regime → ℝ) q +
              S2.indicator (1 : Noise Regime × Noise Regime → ℝ) q +
              S3.indicator (1 : Noise Regime × Noise Regime → ℝ) q := by
          ext q
          dsimp [gP]
          by_cases h1 : q ∈ S1
          · have h2 : q ∉ S2 := hdisj12.notMem_of_mem_left h1
            have h3 : q ∉ S3 := hdisj13.notMem_of_mem_left h1
            rw [indicator_of_mem (by dsimp [mem_ofPred_eq, P]; exact Or.inr ⟨htw, hb, Or.inl h1⟩)]
            simp only [indicator_of_mem h1, indicator_of_notMem h2,
              indicator_of_notMem h3, Pi.one_apply, add_zero]
          · by_cases h2 : q ∈ S2
            · have h3 : q ∉ S3 := hdisj23.notMem_of_mem_left h2
              rw [indicator_of_mem (by
                dsimp [mem_ofPred_eq, P]
                exact Or.inr ⟨htw, hb, Or.inr (Or.inl h2)⟩)]
              simp only [indicator_of_notMem h1, indicator_of_mem h2,
                indicator_of_notMem h3, Pi.one_apply, zero_add, add_zero]
            · by_cases h3 : q ∈ S3
              · rw [indicator_of_mem (by
                  dsimp [mem_ofPred_eq, P]
                  exact Or.inr ⟨htw, hb, Or.inr (Or.inr h3)⟩)]
                simp only [indicator_of_notMem h1, indicator_of_notMem h2,
                  indicator_of_mem h3, Pi.one_apply, zero_add]
              · have hnotP : ¬ P (x₀, q) := by
                  rintro (⟨h_tw, _⟩ | ⟨_, _, (h | h | h)⟩)
                  · exact absurd h_tw htw
                  · exact h1 h
                  · exact h2 h
                  · exact h3 h
                rw [indicator_of_notMem (by simpa [mem_ofPred_eq] using hnotP)]
                simp only [indicator_of_notMem h1, indicator_of_notMem h2,
                  indicator_of_notMem h3, add_zero]
        have hI1 : Integrable (S1.indicator (1 : Noise Regime × Noise Regime → ℝ))
            ((noiseLaw ν).prod (noiseLaw ν)) :=
          Integrable.indicator (integrable_const 1) hS1
        have hI2 : Integrable (S2.indicator (1 : Noise Regime × Noise Regime → ℝ))
            ((noiseLaw ν).prod (noiseLaw ν)) :=
          Integrable.indicator (integrable_const 1) hS2
        have hI3 : Integrable (S3.indicator (1 : Noise Regime × Noise Regime → ℝ))
            ((noiseLaw ν).prod (noiseLaw ν)) :=
          Integrable.indicator (integrable_const 1) hS3
        rw [hind, integral_add
            (f := fun q => S1.indicator (1 : Noise Regime × Noise Regime → ℝ) q +
              S2.indicator (1 : Noise Regime × Noise Regime → ℝ) q)
            (g := S3.indicator (1 : Noise Regime × Noise Regime → ℝ))
            (hI1.add hI2) hI3, integral_add hI1 hI2,
          integral_indicator_one hS1, integral_indicator_one hS2, integral_indicator_one hS3]
        simp_rw [Measure.real_def]
        have hmN : noiseLaw ν {u | nonePred s u} =
            noiseLaw ν {u | sampledGenealogy birth death η f i s u = none} :=
          measure_congr (hnone_ae s htw_le)
        have hmT : noiseLaw ν {u | truePred s u} =
            observedLaw ν birth death η f i s n A := by
          rw [observedLaw_apply ν birth death η f hbirth hdeath hfinite i s htw_le n hA]
          exact measure_congr (htrue_ae s htw_le)
        have hS1_val : ((noiseLaw ν).prod (noiseLaw ν) S1).toReal =
            E ν birth death η f i s * (observedLaw ν birth death η f i s n A).toReal := by
          have hprod : S1 = {u | nonePred s u} ×ˢ {u | truePred s u} := rfl
          rw [hprod, Measure.prod_prod, ENNReal.toReal_mul, hmN, hmT]; rfl
        have hS2_val : ((noiseLaw ν).prod (noiseLaw ν) S2).toReal =
            (observedLaw ν birth death η f i s n A).toReal * E ν birth death η f i s := by
          have hprod : S2 = {u | truePred s u} ×ˢ {u | nonePred s u} := rfl
          rw [hprod, Measure.prod_prod, ENNReal.toReal_mul, hmN, hmT]; rfl
        have hS3_ae : S3 =ᵐ[(noiseLaw ν).prod (noiseLaw ν)]
            {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
              l.length + 1 + r_list.length = n ∧
              sampledGenealogy birth death η f i s q.1 = some (true, l) ∧
              sampledGenealogy birth death η f i s q.2 = some (true, r_list) ∧
              (fun k : Fin n => (l ++ [s] ++ r_list).getD k.val 0) ∈ A} := by
          have hae1 : ∀ᵐ q : Noise Regime × Noise Regime ∂((noiseLaw ν).prod (noiseLaw ν)),
              ∃ d₁ g₁, truncatedSample birth death η f q.1 d₁ 0 i s = some g₁ :=
            measurePreserving_fst.quasiMeasurePreserving.ae (hfinite i s htw_le)
          have hae2 : ∀ᵐ q : Noise Regime × Noise Regime ∂((noiseLaw ν).prod (noiseLaw ν)),
              ∃ d₂ g₂, truncatedSample birth death η f q.2 d₂ 0 i s = some g₂ :=
            measurePreserving_snd.quasiMeasurePreserving.ae (hfinite i s htw_le)
          filter_upwards [hae1, hae2] with ⟨q1, q2⟩ ⟨d1, g1, hd1⟩ ⟨d2, g2, hd2⟩
          have hsg1 := sampledGenealogy_eq_of_truncatedSample birth death η f q1 i s hd1
          have hsg2 := sampledGenealogy_eq_of_truncatedSample birth death η f q2 i s hd2
          simp only [hsg1, hsg2]
          constructor
          · rintro ⟨d1', d2', h1', h2', hjoin⟩
            cases htr1 : truncatedSample birth death η f q1 d1' 0 i s with
            | none => rw [htr1] at h1'; simp [encodeOptSample, T_pos] at h1'
            | some g1' =>
              cases htr2 : truncatedSample birth death η f q2 d2' 0 i s with
              | none => rw [htr2] at h2'; simp [encodeOptSample, T_pos] at h2'
              | some g2' =>
                have hg1 := Option.some.inj
                  ((truncatedSample_mono birth death η f q1 (le_max_left d1 d1') 0 i s
                    hd1).symm.trans
                    (truncatedSample_mono birth death η f q1 (le_max_right d1 d1') 0 i s htr1))
                have hg2 := Option.some.inj
                  ((truncatedSample_mono birth death η f q2 (le_max_left d2 d2') 0 i s
                    hd2).symm.trans
                    (truncatedSample_mono birth death η f q2 (le_max_right d2 d2') 0 i s htr2))
                subst hg1; subst hg2
                rw [htr1] at h1'; rw [htr2] at h2'; rw [htr1, htr2] at hjoin
                cases g1 with
                | none => simp [encodeOptSample, encodeSample, T_pos] at h1'
                | some p1 =>
                  cases g2 with
                  | none => simp [encodeOptSample, encodeSample, T_pos] at h2'
                  | some p2 =>
                    rcases p1 with ⟨b1, l⟩; rcases p2 with ⟨b2, r_list⟩
                    simp only [encodeOptSample, encodeSample, T_pos, mem_ofPred_eq,
                      Sum.elim_inr] at h1' h2'
                    subst h1'; subst h2'
                    rw [← encodeOptSample_join] at hjoin
                    simp only [encodeOptSample, Sum.elim_inr, encodeSample, joinSamples,
                      Bool.and_self, T_true, S_true, mem_ofPred_eq] at hjoin
                    rcases hjoin with ⟨v, hv, hvA⟩
                    rcases Prod.mk.inj (Sum.inr.inj hv) with ⟨_, hσ⟩
                    rcases Sigma.ext_iff.mp hσ with ⟨hlen, hfn⟩
                    dsimp only at hlen hfn
                    refine ⟨l, r_list, ?_, rfl, rfl, ?_⟩
                    · simp only [List.length_append, List.length_singleton] at hlen; omega
                    · subst hlen; convert hvA using 1; ext k; exact congr_fun (eq_of_heq hfn) k
          · rintro ⟨l, r_list, hlen, rfl, rfl, hmem⟩
            refine ⟨d1, d2, ?_, ?_, ?_⟩
            · rw [hd1]; simp [encodeOptSample, encodeSample, T_pos]
            · rw [hd2]; simp [encodeOptSample, encodeSample, T_pos]
            · rw [hd1, hd2, ← encodeOptSample_join]
              simp only [encodeOptSample, Sum.elim_inr, encodeSample, joinSamples, Bool.and_self,
                T_true, S_true, mem_ofPred_eq]
              have hlen' : (l ++ [s] ++ r_list).length = n := by
                simp only [List.length_append, List.length_singleton]; omega
              refine ⟨fun k => (l ++ [s] ++ r_list).getD k.val 0, ?_, hmem⟩
              subst hlen'; rfl
        rw [hS1_val, hS2_val, measure_congr hS3_ae]
        ring
      · simp only [hb, ↓reduceIte]
        have h0 : ∀ q, gP (x₀, q) = 0 := fun q => by
          dsimp [gP]; rw [indicator_of_notMem (by dsimp [mem_ofPred_eq, P]; tauto)]
        simp [h0]
  simp_rw [hinner]
  let trueAux (s : ℝ) : ℝ := (noiseLaw ν {u | truePred s u}).toReal
  let bothAux (s : ℝ) : ℝ := ((noiseLaw ν).prod (noiseLaw ν) {q | bothJoinPred s q}).toReal
  have htrueAux_meas : Measurable trueAux := by
    have hm : Measurable (fun s : ℝ =>
        ∫⁻ u : Noise Regime, {p : ℝ × Noise Regime | truePred p.1 p.2}.indicator 1 (s, u)
          ∂noiseLaw ν) :=
      Measurable.lintegral_prod_right (measurable_const.indicator htrue_meas)
    convert hm.ennreal_toReal using 1
    ext s
    dsimp [trueAux]
    have heq : (fun u : Noise Regime =>
        {p : ℝ × Noise Regime | truePred p.1 p.2}.indicator (1 : ℝ × Noise Regime → ℝ≥0∞) (s, u)) =
        {u : Noise Regime | truePred s u}.indicator 1 := by
      ext u; by_cases h : truePred s u <;> simp [h]
    have hs_meas : MeasurableSet {u : Noise Regime | truePred s u} :=
      htrue_meas.preimage (measurable_const.prodMk measurable_id)
    rw [heq, lintegral_indicator_one hs_meas]
  have hbothAux_meas : Measurable bothAux := by
    have hm : Measurable (fun s : ℝ =>
        ∫⁻ q : Noise Regime × Noise Regime,
          {p : ℝ × Noise Regime × Noise Regime | bothJoinPred p.1 p.2}.indicator 1 (s, q)
          ∂((noiseLaw ν).prod (noiseLaw ν))) :=
      Measurable.lintegral_prod_right (measurable_const.indicator hboth_meas)
    convert hm.ennreal_toReal using 1
    ext s
    dsimp [bothAux]
    have heq : (fun q : Noise Regime × Noise Regime =>
        {p : ℝ × Noise Regime × Noise Regime | bothJoinPred p.1 p.2}.indicator
          (1 : ℝ × Noise Regime × Noise Regime → ℝ≥0∞) (s, q)) =
        {q : Noise Regime × Noise Regime | bothJoinPred s q}.indicator 1 := by
      ext q; by_cases h : bothJoinPred s q <;> simp [h]
    have hs_meas : MeasurableSet {q : Noise Regime × Noise Regime | bothJoinPred s q} :=
      hboth_meas.preimage (measurable_const.prodMk measurable_id)
    rw [heq, lintegral_indicator_one hs_meas]
  have htrueAux_eq : ∀ s, 0 ≤ s → trueAux s = (observedLaw ν birth death η f i s n A).toReal := by
    intro s hs
    dsimp [trueAux]
    rw [observedLaw_apply ν birth death η f hbirth hdeath hfinite i s hs n hA]
    exact congrArg ENNReal.toReal (measure_congr (htrue_ae s hs))
  have hbothAux_eq : ∀ s, 0 ≤ s → bothAux s = ((noiseLaw ν).prod (noiseLaw ν)
      {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
        l.length + 1 + r_list.length = n ∧
        sampledGenealogy birth death η f i s q.1 = some (true, l) ∧
        sampledGenealogy birth death η f i s q.2 = some (true, r_list) ∧
        (fun k : Fin n => (l ++ [s] ++ r_list).getD k.val 0) ∈ A}).toReal := by
    intro s hs
    dsimp [bothAux]
    have hae1 : ∀ᵐ q : Noise Regime × Noise Regime ∂((noiseLaw ν).prod (noiseLaw ν)),
        ∃ d₁ g₁, truncatedSample birth death η f q.1 d₁ 0 i s = some g₁ :=
      measurePreserving_fst.quasiMeasurePreserving.ae (hfinite i s hs)
    have hae2 : ∀ᵐ q : Noise Regime × Noise Regime ∂((noiseLaw ν).prod (noiseLaw ν)),
        ∃ d₂ g₂, truncatedSample birth death η f q.2 d₂ 0 i s = some g₂ :=
      measurePreserving_snd.quasiMeasurePreserving.ae (hfinite i s hs)
    refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [hae1, hae2] with ⟨q1, q2⟩ ⟨d1, g1, hd1⟩ ⟨d2, g2, hd2⟩
    have hsg1 := sampledGenealogy_eq_of_truncatedSample birth death η f q1 i s hd1
    have hsg2 := sampledGenealogy_eq_of_truncatedSample birth death η f q2 i s hd2
    simp only [hsg1, hsg2]
    constructor
    · rintro ⟨d1', d2', h1', h2', hjoin⟩
      cases htr1 : truncatedSample birth death η f q1 d1' 0 i s with
      | none => rw [htr1] at h1'; simp [encodeOptSample, T_pos] at h1'
      | some g1' =>
        cases htr2 : truncatedSample birth death η f q2 d2' 0 i s with
        | none => rw [htr2] at h2'; simp [encodeOptSample, T_pos] at h2'
        | some g2' =>
          have hg1 := Option.some.inj
            ((truncatedSample_mono birth death η f q1 (le_max_left d1 d1') 0 i s hd1).symm.trans
              (truncatedSample_mono birth death η f q1 (le_max_right d1 d1') 0 i s htr1))
          have hg2 := Option.some.inj
            ((truncatedSample_mono birth death η f q2 (le_max_left d2 d2') 0 i s hd2).symm.trans
              (truncatedSample_mono birth death η f q2 (le_max_right d2 d2') 0 i s htr2))
          subst hg1; subst hg2
          rw [htr1] at h1'; rw [htr2] at h2'; rw [htr1, htr2] at hjoin
          cases g1 with
          | none => simp [encodeOptSample, encodeSample, T_pos] at h1'
          | some p1 =>
            cases g2 with
            | none => simp [encodeOptSample, encodeSample, T_pos] at h2'
            | some p2 =>
              rcases p1 with ⟨b1, l⟩; rcases p2 with ⟨b2, r_list⟩
              simp only [encodeOptSample, encodeSample, T_pos, mem_ofPred_eq,
                Sum.elim_inr] at h1' h2'
              subst h1'; subst h2'
              rw [← encodeOptSample_join] at hjoin
              simp only [encodeOptSample, Sum.elim_inr, encodeSample, joinSamples,
                Bool.and_self, T_true, S_true, mem_ofPred_eq] at hjoin
              rcases hjoin with ⟨v, hv, hvA⟩
              rcases Prod.mk.inj (Sum.inr.inj hv) with ⟨_, hσ⟩
              rcases Sigma.ext_iff.mp hσ with ⟨hlen, hfn⟩
              dsimp only at hlen hfn
              refine ⟨l, r_list, ?_, rfl, rfl, ?_⟩
              · simp only [List.length_append, List.length_singleton] at hlen; omega
              · subst hlen; convert hvA using 1; ext k; exact congr_fun (eq_of_heq hfn) k
    · rintro ⟨l, r_list, hlen, rfl, rfl, hmem⟩
      refine ⟨d1, d2, ?_, ?_, ?_⟩
      · rw [hd1]; simp [encodeOptSample, encodeSample, T_pos]
      · rw [hd2]; simp [encodeOptSample, encodeSample, T_pos]
      · rw [hd1, hd2, ← encodeOptSample_join]
        simp only [encodeOptSample, Sum.elim_inr, encodeSample, joinSamples, Bool.and_self,
          T_true, S_true, mem_ofPred_eq]
        have hlen' : (l ++ [s] ++ r_list).length = n := by
          simp only [List.length_append, List.length_singleton]; omega
        refine ⟨fun k => (l ++ [s] ++ r_list).getD k.val 0, ?_, hmem⟩
        subst hlen'; rfl
  let G : unitInterval × unitInterval × unitInterval × Regime → ℝ := fun x₀ =>
    let w := -Real.log (x₀.1 : ℝ) / r
    if t < w then
      if ((x₀.2.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A then 1 else 0
    else if ((x₀.2.1 : ℝ) < (birth i : ℝ) / r) then
      2 * E_aux ν birth death η f i (t - w) * trueAux (t - w) + bothAux (t - w)
    else 0
  have hG_eq : ∀ x₀, (let w := -Real.log (x₀.1 : ℝ) / r;
      if t < w then
        if ((x₀.2.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A then 1 else 0
      else if ((x₀.2.1 : ℝ) < (birth i : ℝ) / r) then
        2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A).toReal +
          ((noiseLaw ν).prod (noiseLaw ν)
            {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
              l.length + 1 + r_list.length = n ∧
              sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
              sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
              (fun k : Fin n => (l ++ [t - w] ++ r_list).getD k.val 0) ∈ A}).toReal
      else 0) = G x₀ := by
    intro x₀
    dsimp only [G]
    by_cases htw : t < -Real.log (x₀.1 : ℝ) / r
    · simp [htw]
    · have htw_le : 0 ≤ t - -Real.log (x₀.1 : ℝ) / r := sub_nonneg.mpr (le_of_not_gt htw)
      simp only [htw, ↓reduceIte]
      split_ifs
      · rw [E_eq_E_aux ν birth death η f hfinite htw_le,
          htrueAux_eq _ htw_le, hbothAux_eq _ htw_le]
      · rfl
  simp_rw [hG_eq]
  have hE_aux_meas := measurable_E_aux ν birth death η f hbirth hdeath
  have hG_meas : Measurable G := by
    have hu1 : Measurable fun x₀ : unitInterval × unitInterval × unitInterval × Regime =>
        (x₀.1 : ℝ) := continuous_subtype_val.measurable.comp measurable_fst
    have hu2 : Measurable fun x₀ : unitInterval × unitInterval × unitInterval × Regime =>
        (x₀.2.1 : ℝ) :=
      continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd)
    have hu3 : Measurable fun x₀ : unitInterval × unitInterval × unitInterval × Regime =>
        (x₀.2.2.1 : ℝ) :=
      continuous_subtype_val.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hw : Measurable fun x₀ : unitInterval × unitInterval × unitInterval × Regime =>
        -Real.log (x₀.1 : ℝ) / r :=
      (Real.measurable_log.comp hu1).neg.div_const r
    have hc : MeasurableSet {x₀ : unitInterval × unitInterval × unitInterval × Regime |
        ((x₀.2.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A} := by
      by_cases h : n = 0 ∧ (0 : Fin n → ℝ) ∈ A
      · rw [show {x₀ : unitInterval × unitInterval × unitInterval × Regime |
            ((x₀.2.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A} =
            {x₀ | (x₀.2.2.1 : ℝ) < f} from by ext x₀; simp [h]]
        exact measurableSet_lt hu3 measurable_const
      · simp [h]
    refine Measurable.ite (measurableSet_lt measurable_const hw)
      (Measurable.ite hc measurable_const measurable_const)
      (Measurable.ite (measurableSet_lt hu2 measurable_const)
        (((measurable_const.mul (hE_aux_meas.comp
          (measurable_const.prodMk (measurable_const.sub hw)))).mul
          (htrueAux_meas.comp (measurable_const.sub hw))).add
          (hbothAux_meas.comp (measurable_const.sub hw)))
        measurable_const)
  have hG_bound : ∀ x₀, ‖G x₀‖ ≤ 3 := by
    intro x₀
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_le]
    have h01 : ∀ {α : Type u_1} [MeasurableSpace α] (μ : Measure α) (s : Set α),
        [IsProbabilityMeasure μ] → 0 ≤ (μ s).toReal ∧ (μ s).toReal ≤ 1 := fun μ s _ => by
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      calc (μ s).toReal ≤ (μ univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
        _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
    by_cases htw : t < -Real.log (x₀.1 : ℝ) / r
    · simp only [htw, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [htw, ↓reduceIte]
      split_ifs
      · have hE := h01 (noiseLaw ν)
          {u : Noise Regime | ∃ d, truncatedSample birth death η f u d 0 i
            (t - -Real.log (x₀.1 : ℝ) / r) = some none}
        have hT := h01 (noiseLaw ν) {u | truePred (t - -Real.log (x₀.1 : ℝ) / r) u}
        have hB := h01 ((noiseLaw ν).prod (noiseLaw ν))
          {q | bothJoinPred (t - -Real.log (x₀.1 : ℝ) / r) q}
        change -3 ≤ 2 * (noiseLaw ν _).toReal * (noiseLaw ν _).toReal +
          ((noiseLaw ν).prod (noiseLaw ν) _).toReal ∧
          2 * (noiseLaw ν _).toReal * (noiseLaw ν _).toReal +
          ((noiseLaw ν).prod (noiseLaw ν) _).toReal ≤ 3
        constructor <;> nlinarith [hE.1, hE.2, hT.1, hT.2, hB.1, hB.2]
      · norm_num
  have hG_int : Integrable G (vertexLaw ν) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 3 (ae_of_all _ hG_bound)
  dsimp only [vertexLaw] at hG_int ⊢
  rw [integral_prod G hG_int]
  let H : ℝ → ℝ := fun w =>
    if t < w then (if n = 0 ∧ (0 : Fin n → ℝ) ∈ A then (f : ℝ) else 0)
    else (birth i : ℝ) / r *
      (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A).toReal +
        ((noiseLaw ν).prod (noiseLaw ν)
          {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
            l.length + 1 + r_list.length = n ∧
            sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
            sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
            (fun k : Fin n => (l ++ [t - w] ++ r_list).getD k.val 0) ∈ A}).toReal)
  have houter : ∀ u₁ : unitInterval,
      (∫ y : unitInterval × unitInterval × Regime, G (u₁, y)
        ∂((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod ν))) =
      H (-Real.log (u₁ : ℝ) / r) := by
    intro u₁
    let w := -Real.log (u₁ : ℝ) / r
    by_cases htw : t < w
    · have hconst : ∀ y : unitInterval × unitInterval × Regime,
          G (u₁, y) = if ((y.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A
            then (1 : ℝ) else 0 := by
        intro y; simp [G, w, htw]
      simp_rw [hconst]
      by_cases hcond : n = 0 ∧ (0 : Fin n → ℝ) ∈ A
      · have hconst2 : ∀ y : unitInterval × unitInterval × Regime,
            (if ((y.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A
              then (1 : ℝ) else (0 : ℝ)) =
            if (y.2.1 : ℝ) < f then 1 else 0 := fun y => by simp only [hcond, and_true]
        simp_rw [hconst2]
        have hint_f : Integrable (fun y : unitInterval × unitInterval × Regime =>
            if (y.2.1 : ℝ) < f then (1 : ℝ) else 0)
            ((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod ν)) :=
          Integrable.of_bound (Measurable.ite (measurableSet_lt
            (continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd))
            measurable_const) measurable_const measurable_const).aestronglyMeasurable 1
            (ae_of_all _ fun y => by split_ifs <;> norm_num)
        rw [integral_prod _ hint_f]
        have hinner_f : (∫ z : unitInterval × Regime,
            (if (z.1 : ℝ) < f then (1 : ℝ) else 0)
            ∂((volume : Measure unitInterval).prod ν)) = (f : ℝ) := by
          have hint_z : Integrable (fun z : unitInterval × Regime =>
              if (z.1 : ℝ) < f then (1 : ℝ) else (0 : ℝ))
              ((volume : Measure unitInterval).prod ν) :=
            Integrable.of_bound (Measurable.ite (measurableSet_lt
              (continuous_subtype_val.measurable.comp measurable_fst) measurable_const)
              measurable_const measurable_const).aestronglyMeasurable 1
              (ae_of_all _ fun z => by split_ifs <;> norm_num)
          rw [integral_prod _ hint_z]
          have hcon : ∀ x : unitInterval,
              (∫ _ : Regime, (if (x : ℝ) < f then (1 : ℝ) else 0) ∂ν) =
              if (x : ℝ) < f then 1 else 0 := fun x => by
            rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
          simp_rw [hcon]
          have hI : (fun u₃ : unitInterval => if (u₃ : ℝ) < f then (1 : ℝ) else (0 : ℝ)) =
              (Iio f).indicator (fun _ => (1 : ℝ)) := by
            ext u₃
            by_cases h : u₃ < f
            · simp [Subtype.coe_lt_coe.mpr h, mem_Iio.mpr h]
            · simp [show ¬ ((u₃ : ℝ) < f) by simpa [Subtype.coe_lt_coe] using h,
                notMem_Iio.mpr (le_of_not_gt h)]
          rw [hI, show (fun _ : unitInterval => (1 : ℝ)) = 1 from rfl,
            integral_indicator_one measurableSet_Iio, Measure.real_def, unitInterval.volume_Iio,
            ENNReal.toReal_ofReal f.2.1]
        simp_rw [hinner_f]
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
        dsimp only [H]
        simp only [show t < -Real.log (u₁ : ℝ) / r from htw, ↓reduceIte, hcond, and_self]
      · have h0 : ∀ y : unitInterval × unitInterval × Regime,
            (if ((y.2.1 : ℝ) < f) ∧ n = 0 ∧ (0 : Fin n → ℝ) ∈ A
              then (1 : ℝ) else 0) = 0 := fun y =>
          ite_eq_right_iff.mpr (fun ⟨_, h2, h3⟩ => False.elim (hcond ⟨h2, h3⟩))
        simp_rw [h0]
        rw [integral_zero]
        dsimp only [H]
        rw [ite_eq_left_iff.mpr (fun h' => False.elim (h' htw)),
          ite_eq_right_iff.mpr (fun h' => False.elim (hcond h'))]
    · have htw_le : 0 ≤ t - w := sub_nonneg.mpr (le_of_not_gt htw)
      let c := 2 * E ν birth death η f i (t - w) *
          (observedLaw ν birth death η f i (t - w) n A).toReal +
        ((noiseLaw ν).prod (noiseLaw ν)
          {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
            l.length + 1 + r_list.length = n ∧
            sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
            sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
            (fun k : Fin n => (l ++ [t - w] ++ r_list).getD k.val 0) ∈ A}).toReal
      have hG_notw : ∀ y : unitInterval × unitInterval × Regime,
          G (u₁, y) = if (y.1 : ℝ) < (birth i : ℝ) / r then c else 0 := by
        intro y
        dsimp only [G]
        change (if t < w then _ else _) = _
        simp only [htw, ↓reduceIte]
        split_ifs
        · dsimp only [c]
          rw [← E_eq_E_aux ν birth death η f hfinite htw_le,
            ← htrueAux_eq _ htw_le, ← hbothAux_eq _ htw_le]
        · rfl
      simp_rw [hG_notw]
      have hint_y : Integrable (fun y : unitInterval × unitInterval × Regime =>
          if (y.1 : ℝ) < (birth i : ℝ) / r then c else 0)
          ((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod ν)) :=
        Integrable.of_bound (Measurable.ite (measurableSet_lt
          (continuous_subtype_val.measurable.comp measurable_fst) measurable_const)
          measurable_const measurable_const).aestronglyMeasurable |c|
          (ae_of_all _ fun y => by split_ifs <;> simp)
      rw [integral_prod _ hint_y]
      have hcon : ∀ u₂ : unitInterval,
          (∫ _ : unitInterval × Regime,
            (if (u₂ : ℝ) < (birth i : ℝ) / r then c else 0)
            ∂((volume : Measure unitInterval).prod ν)) =
          if (u₂ : ℝ) < (birth i : ℝ) / r then c else 0 := fun u₂ => by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      simp_rw [hcon]
      have hbr_nn : 0 ≤ (birth i : ℝ) / r := by positivity
      have hbr_le : (birth i : ℝ) / r ≤ 1 := by
        rw [div_le_one hrpos]
        have hd0 : (0 : ℝ) ≤ death i := (death i).2
        have hη0 : (0 : ℝ) ≤ η := η.2
        dsimp [r]; linarith
      have hI : (fun u₂ : unitInterval => if (u₂ : ℝ) < (birth i : ℝ) / r then c else 0) =
          (Iio ⟨(birth i : ℝ) / r, hbr_nn, hbr_le⟩).indicator (fun _ => c) := by
        ext u₂
        by_cases h : (u₂ : ℝ) < (birth i : ℝ) / r
        · have hmem : u₂ ∈ Iio (⟨(birth i : ℝ) / r, hbr_nn, hbr_le⟩ : unitInterval) := h
          simp only [h, ↓reduceIte, indicator_of_mem hmem]
        · have hnmem : u₂ ∉ Iio (⟨(birth i : ℝ) / r, hbr_nn, hbr_le⟩ : unitInterval) := h
          simp only [h, ↓reduceIte, indicator_of_notMem hnmem]
      rw [hI, integral_indicator measurableSet_Iio, integral_const, Measure.real_def,
        Measure.restrict_apply_univ, unitInterval.volume_Iio,
        ENNReal.toReal_ofReal hbr_nn, smul_eq_mul]
      dsimp only [H, w, c]
      simp only [show ¬ t < -Real.log (u₁ : ℝ) / r from htw, ↓reduceIte]
  simp_rw [houter]
  -- Wait: `H` used `E`, `observedLaw`, `bothJoinSet` which equal `E_aux`, `trueAux`, `bothAux` on
  -- `w ≤ t`!
  -- Actually `hH_meas` above used `H` directly which might not be defeq to `E_aux`;
  -- let's define `H_aux` and show `H = H_aux` on `ℝ` or apply `integral_unitInterval_exp_wait` to
  -- `H_aux`!
  let H_aux : ℝ → ℝ := fun w =>
    if t < w then (if n = 0 ∧ (0 : Fin n → ℝ) ∈ A then (f : ℝ) else 0)
    else (birth i : ℝ) / r *
      (2 * E_aux ν birth death η f i (t - w) * trueAux (t - w) + bothAux (t - w))
  have hH_eq : ∀ w, H w = H_aux w := by
    intro w
    dsimp [H, H_aux]
    by_cases htw : t < w
    · simp [htw]
    · have htw_le : 0 ≤ t - w := sub_nonneg.mpr (le_of_not_gt htw)
      simp only [htw, ↓reduceIte]
      rw [E_eq_E_aux ν birth death η f hfinite htw_le,
        htrueAux_eq _ htw_le, hbothAux_eq _ htw_le]
  simp_rw [hH_eq]
  have hH_aux_meas : Measurable H_aux := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const ?_
    exact measurable_const.mul (((measurable_const.mul (hE_aux_meas.comp
      (measurable_const.prodMk (measurable_const.sub measurable_id)))).mul
      (htrueAux_meas.comp (measurable_const.sub measurable_id))).add
      (hbothAux_meas.comp (measurable_const.sub measurable_id)))
  have hH_aux_bound : ∀ w, ‖H_aux w‖ ≤ 3 := by
    intro w
    dsimp [H_aux]
    rw [abs_le]
    have h01 : ∀ {α : Type u_1} [MeasurableSpace α] (μ : Measure α) (s : Set α),
        [IsProbabilityMeasure μ] → 0 ≤ (μ s).toReal ∧ (μ s).toReal ≤ 1 := fun μ s _ => by
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      calc (μ s).toReal ≤ (μ univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
        _ = 1 := by rw [measure_univ, ENNReal.toReal_one]
    by_cases htw : t < w
    · simp only [htw, ↓reduceIte]
      split_ifs
      · constructor <;> linarith [f.2.1, f.2.2]
      · norm_num
    · simp only [htw, ↓reduceIte]
      have hE := h01 (noiseLaw ν)
        {u : Noise Regime | ∃ d, truncatedSample birth death η f u d 0 i (t - w) = some none}
      have hT := h01 (noiseLaw ν) {u | truePred (t - w) u}
      have hB := h01 ((noiseLaw ν).prod (noiseLaw ν)) {q | bothJoinPred (t - w) q}
      have hbr_nn : 0 ≤ (birth i : ℝ) / r := by positivity
      have hbr_le : (birth i : ℝ) / r ≤ 1 := by
        rw [div_le_one hrpos]
        have hd0 : (0 : ℝ) ≤ death i := (death i).2
        have hη0 : (0 : ℝ) ≤ η := η.2
        dsimp [r]; linarith
      have hmid : 0 ≤ 2 * E_aux ν birth death η f i (t - w) * trueAux (t - w) + bothAux (t - w) ∧
          2 * E_aux ν birth death η f i (t - w) * trueAux (t - w) + bothAux (t - w) ≤ 3 := by
        dsimp only [E_aux, trueAux, bothAux]
        constructor <;> nlinarith [hE.1, hE.2, hT.1, hT.2, hB.1, hB.2]
      constructor <;> nlinarith [hmid.1, hmid.2, hbr_nn, hbr_le]
  rw [integral_unitInterval_exp_wait hrpos hH_aux_meas]
  have hint_all : IntegrableOn (fun w => r * Real.exp (-r * w) * H_aux w) (Ioi 0) := by
    refine ((integrableOn_Ioi_exp_mul hrpos 0).const_mul (3 : ℝ)).mono' ?_ ?_
    · exact ((measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id))).mul hH_aux_meas).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hrpos.le (Real.exp_pos _).le)]
      calc r * Real.exp (-r * w) * |H_aux w|
          ≤ r * Real.exp (-r * w) * 3 :=
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hH_aux_bound w)
              (mul_nonneg hrpos.le (Real.exp_pos _).le)
        _ = 3 * (r * Real.exp (-r * w)) := by ring
  have heq_Ioo : Set.EqOn (fun w => r * Real.exp (-r * w) * H_aux w)
      (fun w => (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A).toReal +
          ((noiseLaw ν).prod (noiseLaw ν)
            {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
              l.length + 1 + r_list.length = n ∧
              sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
              sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
              (fun k : Fin n => (l ++ [t - w] ++ r_list).getD k.val 0) ∈ A}).toReal))
      (Ioo 0 t) := by
    intro w hw
    have htw : ¬ t < w := not_lt.mpr (le_of_lt hw.2)
    have htw_le : 0 ≤ t - w := sub_nonneg.mpr (le_of_lt hw.2)
    dsimp [H_aux]
    simp only [htw, ↓reduceIte]
    rw [← htrueAux_eq _ htw_le, ← hbothAux_eq _ htw_le,
      ← E_eq_E_aux ν birth death η f hfinite htw_le]
    field_simp [hrpos.ne']
  refine ⟨?_, ?_⟩
  · have hIoi : ∫ w in Ioi (0 : ℝ), (r * Real.exp (-r * w)) * H_aux w =
        (∫ w in Ioo (0 : ℝ) t, (r * Real.exp (-r * w)) * H_aux w) +
        (∫ w in Ioi t, (r * Real.exp (-r * w)) * H_aux w) := by
      have hsplit_Ioi : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := Ioc_disjoint_Ioi_same
      rw [hsplit_Ioi, setIntegral_union hdisj measurableSet_Ioi
        (hint_all.mono_set (Ioc_subset_Ioi_self)) (hint_all.mono_set (Ioi_subset_Ioi ht)),
        integral_Ioc_eq_integral_Ioo]
    rw [hIoi, add_comm]
    congr 1
    · by_cases hcond : n = 0 ∧ (0 : Fin n → ℝ) ∈ A
      · have heq : Set.EqOn (fun w => r * Real.exp (-r * w) * H_aux w)
            (fun w => (f : ℝ) * (r * Real.exp (-r * w))) (Ioi t) := by
          intro w hw
          have htw : t < w := hw
          simp only [H_aux, htw, ↓reduceIte, hcond, and_self]
          ring
        rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
          integral_Ioi_exp_mul hrpos t]
        simp [hcond]; ring
      · have heq : Set.EqOn (fun w => r * Real.exp (-r * w) * H_aux w) 0 (Ioi t) := by
          intro w hw
          have htw : t < w := hw
          simp [H_aux, htw, hcond]
        rw [setIntegral_congr_fun measurableSet_Ioi heq]
        simp [hcond]
    · exact setIntegral_congr_fun measurableSet_Ioo heq_Ioo
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (hint_all.mono_set Ioo_subset_Ioi_self).congr_fun heq_Ioo measurableSet_Ioo

open Classical in
private lemma observedLaw_renewal_above {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (i : Regime) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (n : ℕ)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    (hA_sub : A ⊆ {x : Fin n → ℝ | ∀ k, x k ∈ Ioo 0 a}) :
    let r : ℝ := (birth i : ℝ) + death i + η
    0 < r →
    (observedLaw ν birth death η f i t n A).toReal =
      Real.exp (-r * (t - a)) * (observedLaw ν birth death η f i a n A).toReal +
      ∫ u in a..t, Real.exp (-r * (t - u)) * 2 * (birth i : ℝ) * E ν birth death η f i u *
        (observedLaw ν birth death η f i u n A).toReal := by
  intro r hrpos
  let F : ℝ → ℝ := fun s => (observedLaw ν birth death η f i s n A).toReal
  let B : ℝ → ℝ := fun s => ((noiseLaw ν).prod (noiseLaw ν)
    {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
      l.length + 1 + r_list.length = n ∧
      sampledGenealogy birth death η f i s q.1 = some (true, l) ∧
      sampledGenealogy birth death η f i s q.2 = some (true, r_list) ∧
      (fun k : Fin n => (l ++ [s] ++ r_list).getD k.val 0) ∈ A}).toReal
  have hF_split : ∀ s, 0 ≤ s →
      F s = (if n = 0 ∧ (0 : Fin n → ℝ) ∈ A then Real.exp (-r * s) * (f : ℝ) else 0) +
        ∫ w in (0 : ℝ)..s, (birth i : ℝ) * Real.exp (-r * w) *
          (2 * E ν birth death η f i (s - w) * F (s - w) + B (s - w)) := by
    intro s hs
    change ((observedLaw ν birth death η f i s n) A).toReal = _
    rw [(observedLaw_split_step ν birth death η f hbirth hdeath hfinite i s hs n hA hrpos).1]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs]
  have hint_on : ∀ s, 0 ≤ s → IntervalIntegrable
      (fun w => (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (s - w) * F (s - w) + B (s - w))) volume 0 s :=
    fun s hs => (observedLaw_split_step ν birth death η f hbirth hdeath hfinite i s hs n hA hrpos).2
  have hB_zero : ∀ u, a < u → B u = 0 := by
    intro u hau
    dsimp [B]
    have hempty : {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
        l.length + 1 + r_list.length = n ∧
        sampledGenealogy birth death η f i u q.1 = some (true, l) ∧
        sampledGenealogy birth death η f i u q.2 = some (true, r_list) ∧
        (fun k : Fin n => (l ++ [u] ++ r_list).getD k.val 0) ∈ A} = ∅ := by
      ext q
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro l r_list hlen _ _ hmem
      have hlt : l.length < n := by omega
      have hget := (hA_sub hmem ⟨l.length, hlt⟩).2
      have hval : (l ++ [u] ++ r_list).getD l.length 0 = u := by
        simp [List.getD_eq_getElem?_getD, List.append_assoc]
      rw [hval] at hget
      linarith
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  have ht0 : 0 ≤ t := ha.trans hat
  have hta0 : 0 ≤ t - a := sub_nonneg.mpr hat
  have htat : t - a ≤ t := sub_le_self t ha
  have hint_t := hint_on t ht0
  have hint_1 : IntervalIntegrable
      (fun w => (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * F (t - w) + B (t - w))) volume 0 (t - a) := by
    refine hint_t.mono_set ?_
    rw [uIcc_of_le hta0, uIcc_of_le ht0]
    exact Icc_subset_Icc le_rfl htat
  have hint_2 : IntervalIntegrable
      (fun w => (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * F (t - w) + B (t - w))) volume (t - a) t := by
    refine hint_t.mono_set ?_
    rw [uIcc_of_le htat, uIcc_of_le ht0]
    exact Icc_subset_Icc hta0 le_rfl
  have hsplit_int : ∫ w in (0 : ℝ)..t, (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * F (t - w) + B (t - w)) =
      (∫ w in (0 : ℝ)..(t - a), (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * F (t - w) + B (t - w))) +
      (∫ w in (t - a)..t, (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * F (t - w) + B (t - w))) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2).symm
  have hpart1 : ∫ w in (0 : ℝ)..(t - a), (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * F (t - w) + B (t - w)) =
      ∫ u in a..t, Real.exp (-r * (t - u)) * 2 * (birth i : ℝ) * E ν birth death η f i u * F u := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u => (birth i : ℝ) * Real.exp (-r * (t - u)) *
        (2 * E ν birth death η f i u * F u + B u)) t (a := 0) (b := t - a)
    simp only [sub_sub_cancel, sub_zero] at hsub
    have hsub' : ∫ w in (0 : ℝ)..(t - a), (birth i : ℝ) * Real.exp (-r * w) *
          (2 * E ν birth death η f i (t - w) * F (t - w) + B (t - w)) =
        ∫ u in a..t, (birth i : ℝ) * Real.exp (-r * (t - u)) *
          (2 * E ν birth death η f i u * F u + B u) := by
      rw [← hsub]
    rw [hsub', intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hat]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    rw [hB_zero u hu.1, add_zero]; ring
  have hpart2 : ∫ w in (t - a)..t, (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * F (t - w) + B (t - w)) =
      Real.exp (-r * (t - a)) * ∫ w in (0 : ℝ)..a, (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (a - w) * F (a - w) + B (a - w)) := by
    have hsub1 := intervalIntegral.integral_comp_sub_left
      (fun s => (birth i : ℝ) * Real.exp (-r * (t - s)) *
        (2 * E ν birth death η f i s * F s + B s)) t (a := t - a) (b := t)
    simp only [sub_self, sub_sub_cancel] at hsub1
    have hsub2 := intervalIntegral.integral_comp_sub_left
      (fun s => (birth i : ℝ) * Real.exp (-r * (a - s)) *
        (2 * E ν birth death η f i s * F s + B s)) a (a := 0) (b := a)
    simp only [sub_self, sub_zero] at hsub2
    have hfactor : ∫ s in (0 : ℝ)..a, (birth i : ℝ) * Real.exp (-r * (t - s)) *
          (2 * E ν birth death η f i s * F s + B s) =
        Real.exp (-r * (t - a)) * ∫ s in (0 : ℝ)..a, (birth i : ℝ) * Real.exp (-r * (a - s)) *
          (2 * E ν birth death η f i s * F s + B s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hexp : Real.exp (-r * (t - s)) = Real.exp (-r * (t - a)) * Real.exp (-r * (a - s)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    calc ∫ w in (t - a)..t, (birth i : ℝ) * Real.exp (-r * w) *
            (2 * E ν birth death η f i (t - w) * F (t - w) + B (t - w))
        = ∫ s in (0 : ℝ)..a, (birth i : ℝ) * Real.exp (-r * (t - s)) *
            (2 * E ν birth death η f i s * F s + B s) := by
          rw [← hsub1]
      _ = Real.exp (-r * (t - a)) * ∫ s in (0 : ℝ)..a, (birth i : ℝ) * Real.exp (-r * (a - s)) *
            (2 * E ν birth death η f i s * F s + B s) := hfactor
      _ = Real.exp (-r * (t - a)) * ∫ w in (0 : ℝ)..a, (birth i : ℝ) * Real.exp (-r * w) *
            (2 * E ν birth death η f i (a - w) * F (a - w) + B (a - w)) := by
          congr 1
          rw [← hsub2]
          refine intervalIntegral.integral_congr fun w _ => ?_
          dsimp [r]; ring
  change F t = Real.exp (-r * (t - a)) * F a + _
  rw [hF_split t ht0, hF_split a ha, hsplit_int, hpart1, hpart2]
  have hbase : (if n = 0 ∧ (0 : Fin n → ℝ) ∈ A then Real.exp (-r * t) * (f : ℝ) else 0) =
      Real.exp (-r * (t - a)) *
        (if n = 0 ∧ (0 : Fin n → ℝ) ∈ A then Real.exp (-r * a) * (f : ℝ) else 0) := by
    split_ifs
    · have hexp : Real.exp (-r * t) = Real.exp (-r * (t - a)) * Real.exp (-r * a) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    · simp
  rw [hbase]; ring

private lemma D_renewal_above {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (D : Regime → ℝ → List ℝ → ℝ) (hD : IsLikelihood ν birth death η f D)
    (i : Regime) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (h : List ℝ) (hh : ∀ s ∈ h, s ∈ Icc 0 a) :
    let r : ℝ := (birth i : ℝ) + death i + η
    0 < r →
    D i t h = Real.exp (-r * (t - a)) * D i a h +
      ∫ u in a..t, Real.exp (-r * (t - u)) * 2 * (birth i : ℝ) *
        E ν birth death η f i u * D i u h := by
  intro r hrpos
  let n := h.length
  let x₀ : Fin n → ℝ := fun k => h.getD k.val 0
  have hx₀_list : List.ofFn x₀ = h := by
    refine List.ext_getElem (by simp [n]) fun k hk1 hk2 => ?_
    simp [x₀, List.getD_eq_getElem?_getD, hk2]
  have hx₀_mem : ∀ k, x₀ k ∈ Icc 0 a := fun k => by
    have hk : k.val < h.length := k.isLt
    have hmem : h[k.val] ∈ h := List.getElem_mem hk
    have hget : x₀ k = h[k.val] := by simp [x₀, List.getD_eq_getElem?_getD, hk]
    rw [hget]
    exact hh _ hmem
  have hcont := hD.1 i n
  have hpos_a : ∀ (a' t' : ℝ) (ha' : 0 < a') (hat' : a' ≤ t') (x : Fin n → ℝ),
      (∀ k, x k ∈ Icc 0 a') →
      D i t' (List.ofFn x) = Real.exp (-r * (t' - a')) * D i a' (List.ofFn x) +
        ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
          E ν birth death η f i u * D i u (List.ofFn x) := by
    intro a' t' ha' hat' x hx_mem
    have hfn : ∀ y : Fin n → ℝ, (∀ k, y k ∈ Ioo 0 a') →
        D i t' (List.ofFn y) = Real.exp (-r * (t' - a')) * D i a' (List.ofFn y) +
          ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u (List.ofFn y) := by
      let U : Set (Fin n → ℝ) := {y | ∀ k, y k ∈ Ioo 0 a'}
      have hU_meas : MeasurableSet U := by
        have : U = Set.pi univ (fun _ : Fin n => Ioo 0 a') := by ext y; simp [U]
        rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
      let K : Set (ℝ × (Fin n → ℝ)) := Icc a' t' ×ˢ Set.pi univ (fun _ => Icc 0 a')
      have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hK_sub : K ⊆ {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ ∀ k, p.2 k ∈ Icc 0 p.1} := by
        rintro ⟨u, y⟩ ⟨⟨hau, _⟩, hy⟩
        refine ⟨ha'.le.trans hau, fun k => ⟨(hy k (mem_univ k)).1, (hy k (mem_univ k)).2.trans hau⟩⟩
      have hK_ne : K.Nonempty := ⟨(a', fun _ => 0),
        ⟨⟨le_rfl, hat'⟩, fun _ _ => ⟨le_rfl, ha'.le⟩⟩⟩
      obtain ⟨⟨p₀, y₀⟩, _, hM⟩ := hK_cpt.exists_isMaxOn hK_ne (hcont.mono hK_sub)
      set M := D i p₀ (List.ofFn y₀)
      have hD_le_M : ∀ u ∈ Icc a' t', ∀ y : Fin n → ℝ, (∀ k, y k ∈ Icc 0 a') →
          0 ≤ D i u (List.ofFn y) ∧ D i u (List.ofFn y) ≤ M := by
        intro u hu y hy
        have hmem : (u, y) ∈ K := ⟨hu, fun k _ => hy k⟩
        exact ⟨hD.2.1 i n u y (ha'.le.trans hu.1) (fun k => (hK_sub hmem).2 k), hM hmem⟩
      let rhs : (Fin n → ℝ) → ℝ := fun y =>
        Real.exp (-r * (t' - a')) * D i a' (List.ofFn y) +
        ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
          E ν birth death η f i u * D i u (List.ofFn y)
      have hrhs_cont : ContinuousOn rhs {y : Fin n → ℝ | ∀ k, y k ∈ Icc 0 a'} := by
        refine ContinuousOn.add (continuousOn_const.mul (hcont.comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨ha'.le, hy⟩))) ?_
        rw [continuousOn_iff_continuous_domRestrict]
        refine continuous_iff_continuousAt.mpr fun ⟨y, hy⟩ => ?_
        rw [ContinuousAt, tendsto_iff_seq_tendsto]
        intro seq hseq
        have hint_seq : ∀ m : ℕ, IntegrableOn (fun u => Real.exp (-r * (t' - u)) * 2 *
            (birth i : ℝ) * E ν birth death η f i u * D i u (List.ofFn (seq m).1)) (Ioc a' t') := by
          intro m
          refine Integrable.of_bound ?_ (2 * (birth i : ℝ) * max M 0) ?_
          · have hEu : ContinuousOn (E ν birth death η f i) (Icc a' t') :=
              (E_continuousOn ν birth death η f hbirth hdeath hfinite i).mono
                (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha'.le))
            have hDu : ContinuousOn (fun u => D i u (List.ofFn (seq m).1)) (Icc a' t') :=
              hcont.comp (continuous_id.prodMk continuous_const).continuousOn
                (fun u hu => ⟨ha'.le.trans hu.1, fun k =>
                  ⟨((seq m).2 k).1, ((seq m).2 k).2.trans hu.1⟩⟩)
            exact ((((Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).mul
              continuousOn_const).mul continuousOn_const).mul hEu).mul hDu |>.mono
                Ioc_subset_Icc_self
                |>.aestronglyMeasurable measurableSet_Ioc
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            have hu' : u ∈ Icc a' t' := Ioc_subset_Icc_self hu
            have hexp : 0 ≤ Real.exp (-r * (t' - u)) ∧ Real.exp (-r * (t' - u)) ≤ 1 :=
              ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrpos.le) (sub_nonneg.mpr hu'.2))⟩
            have hE0 := E_nonneg ν birth death η f i u
            have hE1 := E_le_one ν birth death η f i u
            have hD0 := (hD_le_M u hu' (seq m).1 (seq m).2).1
            have hDM := (hD_le_M u hu' (seq m).1 (seq m).2).2
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            calc Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) * E ν birth death η f i u *
                  D i u (List.ofFn (seq m).1)
                ≤ 1 * 2 * (birth i : ℝ) * 1 * max M 0 := by
                  gcongr <;> linarith [hexp.2, hE1, hDM, le_max_left M 0]
              _ = 2 * (birth i : ℝ) * max M 0 := by ring
        have hlim_seq : ∀ᵐ u ∂(volume.restrict (Ioc a' t')),
            Filter.Tendsto (fun m => Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
              E ν birth death η f i u * D i u (List.ofFn (seq m).1))
              Filter.atTop
              (𝓝 (Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
                E ν birth death η f i u * D i u (List.ofFn y))) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hseq_val : Filter.Tendsto (fun m => (u, (seq m).1)) Filter.atTop (𝓝 (u, y)) :=
            tendsto_const_nhds.prodMk_nhds (continuousAt_subtype_val.tendsto.comp hseq)
          have hu0 : 0 ≤ u := ha'.le.trans hu.1.le
          have hDu := (hcont.continuousWithinAt ⟨hu0, fun k =>
            ⟨(hy k).1, (hy k).2.trans hu.1.le⟩⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_val
              (Filter.Eventually.of_forall fun m =>
                ⟨hu0, fun k => ⟨((seq m).2 k).1, ((seq m).2 k).2.trans hu.1.le⟩⟩))
          exact tendsto_const_nhds.mul hDu
        have hdom : ∀ m : ℕ, ∀ᵐ u ∂(volume.restrict (Ioc a' t')),
            ‖Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) * E ν birth death η f i u *
              D i u (List.ofFn (seq m).1)‖ ≤ 2 * (birth i : ℝ) * max M 0 := by
          intro m
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hu' : u ∈ Icc a' t' := Ioc_subset_Icc_self hu
          have hexp : 0 ≤ Real.exp (-r * (t' - u)) ∧ Real.exp (-r * (t' - u)) ≤ 1 :=
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrpos.le) (sub_nonneg.mpr hu'.2))⟩
          have hE0 := E_nonneg ν birth death η f i u
          have hE1 := E_le_one ν birth death η f i u
          have hD0 := (hD_le_M u hu' (seq m).1 (seq m).2).1
          have hDM := (hD_le_M u hu' (seq m).1 (seq m).2).2
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) * E ν birth death η f i u *
                D i u (List.ofFn (seq m).1)
              ≤ 1 * 2 * (birth i : ℝ) * 1 * max M 0 := by
                gcongr <;> linarith [hexp.2, hE1, hDM, le_max_left M 0]
            _ = 2 * (birth i : ℝ) * max M 0 := by ring
        simp_rw [intervalIntegral.integral_of_le hat']
        exact tendsto_integral_of_dominated_convergence (fun _ => 2 * (birth i : ℝ) * max M 0)
          (fun m => (hint_seq m).aestronglyMeasurable)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hdom hlim_seq
      have hrhs_nn : ∀ y, (∀ k, y k ∈ Icc 0 a') → 0 ≤ rhs y := by
        intro y hy
        have h1 : 0 ≤ Real.exp (-r * (t' - a')) * D i a' (List.ofFn y) :=
          mul_nonneg (Real.exp_pos _).le (hD.2.1 i n a' y ha'.le hy)
        have h2 : 0 ≤ ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u (List.ofFn y) := by
          rw [intervalIntegral.integral_of_le hat']
          refine setIntegral_nonneg measurableSet_Ioc fun u hu => ?_
          have hE0 := E_nonneg ν birth death η f i u
          have hD0 := hD.2.1 i n u y (ha'.le.trans hu.1.le)
            (fun k => ⟨(hy k).1, (hy k).2.trans hu.1.le⟩)
          positivity
        exact add_nonneg h1 h2
      have hdens : (volume.restrict U).withDensity (fun y => ENNReal.ofReal (D i t' (List.ofFn y)))
        =
          (volume.restrict U).withDensity (fun y => ENNReal.ofReal (rhs y)) := by
        refine Measure.ext fun B hB => ?_
        let A := B ∩ U
        have hA_meas : MeasurableSet A := hB.inter hU_meas
        have hA_sub : A ⊆ U := inter_subset_right
        have h_obs_int : ∀ s, a' ≤ s →
            (observedLaw ν birth death η f i s n A).toReal = ∫ y in A, D i s (List.ofFn y) ∧
            IntegrableOn (fun y => D i s (List.ofFn y)) A := by
          intro s hs
          have hs0 : 0 ≤ s := ha'.le.trans hs
          have hU_s : A ⊆ {y : Fin n → ℝ | ∀ k, y k ∈ Ioo 0 s} :=
            fun y hy k => ⟨(hA_sub hy k).1, (hA_sub hy k).2.trans_le hs⟩
          have hμ := congrArg (fun μ => μ A) (hD.2.2 i n s hs0)
          rw [withDensity_apply _ hA_meas, Measure.restrict_restrict hA_meas,
            inter_eq_self_of_subset_left hU_s] at hμ
          have hA_fin : volume A < ⊤ := by
            have hbox : A ⊆ Set.pi univ (fun _ : Fin n => Ioo 0 a') := fun y hy k _ => hA_sub hy k
            refine (measure_mono hbox).trans_lt ?_
            rw [volume_pi, Measure.pi_pi]
            exact ENNReal.prod_lt_top fun _ _ => measure_Ioo_lt_top
          have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
          have hKs_cpt : IsCompact (Set.pi univ (fun _ : Fin n => Icc 0 a')) :=
            isCompact_univ_pi fun _ => isCompact_Icc
          obtain ⟨ys, _, hMs⟩ := hKs_cpt.exists_isMaxOn ⟨fun _ => 0, fun _ _ => ⟨le_rfl, ha'.le⟩⟩
            (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun y hy => ⟨hs0, fun k => ⟨(hy k (mem_univ k)).1,
                (hy k (mem_univ k)).2.trans hs⟩⟩))
          have hD_ae_meas : AEStronglyMeasurable (fun y => D i s (List.ofFn y))
              (volume.restrict A) :=
            (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun y hy => ⟨hs0, fun k => Ioo_subset_Icc_self (hU_s hy k)⟩)).aestronglyMeasurable
              hA_meas
          have hint_A : IntegrableOn (fun y => D i s (List.ofFn y)) A := by
            refine Integrable.of_bound hD_ae_meas (max (D i s (List.ofFn ys)) 0) ?_
            filter_upwards [ae_restrict_mem hA_meas] with y hy
            have h0 := hD.2.1 i n s y hs0 (fun k => Ioo_subset_Icc_self (hU_s hy k))
            have hM_s : D i s (List.ofFn y) ≤ D i s (List.ofFn ys) :=
              hMs (fun k _ => Ioo_subset_Icc_self (hA_sub hy k))
            rw [Real.norm_eq_abs, abs_of_nonneg h0]
            exact hM_s.trans (le_max_left _ _)
          have hD_nn : ∀ᵐ y ∂(volume.restrict A), 0 ≤ D i s (List.ofFn y) := by
            filter_upwards [ae_restrict_mem hA_meas] with y hy
            exact hD.2.1 i n s y hs0 (fun k => Ioo_subset_Icc_self (hU_s hy k))
          refine ⟨?_, hint_A⟩
          rw [hμ, ← ofReal_integral_eq_lintegral_ofReal hint_A hD_nn, ENNReal.toReal_ofReal]
          exact setIntegral_nonneg hA_meas fun y hy =>
            hD.2.1 i n s y hs0 (fun k => Ioo_subset_Icc_self (hU_s hy k))
        have hren := observedLaw_renewal_above ν birth death η f hbirth hdeath hfinite i ha'.le hat'
          n hA_meas hA_sub hrpos
        rw [(h_obs_int t' hat').1, (h_obs_int a' le_rfl).1] at hren
        -- Swap integral over u ∈ a'..t' and y ∈ A
        have hswap : Integrable (fun p : ℝ × (Fin n → ℝ) =>
              Real.exp (-r * (t' - p.1)) * 2 * (birth i : ℝ) *
                E ν birth death η f i p.1 * D i p.1 (List.ofFn p.2))
              ((volume.restrict (Ioc a' t')).prod (volume.restrict A)) ∧
            ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
              E ν birth death η f i u * (observedLaw ν birth death η f i u n A).toReal =
            ∫ y in A, ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
              E ν birth death η f i u * D i u (List.ofFn y) := by
          have heq_u : ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
                E ν birth death η f i u * (observedLaw ν birth death η f i u n A).toReal =
              ∫ u in Ioc a' t', ∫ y in A, Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
                E ν birth death η f i u * D i u (List.ofFn y) := by
            rw [intervalIntegral.integral_of_le hat']
            refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
            rw [(h_obs_int u hu.1.le).1, ← integral_const_mul]
          rw [heq_u]
          have heq_y : ∫ y in A, ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
                E ν birth death η f i u * D i u (List.ofFn y) =
              ∫ y in A, ∫ u in Ioc a' t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
                E ν birth death η f i u * D i u (List.ofFn y) := by
            refine setIntegral_congr_fun hA_meas fun y _ => ?_
            rw [intervalIntegral.integral_of_le hat']
          rw [heq_y]
          -- Apply `integral_integral_swap` on `(volume.restrict (Ioc a' t')).prod (volume.restrict
          -- A)`
          have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
              Real.exp (-r * (t' - p.1)) * 2 * (birth i : ℝ) *
                E ν birth death η f i p.1 * D i p.1 (List.ofFn p.2))
              ((volume.restrict (Ioc a' t')).prod (volume.restrict A)) := by
            have hA_fin : volume A < ⊤ := by
              have hbox : A ⊆ Set.pi univ (fun _ : Fin n => Ioo 0 a') := fun y hy k _ => hA_sub hy k
              refine (measure_mono hbox).trans_lt ?_
              rw [volume_pi, Measure.pi_pi]
              exact ENNReal.prod_lt_top fun _ _ => measure_Ioo_lt_top
            have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
            have : IsFiniteMeasure (volume.restrict (Ioc a' t')) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
            have h_sub_K : Ioc a' t' ×ˢ A ⊆ K := by
              rintro ⟨u, y⟩ ⟨hu, hy⟩
              exact ⟨Ioc_subset_Icc_self hu, fun k _ => Ioo_subset_Icc_self (hA_sub hy k)⟩
            have h_cont_K : ContinuousOn (fun p : ℝ × (Fin n → ℝ) =>
                Real.exp (-r * (t' - p.1)) * 2 * (birth i : ℝ) *
                  E ν birth death η f i p.1 * D i p.1 (List.ofFn p.2)) K := by
              have hEu : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => E ν birth death η f i p.1) K :=
                (E_continuousOn ν birth death η f hbirth hdeath hfinite i).comp continuousOn_fst
                  (fun p hp => ha'.le.trans hp.1.1)
              have hDu : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => D i p.1 (List.ofFn p.2)) K :=
                hcont.mono hK_sub
              exact ((((Real.continuous_exp.comp_continuousOn
                (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst))).mul
                continuousOn_const).mul continuousOn_const).mul hEu).mul hDu
            refine Integrable.of_bound ?_ (2 * (birth i : ℝ) * max M 0) ?_
            · rw [Measure.prod_restrict]
              exact (h_cont_K.mono h_sub_K).aestronglyMeasurable (measurableSet_Ioc.prod hA_meas)
            · rw [Measure.prod_restrict]
              filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA_meas)] with ⟨u, y⟩ huy
              have hpK := h_sub_K huy
              have hexp : 0 ≤ Real.exp (-r * (t' - u)) ∧ Real.exp (-r * (t' - u)) ≤ 1 :=
                ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrpos.le)
                    (sub_nonneg.mpr hpK.1.2))⟩
              have hE0 := E_nonneg ν birth death η f i u
              have hE1 := E_le_one ν birth death η f i u
              have hD0 := (hD_le_M u hpK.1 y (fun k => hpK.2 k (mem_univ k))).1
              have hDM := (hD_le_M u hpK.1 y (fun k => hpK.2 k (mem_univ k))).2
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              calc Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) * E ν birth death η f i u *
                    D i u (List.ofFn y)
                  ≤ 1 * 2 * (birth i : ℝ) * 1 * max M 0 := by
                    gcongr <;> linarith [hexp.2, hE1, hDM, le_max_left M 0]
                _ = 2 * (birth i : ℝ) * max M 0 := by ring
          exact ⟨hprod_int, integral_integral_swap hprod_int⟩
        rcases hswap with ⟨hprod_int, hswap_eq⟩
        rw [hswap_eq] at hren
        have hint_rhs1 : IntegrableOn (fun y => Real.exp (-r * (t' - a')) * D i a' (List.ofFn y)) A
          :=
          (h_obs_int a' le_rfl).2.const_mul _
        have hint_rhs2 : IntegrableOn (fun y => ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 *
            (birth i : ℝ) * E ν birth death η f i u * D i u (List.ofFn y)) A :=
          hprod_int.integral_prod_right.congr
            (Filter.Eventually.of_forall fun y => (intervalIntegral.integral_of_le hat').symm)
        have h_int_eq : ∫ y in A, D i t' (List.ofFn y) = ∫ y in A, rhs y := by
          rw [hren, ← integral_const_mul, ← integral_add hint_rhs1 hint_rhs2]
        have hnn1 : ∀ᵐ y ∂(volume.restrict A), 0 ≤ D i t' (List.ofFn y) := by
          filter_upwards [ae_restrict_mem hA_meas] with y hy
          exact hD.2.1 i n t' y (ha'.le.trans hat')
            (fun k => ⟨(hA_sub hy k).1.le, (hA_sub hy k).2.le.trans hat'⟩)
        have hnn2 : ∀ᵐ y ∂(volume.restrict A), 0 ≤ rhs y := by
          filter_upwards [ae_restrict_mem hA_meas] with y hy
          exact hrhs_nn y (fun k => Ioo_subset_Icc_self (hA_sub hy k))
        have hint_rhs : IntegrableOn rhs A := hint_rhs1.add hint_rhs2
        have hlint_eq : ∫⁻ y in A, ENNReal.ofReal (D i t' (List.ofFn y)) =
            ∫⁻ y in A, ENNReal.ofReal (rhs y) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (h_obs_int t' hat').2 hnn1,
            ← ofReal_integral_eq_lintegral_ofReal hint_rhs hnn2, h_int_eq]
        rw [withDensity_apply _ hB, withDensity_apply _ hB, Measure.restrict_restrict hB]
        exact hlint_eq
      exact eqOn_of_withDensity_eq n ha'
        (hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨ha'.le.trans hat', fun k => ⟨(hy k).1, (hy k).2.trans hat'⟩⟩))
        hrhs_cont
        (fun y hy => hD.2.1 i n t' y (ha'.le.trans hat')
          (fun k => ⟨(hy k).1, (hy k).2.trans hat'⟩))
        hrhs_nn hdens
    -- Extend `hfn` from `Ioo 0 a'` to `Icc 0 a'`
    let approx (m : ℕ) (k : Fin n) : ℝ :=
      (1 - 1 / ((m : ℝ) + 2)) * x k + (1 / ((m : ℝ) + 2)) * (a' / 2)
    have hmem_m : ∀ m : ℕ, ∀ k : Fin n, approx m k ∈ Ioo 0 a' := fun m k => by
      have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      have hm1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hxk := hx_mem k
      dsimp [approx]; constructor <;> nlinarith [hxk.1, hxk.2]
    have hlim_x : Filter.Tendsto approx Filter.atTop (𝓝 x) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        have h0' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h0'
      have h1 : Filter.Tendsto
          (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) * x k + (1 / ((m : ℝ) + 2)) * (a' / 2))
          Filter.atTop (𝓝 ((1 - 0) * x k + 0 * (a' / 2))) :=
        ((tendsto_const_nhds.sub h0).mul tendsto_const_nhds).add (h0.mul tendsto_const_nhds)
      simpa [approx] using h1
    have hlim_t : Filter.Tendsto (fun m : ℕ => D i t' (List.ofFn (approx m)))
        Filter.atTop (𝓝 (D i t' (List.ofFn x))) :=
      (hcont.continuousWithinAt ⟨ha'.le.trans hat', fun k =>
        ⟨(hx_mem k).1, (hx_mem k).2.trans hat'⟩⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.prodMk_nhds hlim_x)
          (Filter.Eventually.of_forall fun m => ⟨ha'.le.trans hat', fun k =>
            ⟨(hmem_m m k).1.le, (hmem_m m k).2.le.trans hat'⟩⟩))
    have hlim_rhs : Filter.Tendsto
        (fun m : ℕ => Real.exp (-r * (t' - a')) * D i a' (List.ofFn (approx m)) +
          ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u (List.ofFn (approx m)))
        Filter.atTop
        (𝓝 (Real.exp (-r * (t' - a')) * D i a' (List.ofFn x) +
          ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u (List.ofFn x))) := by
      -- Use `hrhs_cont` directly? Wait: `hrhs_cont` is `ContinuousOn` on `rhs`!
      -- We can just prove `hrhs_cont` outside `hfn`, or prove it here!
      -- Actually, `hlim_a` is trivial, and `hlim_int` uses `IsCompact` on `Icc a' t' × Set.pi univ
      -- (fun _ => Icc 0 a')`:
      have hK_cpt : IsCompact (Icc a' t' ×ˢ Set.pi univ (fun _ : Fin n => Icc 0 a')) :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hK_sub : Icc a' t' ×ˢ Set.pi univ (fun _ : Fin n => Icc 0 a') ⊆
          {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ ∀ k, p.2 k ∈ Icc 0 p.1} := by
        rintro ⟨u, y⟩ ⟨⟨hau, _⟩, hy⟩
        exact ⟨ha'.le.trans hau, fun k => ⟨(hy k (mem_univ k)).1, (hy k (mem_univ k)).2.trans hau⟩⟩
      obtain ⟨⟨p₀, y₀⟩, _, hM⟩ := hK_cpt.exists_isMaxOn
        ⟨(a', x), ⟨⟨le_rfl, hat'⟩, fun k _ => hx_mem k⟩⟩ (hcont.mono hK_sub)
      set M := D i p₀ (List.ofFn y₀)
      have hlim_a : Filter.Tendsto
          (fun m : ℕ => Real.exp (-r * (t' - a')) * D i a' (List.ofFn (approx m)))
          Filter.atTop (𝓝 (Real.exp (-r * (t' - a')) * D i a' (List.ofFn x))) :=
        tendsto_const_nhds.mul ((hcont.continuousWithinAt ⟨ha'.le, hx_mem⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.prodMk_nhds hlim_x)
            (Filter.Eventually.of_forall fun m =>
              ⟨ha'.le, fun k => Ioo_subset_Icc_self (hmem_m m k)⟩)))
      have hlim_int : Filter.Tendsto
          (fun m : ℕ => ∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u (List.ofFn (approx m)))
          Filter.atTop
          (𝓝 (∫ u in a'..t', Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u (List.ofFn x))) := by
        simp_rw [intervalIntegral.integral_of_le hat']
        refine tendsto_integral_of_dominated_convergence (fun _ => 2 * (birth i : ℝ) * max M 0)
          (fun m => ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
        · have hEu : ContinuousOn (E ν birth death η f i) (Icc a' t') :=
            (E_continuousOn ν birth death η f hbirth hdeath hfinite i).mono
              (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha'.le))
          have hDu : ContinuousOn (fun u => D i u (List.ofFn (approx m))) (Icc a' t') :=
            hcont.comp (continuous_id.prodMk continuous_const).continuousOn
              (fun u hu => ⟨ha'.le.trans hu.1, fun k =>
                ⟨(hmem_m m k).1.le, (hmem_m m k).2.le.trans hu.1⟩⟩)
          exact ((((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).mul
            continuousOn_const).mul continuousOn_const).mul hEu).mul hDu |>.mono Ioc_subset_Icc_self
              |>.aestronglyMeasurable measurableSet_Ioc
        · intro m
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hu' : u ∈ Icc a' t' := Ioc_subset_Icc_self hu
          have hmemK : (u, approx m) ∈ Icc a' t' ×ˢ Set.pi univ (fun _ : Fin n => Icc 0 a') :=
            ⟨hu', fun k _ => Ioo_subset_Icc_self (hmem_m m k)⟩
          have hexp : 0 ≤ Real.exp (-r * (t' - u)) ∧ Real.exp (-r * (t' - u)) ≤ 1 :=
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrpos.le) (sub_nonneg.mpr hu'.2))⟩
          have hE0 := E_nonneg ν birth death η f i u
          have hE1 := E_le_one ν birth death η f i u
          have hD0 := hD.2.1 i n u (approx m) (ha'.le.trans hu'.1) (fun k => (hK_sub hmemK).2 k)
          have hDM : D i u (List.ofFn (approx m)) ≤ M := hM hmemK
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc Real.exp (-r * (t' - u)) * 2 * (birth i : ℝ) * E ν birth death η f i u *
                D i u (List.ofFn (approx m))
              ≤ 1 * 2 * (birth i : ℝ) * 1 * max M 0 := by
                gcongr <;> linarith [hexp.2, hE1, hDM, le_max_left M 0]
            _ = 2 * (birth i : ℝ) * max M 0 := by ring
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hseq_val : Filter.Tendsto (fun m => (u, approx m)) Filter.atTop (𝓝 (u, x)) :=
            tendsto_const_nhds.prodMk_nhds hlim_x
          have hu0 : 0 ≤ u := ha'.le.trans hu.1.le
          have hDu := (hcont.continuousWithinAt ⟨hu0, fun k =>
            ⟨(hx_mem k).1, (hx_mem k).2.trans hu.1.le⟩⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_val
              (Filter.Eventually.of_forall fun m =>
                ⟨hu0, fun k => ⟨(hmem_m m k).1.le, (hmem_m m k).2.le.trans hu.1.le⟩⟩))
          exact tendsto_const_nhds.mul hDu
      exact hlim_a.add hlim_int
    exact tendsto_nhds_unique hlim_t
      (hlim_rhs.congr (fun m => (hfn (approx m) (hmem_m m)).symm))
  by_cases ha0 : 0 < a
  · rw [← hx₀_list]
    exact hpos_a a t ha0 hat x₀ hx₀_mem
  · have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha
    subst ha_eq
    by_cases ht0 : t = 0
    · subst ht0; simp [intervalIntegral.integral_same]
    · have htpos : 0 < t := lt_of_le_of_ne hat (Ne.symm ht0)
      let am : ℕ → ℝ := fun m => min (t / 2) (1 / ((m : ℝ) + 2))
      have ham_pos : ∀ m, 0 < am m := fun m => lt_min (by linarith) (by positivity)
      have ham_le : ∀ m, am m ≤ t := fun m => (min_le_left _ _).trans (by linarith)
      have hxm : ∀ m k, x₀ k ∈ Icc 0 (am m) := fun m k => by
        have hxk := hx₀_mem k
        have : x₀ k = 0 := le_antisymm hxk.2 hxk.1
        rw [this]; exact ⟨le_rfl, (ham_pos m).le⟩
      have ham_lim : Filter.Tendsto am Filter.atTop (𝓝 0) := by
        have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (𝓝 0) := by
          have h0' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h0'
        have hmin0 : min (t / 2) (0 : ℝ) = 0 := min_eq_right (by linarith)
        rw [← hmin0]
        exact tendsto_const_nhds.min h0
      have hK_cpt : IsCompact (Icc (0 : ℝ) t ×ˢ ({x₀} : Set (Fin n → ℝ))) :=
        isCompact_Icc.prod isCompact_singleton
      have hK_sub : Icc (0 : ℝ) t ×ˢ ({x₀} : Set (Fin n → ℝ)) ⊆
          {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ ∀ k, p.2 k ∈ Icc 0 p.1} := by
        rintro ⟨u, y⟩ ⟨⟨hu0, _⟩, rfl⟩
        exact ⟨hu0, fun k => ⟨(hx₀_mem k).1, (hx₀_mem k).2.trans hu0⟩⟩
      obtain ⟨⟨p₀, y₀⟩, _, hM⟩ := hK_cpt.exists_isMaxOn
        ⟨(0, x₀), ⟨⟨le_rfl, htpos.le⟩, rfl⟩⟩ (hcont.mono hK_sub)
      set M := D i p₀ (List.ofFn y₀)
      have hlim_a : Filter.Tendsto
          (fun m : ℕ => Real.exp (-r * (t - am m)) * D i (am m) (List.ofFn x₀))
          Filter.atTop (𝓝 (Real.exp (-r * t) * D i 0 (List.ofFn x₀))) := by
        have hexp : Filter.Tendsto (fun m => Real.exp (-r * (t - am m))) Filter.atTop
            (𝓝 (Real.exp (-r * t))) := by
          have := ((tendsto_const_nhds (x := -r)).mul
            ((tendsto_const_nhds (x := t)).sub ham_lim)).rexp
          simpa using this
        have hDa : Filter.Tendsto (fun m => D i (am m) (List.ofFn x₀)) Filter.atTop
            (𝓝 (D i 0 (List.ofFn x₀))) :=
          (hcont.continuousWithinAt ⟨le_rfl, hx₀_mem⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (ham_lim.prodMk_nhds tendsto_const_nhds)
              (Filter.Eventually.of_forall fun m => ⟨(ham_pos m).le, fun k =>
                ⟨(hxm m k).1, (hxm m k).2⟩⟩))
        exact hexp.mul hDa
      have hlim_int : Filter.Tendsto
          (fun m : ℕ => ∫ u in am m..t, Real.exp (-r * (t - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u (List.ofFn x₀))
          Filter.atTop
          (𝓝 (∫ u in (0 : ℝ)..t, Real.exp (-r * (t - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u (List.ofFn x₀))) := by
        let g : ℝ → ℝ := fun u => Real.exp (-r * (t - u)) * 2 * (birth i : ℝ) *
          E ν birth death η f i u * D i u (List.ofFn x₀)
        have hEq : ∀ m : ℕ, ∫ u in am m..t, g u =
            ∫ u in Ioc (0 : ℝ) t, (Ioc (am m) t).indicator g u := by
          intro m
          rw [intervalIntegral.integral_of_le (ham_le m)]
          conv_lhs =>
            rw [← inter_eq_self_of_subset_right (Ioc_subset_Ioc_left (ham_pos m).le),
              ← setIntegral_indicator measurableSet_Ioc]
        change Filter.Tendsto (fun m => ∫ u in am m..t, g u) Filter.atTop
          (𝓝 (∫ u in (0 : ℝ)..t, g u))
        simp_rw [hEq]
        rw [intervalIntegral.integral_of_le htpos.le]
        refine tendsto_integral_of_dominated_convergence (fun _ => 2 * (birth i : ℝ) * max M 0)
          (fun m => ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
        · have hg_cont : ContinuousOn g (Icc 0 t) := by
            have hEu : ContinuousOn (E ν birth death η f i) (Icc 0 t) :=
              (E_continuousOn ν birth death η f hbirth hdeath hfinite i).mono Icc_subset_Ici_self
            have hDu : ContinuousOn (fun u => D i u (List.ofFn x₀)) (Icc 0 t) :=
              hcont.comp (continuous_id.prodMk continuous_const).continuousOn
                (fun u hu => ⟨hu.1, fun k => ⟨(hx₀_mem k).1, (hx₀_mem k).2.trans hu.1⟩⟩)
            exact ((((Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).mul
              continuousOn_const).mul continuousOn_const).mul hEu).mul hDu
          exact ((hg_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc).indicator
            measurableSet_Ioc
        · intro m
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          by_cases hu_m : u ∈ Ioc (am m) t
          · rw [indicator_of_mem hu_m]
            have hu' : u ∈ Icc 0 t := Ioc_subset_Icc_self hu
            have hmemK : (u, x₀) ∈ Icc (0 : ℝ) t ×ˢ ({x₀} : Set (Fin n → ℝ)) := ⟨hu', rfl⟩
            have hexp : 0 ≤ Real.exp (-r * (t - u)) ∧ Real.exp (-r * (t - u)) ≤ 1 :=
              ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrpos.le) (sub_nonneg.mpr hu'.2))⟩
            have hE0 := E_nonneg ν birth death η f i u
            have hE1 := E_le_one ν birth death η f i u
            have hD0 := hD.2.1 i n u x₀ hu'.1 (fun k => (hK_sub hmemK).2 k)
            have hDM : D i u (List.ofFn x₀) ≤ M := hM hmemK
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            calc Real.exp (-r * (t - u)) * 2 * (birth i : ℝ) * E ν birth death η f i u *
                  D i u (List.ofFn x₀)
                ≤ 1 * 2 * (birth i : ℝ) * 1 * max M 0 := by
                  gcongr <;> linarith [hexp.2, hE1, hDM, le_max_left M 0]
              _ = 2 * (birth i : ℝ) * max M 0 := by ring
          · rw [indicator_of_notMem hu_m, norm_zero]
            exact mul_nonneg (mul_nonneg zero_le_two (birth i).2) (le_max_right M 0)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hev_m : ∀ᶠ m in Filter.atTop, u ∈ Ioc (am m) t := by
            have hlt : ∀ᶠ m in Filter.atTop, am m < u :=
              ham_lim.eventually (gt_mem_nhds hu.1)
            filter_upwards [hlt] with m hm
            exact ⟨hm, hu.2⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev_m] with m hm
          exact (indicator_of_mem hm g).symm
      have hev : ∀ m : ℕ, D i t (List.ofFn x₀) =
          Real.exp (-r * (t - am m)) * D i (am m) (List.ofFn x₀) +
          ∫ u in am m..t, Real.exp (-r * (t - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u (List.ofFn x₀) := fun m =>
        hpos_a (am m) t (ham_pos m) (ham_le m) x₀ (hxm m)
      rw [← hx₀_list]
      simpa using tendsto_nhds_unique tendsto_const_nhds
        ((hlim_a.add hlim_int).congr (fun m => (hev m).symm))

private lemma D_hasDerivWithinAt {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (D : Regime → ℝ → List ℝ → ℝ) (hD : IsLikelihood ν birth death η f D)
    (i : Regime) (h : List ℝ) (a t : ℝ) (ha : 0 ≤ a) (hh : ∀ s ∈ h, s ∈ Icc 0 a)
    (hat : a ≤ t) :
    HasDerivWithinAt (fun s => D i s h)
      (-((birth i : ℝ) + death i + η) * D i t h +
        2 * birth i * D i t h * E ν birth death η f i t) (Ici a) t := by
  let r : ℝ := (birth i : ℝ) + death i + η
  by_cases hr : r = 0
  · have hb0 : (birth i : ℝ) = 0 := by
      have hb' : (0 : ℝ) ≤ (birth i : ℝ) := (birth i).2
      have hd' : (0 : ℝ) ≤ (death i : ℝ) := (death i).2
      have hη' : (0 : ℝ) ≤ (η : ℝ) := η.2
      dsimp [r] at hr; linarith
    have hc : ∀ s ∈ Ici a, D i s h = D i a h := by
      intro s hs
      have hs0 : 0 ≤ s := ha.trans hs
      obtain ⟨h0, hpos⟩ := D_eq_of_rate_zero ν birth death η f hbirth hdeath hfinite D hD i hr
      cases h with
      | nil => rw [h0 s hs0, h0 a ha]
      | cons x xs =>
        let x₀ : Fin (x :: xs).length → ℝ := fun k => (x :: xs).getD k.val 0
        have hx₀ : List.ofFn x₀ = x :: xs := by
          refine List.ext_getElem (by simp) fun k hk1 _ => ?_
          simp [x₀, List.getD_eq_getElem?_getD]
        have hx_mem_a : ∀ k, x₀ k ∈ Icc 0 a := fun k => by
          have hk : k.val < (x :: xs).length := k.isLt
          have hget : x₀ k = (x :: xs)[k.val] := by
            simp [x₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
          rw [hget]; exact hh _ (List.getElem_mem hk)
        have hx_mem_s : ∀ k, x₀ k ∈ Icc 0 s := fun k =>
          ⟨(hx_mem_a k).1, (hx_mem_a k).2.trans hs⟩
        rw [← hx₀, hpos (x :: xs).length s x₀ (by simp) hs0 hx_mem_s,
          hpos (x :: xs).length a x₀ (by simp) ha hx_mem_a]
    have hd : HasDerivWithinAt (fun _ => D i a h) 0 (Ici a) t := hasDerivWithinAt_const t _ _
    have hd' := hd.congr hc (hc t hat)
    convert hd' using 1
    have hr' : (birth i : ℝ) + death i + η = 0 := hr
    rw [hr', hb0]; ring
  · have hrpos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr)
    let x₀ : Fin h.length → ℝ := fun k => h.getD k.val 0
    have hx₀ : List.ofFn x₀ = h := by
      refine List.ext_getElem (by simp) fun k hk1 _ => ?_
      simp [x₀, List.getD_eq_getElem?_getD]
    have hx_mem : ∀ k, x₀ k ∈ Icc 0 a := fun k => by
      have hk : k.val < h.length := k.isLt
      have hget : x₀ k = h[k.val] := by simp [x₀, List.getD_eq_getElem?_getD]
      rw [hget]; exact hh _ (List.getElem_mem hk)
    let g : ℝ → ℝ := fun u =>
      Real.exp (r * u) * 2 * (birth i : ℝ) * E ν birth death η f i u * D i u h
    have hg_cont : ContinuousOn g (Ici a) := by
      have hEu : ContinuousOn (E ν birth death η f i) (Ici a) :=
        (E_continuousOn ν birth death η f hbirth hdeath hfinite i).mono (Ici_subset_Ici.mpr ha)
      have hDu : ContinuousOn (fun u => D i u h) (Ici a) := by
        rw [← hx₀]
        exact (hD.1 i h.length).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun u hu => ⟨ha.trans hu, fun k => ⟨(hx_mem k).1, (hx_mem k).2.trans hu⟩⟩)
      exact ((((Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id)).mul continuousOn_const).mul
        continuousOn_const).mul hEu).mul hDu
    have hint : ∀ s ∈ Ici a, D i s h =
        Real.exp (-r * s) * (Real.exp (r * a) * D i a h + ∫ u in a..s, g u) := by
      intro s hs
      rw [D_renewal_above ν birth death η f hbirth hdeath hfinite D hD i ha hs h hh hrpos]
      have hcon : ∫ u in a..s, Real.exp (-r * (s - u)) * 2 * (birth i : ℝ) *
            E ν birth death η f i u * D i u h =
          Real.exp (-r * s) * ∫ u in a..s, g u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have hexp : Real.exp (-r * (s - u)) = Real.exp (-r * s) * Real.exp (r * u) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp [g]; rw [hexp]; ring
      have hexp0 : Real.exp (-r * (s - a)) = Real.exp (-r * s) * Real.exp (r * a) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hcon, hexp0]; ring
    have h_int_deriv : HasDerivWithinAt (fun s => ∫ u in a..s, g u) (g t) (Ici a) t := by
      by_cases hta : t = a
      · subst t
        have hsub : uIcc a a ⊆ Ici a := by
          rw [uIcc_self]; exact singleton_subset_iff.mpr self_mem_Ici
        exact intervalIntegral.integral_hasDerivWithinAt_right
          ((hg_cont.mono hsub).intervalIntegrable)
          ((hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici a).filter_mono
            (nhdsWithin_mono a Ioi_subset_Ici_self))
          ((hg_cont.continuousWithinAt self_mem_Ici).mono Ioi_subset_Ici_self)
      · have hlt : a < t := lt_of_le_of_ne hat (Ne.symm hta)
        have hnhds : Ici a ∈ 𝓝 t := Ici_mem_nhds hlt
        have hsm : StronglyMeasurableAtFilter g (𝓝 t) volume := by
          rw [← nhdsWithin_eq_nhds.mpr hnhds]
          exact hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t
        exact (intervalIntegral.integral_hasDerivAt_right
          ((hg_cont.mono (by rw [uIcc_of_le hat]; exact Icc_subset_Ici_self)).intervalIntegrable)
          hsm ((hg_cont.continuousWithinAt hat).continuousAt hnhds)).hasDerivWithinAt
    have h_rhs_deriv : HasDerivWithinAt
        (fun s => Real.exp (-r * s) * (Real.exp (r * a) * D i a h + ∫ u in a..s, g u))
        ((-r * Real.exp (-r * t)) * (Real.exp (r * a) * D i a h + ∫ u in a..t, g u) +
          Real.exp (-r * t) * g t) (Ici a) t := by
      have hexp_d : HasDerivWithinAt (fun s => Real.exp (-r * s)) (-r * Real.exp (-r * t)) (Ici a)
        t := by
        have := ((hasDerivAt_id t).const_mul (-r)).exp
        simpa [mul_comm (-r) _] using this.hasDerivWithinAt
      have h_add_d : HasDerivWithinAt (fun s => Real.exp (r * a) * D i a h + ∫ u in a..s, g u)
          (g t) (Ici a) t :=
        h_int_deriv.const_add _
      exact hexp_d.mul h_add_d
    have h_eq_deriv : (-r * Real.exp (-r * t)) * (Real.exp (r * a) * D i a h + ∫ u in a..t, g u) +
        Real.exp (-r * t) * g t =
        -(r) * D i t h + 2 * (birth i : ℝ) * D i t h * E ν birth death η f i t := by
      have hexp_cancel : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc (-r * Real.exp (-r * t)) * (Real.exp (r * a) * D i a h + ∫ u in a..t, g u) +
            Real.exp (-r * t) * g t
          = -r * (Real.exp (-r * t) * (Real.exp (r * a) * D i a h + ∫ u in a..t, g u)) +
            (Real.exp (-r * t) * Real.exp (r * t)) *
              (2 * (birth i : ℝ) * D i t h * E ν birth death η f i t) := by
                dsimp only [g]; ring
        _ = -r * D i t h + 2 * (birth i : ℝ) * D i t h * E ν birth death η f i t := by
              rw [hexp_cancel, one_mul, ← hint t hat]
    rw [h_eq_deriv] at h_rhs_deriv
    exact h_rhs_deriv.congr hint (hint t hat)

private def concatVec {m k : ℕ} (x : Fin m → ℝ) (y : ℝ) (z : Fin k → ℝ) :
    Fin (m + 1 + k) → ℝ :=
  fun idx => (List.ofFn x ++ [y] ++ List.ofFn z).getD idx.val 0

private lemma concatVec_ofFn {m k : ℕ} (x : Fin m → ℝ) (y : ℝ) (z : Fin k → ℝ) :
    List.ofFn (concatVec x y z) = List.ofFn x ++ [y] ++ List.ofFn z := by
  refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
  have h2' : idx < (List.ofFn x ++ [y] ++ List.ofFn z).length := h2
  simp only [List.getElem_ofFn, concatVec, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem h2', Option.getD_some]

private lemma concatVec_mid {m k : ℕ} (x : Fin m → ℝ) (y : ℝ) (z : Fin k → ℝ) :
    concatVec x y z ⟨m, by omega⟩ = y := by
  simp only [concatVec, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self]
  rfl

private lemma concatVec_lt {m k : ℕ} (x : Fin m → ℝ) (y : ℝ) (z : Fin k → ℝ) (j : Fin m) :
    concatVec x y z ⟨j.val, by omega⟩ = x j := by
  simp only [concatVec, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left (by simp)]
  simp [j.isLt]

private lemma concatVec_gt {m k : ℕ} (x : Fin m → ℝ) (y : ℝ) (z : Fin k → ℝ) (j : Fin k) :
    concatVec x y z ⟨m + 1 + j.val, by omega⟩ = z j := by
  simp only [concatVec, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
  have hsub : m + 1 + j.val - m = j.val + 1 := by omega
  rw [hsub]
  simp [j.isLt]

private lemma concatVec_mem {m k : ℕ} (x : Fin m → ℝ) (y : ℝ) (z : Fin k → ℝ)
    (hx : ∀ j, x j ∈ Icc 0 y) (hz : ∀ j, z j ∈ Icc 0 y) (hy : 0 ≤ y) :
    ∀ idx, concatVec x y z idx ∈ Icc 0 y := by
  intro idx
  rcases lt_trichotomy idx.val m with hlt | heq | hgt
  · have hidx : idx = ⟨(⟨idx.val, hlt⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
    rw [hidx, concatVec_lt]; exact hx _
  · have hidx : idx = ⟨m, by omega⟩ := Fin.ext heq
    rw [hidx, concatVec_mid]; exact ⟨hy, le_rfl⟩
  · have hlt_k : idx.val - m - 1 < k := by omega
    have hidx : idx = ⟨m + 1 + (⟨idx.val - m - 1, hlt_k⟩ : Fin k).val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx, concatVec_gt]; exact hz _

private lemma D_speciation_glue_interior {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (D : Regime → ℝ → List ℝ → ℝ) (hD : IsLikelihood ν birth death η f D)
    (i : Regime) {a : ℝ} (ha : 0 < a) (hrpos : 0 < (birth i : ℝ) + death i + η)
    {m k : ℕ} (l₀ : Fin m → ℝ) (r₀ : Fin k → ℝ)
    (hl₀ : ∀ j, l₀ j ∈ Ioo 0 a) (hr₀ : ∀ j, r₀ j ∈ Ioo 0 a) :
    D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) =
      (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) := by
  let r : ℝ := (birth i : ℝ) + death i + η
  let n : ℕ := m + 1 + k
  -- Uniform bound `M_D` on `D` over `{ (s, x) | s ∈ [a, a + 1], ∀ idx, x idx ∈ [0, s] }`
  let K_dom : Set (ℝ × (Fin n → ℝ)) := Icc a (a + 1) ×ˢ Set.pi univ (fun _ : Fin n => Icc (0 : ℝ) 1)
  let K_map : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p => (p.1, fun idx => p.1 * p.2 idx)
  let K_n : Set (ℝ × (Fin n → ℝ)) := K_map '' K_dom
  have hK_dom_cpt : IsCompact K_dom :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hK_map_cont : Continuous K_map :=
    continuous_fst.prodMk (continuous_pi fun idx => continuous_fst.mul ((continuous_apply idx).comp
      continuous_snd))
  have hKn_cpt : IsCompact K_n := hK_dom_cpt.image hK_map_cont
  have hKn_sub : K_n ⊆ {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ ∀ idx, p.2 idx ∈ Icc 0 p.1} := by
    rintro _ ⟨⟨s, y⟩, ⟨⟨has, _⟩, hy⟩, rfl⟩
    have hs0 : 0 ≤ s := ha.le.trans has
    refine ⟨hs0, fun idx => ?_⟩
    have hyi := hy idx (mem_univ idx)
    exact ⟨mul_nonneg hs0 hyi.1, mul_le_of_le_one_right hs0 hyi.2⟩
  have hKn_mem : ∀ s x, s ∈ Icc a (a + 1) → (∀ idx, x idx ∈ Icc 0 s) → (s, x) ∈ K_n := by
    intro s x hs hx
    have hspos : 0 < s := ha.trans_le hs.1
    refine ⟨(s, fun idx => x idx / s), ⟨hs, fun idx _ =>
      ⟨div_nonneg (hx idx).1 hspos.le, (div_le_one hspos).mpr (hx idx).2⟩⟩, ?_⟩
    ext <;> simp [K_map]
    field_simp
  obtain ⟨⟨pD, xD⟩, _, hMD⟩ := hKn_cpt.exists_isMaxOn
    ⟨(a, fun _ => 0), hKn_mem a (fun _ => 0) ⟨le_rfl, by linarith⟩ fun _ => ⟨le_rfl, ha.le⟩⟩
    ((hD.1 i n).mono hKn_sub)
  set M_D := max (D i pD (List.ofFn xD)) 0
  have hM_D_nonneg : 0 ≤ M_D := le_max_right _ _
  -- Show `|LHS - RHS| ≤ C * η₀` for any `0 < η₀ ≤ 1`
  suffices hbound : ∀ η₀ : ℝ, 0 < η₀ → η₀ ≤ 1 →
      |D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) -
        (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀)| ≤
        (1 + (birth i : ℝ) * (2 * M_D + D i a (List.ofFn l₀) + D i a (List.ofFn r₀) +
          D i a (List.ofFn l₀) * D i a (List.ofFn r₀) + 1)) * η₀ by
    by_contra hne
    have hpos : 0 < |D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) -
        (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀)| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    set C := 1 + (birth i : ℝ) * (2 * M_D + D i a (List.ofFn l₀) + D i a (List.ofFn r₀) +
      D i a (List.ofFn l₀) * D i a (List.ofFn r₀) + 1)
    have hCpos : 0 < C := by
      have hL0 := hD.2.1 i m a l₀ ha.le (fun j => Ioo_subset_Icc_self (hl₀ j))
      have hR0 := hD.2.1 i k a r₀ ha.le (fun j => Ioo_subset_Icc_self (hr₀ j))
      dsimp [C]; positivity
    set η₀ := min 1 (|D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) -
      (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀)| / (2 * C))
    have hη₀_pos : 0 < η₀ := lt_min zero_lt_one (div_pos hpos (by linarith))
    have hle := hbound η₀ hη₀_pos (min_le_left _ _)
    have hle2 : C * η₀ ≤ |D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) -
        (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀)| / 2 := by
      calc C * η₀ ≤ C * (|D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) -
            (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀)| / (2 * C)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hCpos.le
        _ = _ := by field_simp
    linarith
  intro η₀ hη₀ hη₀1
  -- Continuity neighborhoods at `(a, concatVec l₀ a r₀)`, `(a, l₀)`, `(a, r₀)`
  have hcont_n := (hD.1 i n) (a, concatVec l₀ a r₀)
    ⟨ha.le, concatVec_mem l₀ a r₀
      (fun j => Ioo_subset_Icc_self (hl₀ j)) (fun j => Ioo_subset_Icc_self (hr₀ j)) ha.le⟩
  have hcont_m := (hD.1 i m) (a, l₀)
    ⟨ha.le, fun j => Ioo_subset_Icc_self (hl₀ j)⟩
  have hcont_k := (hD.1 i k) (a, r₀)
    ⟨ha.le, fun j => Ioo_subset_Icc_self (hr₀ j)⟩
  rw [Metric.continuousWithinAt_iff] at hcont_n hcont_m hcont_k
  obtain ⟨δ₁, hδ₁, hball_n⟩ := hcont_n η₀ hη₀
  obtain ⟨δ₂, hδ₂, hball_m⟩ := hcont_m η₀ hη₀
  obtain ⟨δ₃, hδ₃, hball_k⟩ := hcont_k η₀ hη₀
  -- Pick `δ > 0` keeping `l₀ ± δ ⊆ (0, a)` and `r₀ ± δ ⊆ (0, a)`
  have hex_δL : ∃ δL > 0, ∀ j : Fin m, l₀ j - δL ∈ Ioo 0 a ∧ l₀ j + δL ∈ Ioo 0 a := by
    by_cases hm : m = 0
    · subst hm; exact ⟨1, zero_lt_one, fun j => Fin.elim0 j⟩
    · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ
        (fun j : Fin m => min (l₀ j) (a - l₀ j)) Finset.univ_nonempty
      set dL := min (l₀ j₀) (a - l₀ j₀) / 2
      have hdL : 0 < dL := by
        have h := hl₀ j₀; exact div_pos (lt_min h.1 (sub_pos.mpr h.2)) zero_lt_two
      refine ⟨dL, hdL, fun j => ?_⟩
      have hle : dL < min (l₀ j) (a - l₀ j) :=
        (half_lt_self (lt_min (hl₀ j₀).1 (sub_pos.mpr (hl₀ j₀).2))).trans_le
          (hj₀ j (Finset.mem_univ j))
      constructor <;> constructor <;> linarith [min_le_left (l₀ j) (a - l₀ j),
        min_le_right (l₀ j) (a - l₀ j), (hl₀ j).1, (hl₀ j).2]
  have hex_δR : ∃ δR > 0, ∀ j : Fin k, r₀ j - δR ∈ Ioo 0 a ∧ r₀ j + δR ∈ Ioo 0 a := by
    by_cases hk : k = 0
    · subst hk; exact ⟨1, zero_lt_one, fun j => Fin.elim0 j⟩
    · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ
        (fun j : Fin k => min (r₀ j) (a - r₀ j)) Finset.univ_nonempty
      set dR := min (r₀ j₀) (a - r₀ j₀) / 2
      have hdR : 0 < dR := by
        have h := hr₀ j₀; exact div_pos (lt_min h.1 (sub_pos.mpr h.2)) zero_lt_two
      refine ⟨dR, hdR, fun j => ?_⟩
      have hle : dR < min (r₀ j) (a - r₀ j) :=
        (half_lt_self (lt_min (hr₀ j₀).1 (sub_pos.mpr (hr₀ j₀).2))).trans_le
          (hj₀ j (Finset.mem_univ j))
      constructor <;> constructor <;> linarith [min_le_left (r₀ j) (a - r₀ j),
        min_le_right (r₀ j) (a - r₀ j), (hr₀ j).1, (hr₀ j).2]
  obtain ⟨δL, hδL, hδL_mem⟩ := hex_δL
  obtain ⟨δR, hδR, hδR_mem⟩ := hex_δR
  set δ := min (min δ₁ (min δ₂ δ₃)) (min δL δR)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ (lt_min hδ₂ hδ₃)) (lt_min hδL hδR)
  -- Pick `ε ∈ (0, 1]` small enough for `δ` and `exp(-r*w) ≥ 1 - η₀`
  have hexp_cont : ContinuousAt (fun w : ℝ => Real.exp (-r * w)) 0 :=
    (continuous_const.mul continuous_id).rexp.continuousAt
  obtain ⟨ε₁, hε₁, hε₁_exp⟩ := Metric.continuousAt_iff.mp hexp_cont η₀ hη₀
  set ε := min (min 1 (δ / 2)) (min (ε₁ / 2) (η₀ / 2))
  have hε : 0 < ε := lt_min (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_δ : ε < δ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hε_ε₁ : ε < ε₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hε_η₀ : ε ≤ η₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  set t := a + ε
  have ht0 : 0 ≤ t := by linarith
  -- Define boxes `B_L`, `B_R`, `A_ε`
  let B_L : Set (Fin m → ℝ) := Set.pi univ fun j => Ioo (l₀ j - δ / 2) (l₀ j + δ / 2)
  let B_R : Set (Fin k → ℝ) := Set.pi univ fun j => Ioo (r₀ j - δ / 2) (r₀ j + δ / 2)
  let I_box : Fin n → Set ℝ := fun idx =>
    if h1 : idx.val < m then Ioo (l₀ ⟨idx.val, h1⟩ - δ / 2) (l₀ ⟨idx.val, h1⟩ + δ / 2)
    else if h2 : idx.val = m then Ioo a t
    else Ioo (r₀ ⟨idx.val - m - 1, by have hlt := idx.isLt; dsimp [n] at hlt; omega⟩ - δ / 2)
      (r₀ ⟨idx.val - m - 1, by have hlt := idx.isLt; dsimp [n] at hlt; omega⟩ + δ / 2)
  let A_ε : Set (Fin n → ℝ) := Set.pi univ I_box
  have hBL_meas : MeasurableSet B_L := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hBR_meas : MeasurableSet B_R := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hA_meas : MeasurableSet A_ε := MeasurableSet.univ_pi fun idx => by
    dsimp [I_box]; split_ifs <;> exact measurableSet_Ioo
  have hBL_sub : B_L ⊆ {x : Fin m → ℝ | ∀ j, x j ∈ Ioo 0 a} := by
    intro x hx j
    have hxj := hx j (mem_univ j)
    have h1 := (hδL_mem j).1.1
    have h2 := (hδL_mem j).2.2
    have hδ_le : δ / 2 ≤ δL := by
      linarith [min_le_right (min δ₁ (min δ₂ δ₃)) (min δL δR), min_le_left δL δR]
    exact ⟨by linarith [hxj.1], by linarith [hxj.2]⟩
  have hBR_sub : B_R ⊆ {z : Fin k → ℝ | ∀ j, z j ∈ Ioo 0 a} := by
    intro z hz j
    have hzj := hz j (mem_univ j)
    have h1 := (hδR_mem j).1.1
    have h2 := (hδR_mem j).2.2
    have hδ_le : δ / 2 ≤ δR := by
      linarith [min_le_right (min δ₁ (min δ₂ δ₃)) (min δL δR), min_le_right δL δR]
    exact ⟨by linarith [hzj.1], by linarith [hzj.2]⟩
  have hA_sub : A_ε ⊆ {x : Fin n → ℝ | ∀ idx, x idx ∈ Ioo 0 t} := by
    intro x hx idx
    have hxi := hx idx (mem_univ idx)
    dsimp [I_box] at hxi
    split_ifs at hxi with h1 h2
    · have h1' := (hδL_mem ⟨idx.val, h1⟩).1.1
      have h2' := (hδL_mem ⟨idx.val, h1⟩).2.2
      have hδ_le : δ / 2 ≤ δL := by
        linarith [min_le_right (min δ₁ (min δ₂ δ₃)) (min δL δR), min_le_left δL δR]
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    · exact ⟨ha.trans hxi.1, hxi.2⟩
    · have h1' := (hδR_mem ⟨idx.val - m - 1, by omega⟩).1.1
      have h2' := (hδR_mem ⟨idx.val - m - 1, by omega⟩).2.2
      have hδ_le : δ / 2 ≤ δR := by
        linarith [min_le_right (min δ₁ (min δ₂ δ₃)) (min δL δR), min_le_right δL δR]
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  -- Volumes of `B_L`, `B_R`, `A_ε`
  have hvol_BL : volume B_L = ENNReal.ofReal (δ ^ m) := by
    rw [volume_pi, Measure.pi_pi]
    have h_each : ∀ j : Fin m, volume (Ioo (l₀ j - δ / 2) (l₀ j + δ / 2)) = ENNReal.ofReal δ := by
      intro j; rw [Real.volume_Ioo]; congr 1; ring
    simp_rw [h_each, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hδ.le]
  have hvol_BR : volume B_R = ENNReal.ofReal (δ ^ k) := by
    rw [volume_pi, Measure.pi_pi]
    have h_each : ∀ j : Fin k, volume (Ioo (r₀ j - δ / 2) (r₀ j + δ / 2)) = ENNReal.ofReal δ := by
      intro j; rw [Real.volume_Ioo]; congr 1; ring
    simp_rw [h_each, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hδ.le]
  have hvol_A : volume A_ε = ENNReal.ofReal (ε * δ ^ m * δ ^ k) := by
    rw [volume_pi, Measure.pi_pi]
    have h_each : ∀ idx : Fin n, volume (I_box idx) =
        if idx.val = m then ENNReal.ofReal ε else ENNReal.ofReal δ := by
      intro idx
      dsimp [I_box]
      by_cases h1 : idx.val < m
      · simp [h1, show idx.val ≠ m by omega, Real.volume_Ioo]
      · by_cases h2 : idx.val = m
        · simp [h2, Real.volume_Ioo, t]
        · simp [h1, h2, Real.volume_Ioo]
    simp_rw [h_each]
    have hm_lt_n : m < n := by dsimp [n]; omega
    have hm_in : (⟨m, hm_lt_n⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin n)))
      (f := fun idx : Fin n => if idx.val = m then ENNReal.ofReal ε else ENNReal.ofReal δ) hm_in]
    have h_m_eq : (if (⟨m, hm_lt_n⟩ : Fin n).val = m then ENNReal.ofReal ε else ENNReal.ofReal δ) =
        ENNReal.ofReal ε := by simp
    have h_rest : ∏ idx ∈ Finset.univ.erase (⟨m, hm_lt_n⟩ : Fin n),
        (if idx.val = m then ENNReal.ofReal ε else ENNReal.ofReal δ) =
        ENNReal.ofReal (δ ^ (m + k)) := by
      have hcongr : ∀ idx ∈ Finset.univ.erase (⟨m, hm_lt_n⟩ : Fin n),
          (if idx.val = m then ENNReal.ofReal ε else ENNReal.ofReal δ) = ENNReal.ofReal δ := by
        intro idx hidx
        have hne : idx.val ≠ m := fun heq =>
          (Finset.mem_erase.mp hidx).1 (Fin.ext heq)
        simp [hne]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem hm_in, Finset.card_univ, Fintype.card_fin]
      have hcard : n - 1 = m + k := by dsimp [n]; omega
      rw [hcard, ← ENNReal.ofReal_pow hδ.le]
    rw [h_m_eq, h_rest, ← ENNReal.ofReal_mul hε.le, pow_add, mul_assoc]
  have hvol_BL_pos : 0 < (volume B_L).toReal := by
    rw [hvol_BL, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)]; positivity
  have hvol_BR_pos : 0 < (volume B_R).toReal := by
    rw [hvol_BR, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)]; positivity
  have hvol_A_pos : 0 < (volume A_ε).toReal := by
    rw [hvol_A, ENNReal.toReal_ofReal (by positivity)]; positivity
  have hvol_prod : (volume A_ε).toReal = ε * (volume B_L).toReal * (volume B_R).toReal := by
    rw [hvol_A, hvol_BL, hvol_BR,
      ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (pow_nonneg hδ.le _),
      ENNReal.toReal_ofReal (pow_nonneg hδ.le _)]
  -- Continuity bounds on `A_ε`, `B_L`, `B_R`
  have hD_A_close : ∀ x ∈ A_ε,
      |D i t (List.ofFn x) - D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀)| ≤ η₀ := by
    intro x hx
    rw [← concatVec_ofFn l₀ a r₀]
    have h1 : (t, x) ∈ {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ ∀ idx, p.2 idx ∈ Icc 0 p.1} := by
      refine ⟨ht0, fun idx => ?_⟩
      exact Ioo_subset_Icc_self (hA_sub hx idx)
    have h2 : dist (t, x) (a, concatVec l₀ a r₀) < δ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, show t - a = ε by simp [t], abs_of_pos hε]
        exact hε_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      · rw [dist_pi_lt_iff (by linarith [hδ₁])]
        intro idx
        have hxi := hx idx (mem_univ idx)
        dsimp [I_box] at hxi
        split_ifs at hxi with h1 h2
        · have hidx : idx = ⟨(⟨idx.val, h1⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
          have hval : concatVec l₀ a r₀ idx = l₀ ⟨idx.val, h1⟩ := by
            conv_lhs => rw [hidx]
            exact concatVec_lt _ _ _ _
          dsimp only; rw [hval, Real.dist_eq, abs_lt]
          have hδ_le : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
          constructor <;> linarith [hxi.1, hxi.2, hδ, hδ_le]
        · have hidx : idx = ⟨m, by omega⟩ := Fin.ext h2
          have hval : concatVec l₀ a r₀ idx = a := by
            conv_lhs => rw [hidx]
            exact concatVec_mid _ _ _
          dsimp only; rw [hval, Real.dist_eq, abs_lt]
          have hδ_le : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
          constructor <;> linarith [hxi.1, hxi.2, hε_δ, hδ, hδ_le]
        · have hlt_k : idx.val - m - 1 < k := by omega
          have hidx : idx = ⟨m + 1 + (⟨idx.val - m - 1, hlt_k⟩ : Fin k).val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have hval : concatVec l₀ a r₀ idx = r₀ ⟨idx.val - m - 1, hlt_k⟩ := by
            conv_lhs => rw [hidx]
            exact concatVec_gt _ _ _ _
          dsimp only; rw [hval, Real.dist_eq, abs_lt]
          have hδ_le : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
          constructor <;> linarith [hxi.1, hxi.2, hδ, hδ_le]
    exact le_of_lt (by simpa [Real.dist_eq] using hball_n h1 h2)
  have hD_BL_close : ∀ s ∈ Ioo a t, ∀ x ∈ B_L,
      |D i s (List.ofFn x) - D i a (List.ofFn l₀)| ≤ η₀ := by
    intro s hs x hx
    have h1 : (s, x) ∈ {p : ℝ × (Fin m → ℝ) | 0 ≤ p.1 ∧ ∀ j, p.2 j ∈ Icc 0 p.1} :=
      ⟨ha.le.trans hs.1.le, fun j => ⟨(hBL_sub hx j).1.le, (hBL_sub hx j).2.le.trans hs.1.le⟩⟩
    have h2 : dist (s, x) (a, l₀) < δ₂ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have hs_lt : s - a < ε := by linarith [hs.2]
        exact hs_lt.trans (hε_δ.trans_le ((min_le_left _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      · rw [dist_pi_lt_iff (by linarith [hδ₂])]
        intro j
        have hxj := hx j (mem_univ j)
        rw [Real.dist_eq, abs_lt]
        have hδ_le : δ ≤ δ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        constructor <;> linarith [hxj.1, hxj.2, hδ, hδ_le]
    exact le_of_lt (by simpa [Real.dist_eq] using hball_m h1 h2)
  have hD_BR_close : ∀ s ∈ Ioo a t, ∀ z ∈ B_R,
      |D i s (List.ofFn z) - D i a (List.ofFn r₀)| ≤ η₀ := by
    intro s hs z hz
    have h1 : (s, z) ∈ {p : ℝ × (Fin k → ℝ) | 0 ≤ p.1 ∧ ∀ j, p.2 j ∈ Icc 0 p.1} :=
      ⟨ha.le.trans hs.1.le, fun j => ⟨(hBR_sub hz j).1.le, (hBR_sub hz j).2.le.trans hs.1.le⟩⟩
    have h2 : dist (s, z) (a, r₀) < δ₃ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have hs_lt : s - a < ε := by linarith [hs.2]
        exact hs_lt.trans (hε_δ.trans_le ((min_le_left _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      · rw [dist_pi_lt_iff (by linarith [hδ₃])]
        intro j
        have hzj := hz j (mem_univ j)
        rw [Real.dist_eq, abs_lt]
        have hδ_le : δ ≤ δ₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        constructor <;> linarith [hzj.1, hzj.2, hδ, hδ_le]
    exact le_of_lt (by simpa [Real.dist_eq] using hball_k h1 h2)
  -- Evaluate `observedLaw` at `(t, A_ε)` via `hD.2.2`
  have h_obs_A : (observedLaw ν birth death η f i t n A_ε).toReal =
      ∫ x in A_ε, D i t (List.ofFn x) := by
    have hμ := congrArg (fun μ => μ A_ε) (hD.2.2 i n t ht0)
    rw [withDensity_apply _ hA_meas, Measure.restrict_restrict hA_meas,
      inter_eq_self_of_subset_left hA_sub] at hμ
    have hA_fin : volume A_ε < ⊤ := by rw [hvol_A]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict A_ε) := ⟨by simpa using hA_fin⟩
    have hD_ae : AEStronglyMeasurable (fun x => D i t (List.ofFn x)) (volume.restrict A_ε) :=
      ((hD.1 i n).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨ht0, fun idx => Ioo_subset_Icc_self (hA_sub hx idx)⟩)).aestronglyMeasurable
        hA_meas
    have hD_le : ∀ᵐ x ∂(volume.restrict A_ε), ‖D i t (List.ofFn x)‖ ≤ M_D := by
      filter_upwards [ae_restrict_mem hA_meas] with x hx
      have h0 := hD.2.1 i n t x ht0 (fun idx => Ioo_subset_Icc_self (hA_sub hx idx))
      have hmemK : (t, x) ∈ K_n :=
        hKn_mem t x ⟨by simp [t]; linarith, by simp [t]; linarith⟩
          (fun idx => Ioo_subset_Icc_self (hA_sub hx idx))
      have hM : D i t (List.ofFn x) ≤ M_D := (hMD hmemK).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hM
    have hint_A := Integrable.of_bound hD_ae M_D hD_le
    have hnn_A : ∀ᵐ x ∂(volume.restrict A_ε), 0 ≤ D i t (List.ofFn x) := by
      filter_upwards [ae_restrict_mem hA_meas] with x hx
      exact hD.2.1 i n t x ht0 (fun idx => Ioo_subset_Icc_self (hA_sub hx idx))
    rw [hμ, ← ofReal_integral_eq_lintegral_ofReal hint_A hnn_A, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg hA_meas fun x hx =>
      hD.2.1 i n t x ht0 (fun idx => Ioo_subset_Icc_self (hA_sub hx idx))
  -- Also `|(observedLaw ... t n A_ε).toReal - D i a (...) * vol A_ε| ≤ η₀ * vol A_ε`
  have h_lhs_close : |(observedLaw ν birth death η f i t n A_ε).toReal -
      D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) * (volume A_ε).toReal| ≤
      η₀ * (volume A_ε).toReal := by
    rw [h_obs_A]
    have hA_fin : volume A_ε < ⊤ := by rw [hvol_A]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict A_ε) := ⟨by simpa using hA_fin⟩
    have h_const : D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) * (volume A_ε).toReal =
        ∫ _ in A_ε, D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    rw [h_const]
    have hint1 : IntegrableOn (fun x => D i t (List.ofFn x)) A_ε := by
      refine Integrable.of_bound
        (((hD.1 i n).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x hx => ⟨ht0, fun idx => Ioo_subset_Icc_self (hA_sub hx idx)⟩)).aestronglyMeasurable
          hA_meas) M_D ?_
      filter_upwards [ae_restrict_mem hA_meas] with x hx
      have h0 := hD.2.1 i n t x ht0 (fun idx => Ioo_subset_Icc_self (hA_sub hx idx))
      have hmemK : (t, x) ∈ K_n :=
        hKn_mem t x ⟨by simp [t]; linarith, by simp [t]; linarith⟩
          (fun idx => Ioo_subset_Icc_self (hA_sub hx idx))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact (hMD hmemK).trans (le_max_left _ _)
    rw [← integral_sub hint1 integrableOn_const, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h_le : ∫ x in A_ε, ‖D i t (List.ofFn x) -
          D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀)‖ ≤ ∫ _ in A_ε, η₀ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        integrableOn_const ?_
      filter_upwards [ae_restrict_mem hA_meas] with x hx
      rw [Real.norm_eq_abs]; exact hD_A_close x hx
    refine h_le.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  -- Split `observedLaw ... t n A_ε` using `observedLaw_split_step`
  have hsplit := observedLaw_split_step ν birth death η f hbirth hdeath hfinite i t ht0 n hA_meas
    hrpos
  simp only [show n ≠ 0 by dsimp [n]; omega, false_and, ↓reduceIte, zero_add] at hsplit
  -- For `w ∈ Ioo 0 t`: split at `ε`
  have h_below : ∀ w ∈ Ioo ε t,
      2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A_ε).toReal +
        ((noiseLaw ν).prod (noiseLaw ν)
          {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
            l.length + 1 + r_list.length = n ∧
            sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
            sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
            (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal = 0 := by
    intro w hw
    have hsw0 : 0 ≤ t - w := by linarith [hw.2]
    have hsw_le : t - w ≤ a := by simp only [t]; linarith [hw.1]
    have hobs0 : observedLaw ν birth death η f i (t - w) n A_ε = 0 := by
      rw [hD.2.2 i n (t - w) hsw0, withDensity_apply _ hA_meas, Measure.restrict_restrict hA_meas]
      have hempty : A_ε ∩ {x : Fin n → ℝ | ∀ idx, x idx ∈ Ioo 0 (t - w)} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hx hmem
        have hxm := (hx ⟨m, by omega⟩ (mem_univ _))
        dsimp [I_box] at hxm
        simp only [lt_irrefl, ↓reduceDIte] at hxm
        have := (hmem ⟨m, by omega⟩).2
        linarith [hxm.1]
      rw [hempty, setLIntegral_empty]
    have hB0 : ((noiseLaw ν).prod (noiseLaw ν))
        {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
          l.length + 1 + r_list.length = n ∧
          sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
          sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
          (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε} = 0 := by
      let badSet (m' : ℕ) : Set (Fin m' → ℝ) := {x : Fin m' → ℝ | ∀ j, x j ∈ Ioo 0 (t - w)}ᶜ
      let N : Set (Noise Regime) := ⋃ m' : ℕ,
        {u | ∃ l : List ℝ, l.length = m' ∧
          sampledGenealogy birth death η f i (t - w) u = some (true, l) ∧
          (fun j : Fin m' => l.getD j.val 0) ∈ badSet m'}
      have hN_null : noiseLaw ν N = 0 := by
        refine measure_iUnion_null fun m' => ?_
        have hbad_eq : {x : Fin m' → ℝ | ∀ j, x j ∈ Ioo 0 (t - w)} =
            Set.pi univ (fun _ : Fin m' => Ioo 0 (t - w)) := by ext x; simp
        have hbad_meas : MeasurableSet (badSet m') := by
          dsimp [badSet]; rw [hbad_eq]
          exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).compl
        rw [← observedLaw_apply ν birth death η f hbirth hdeath hfinite i (t - w) hsw0 m' hbad_meas,
          hD.2.2 i m' (t - w) hsw0, withDensity_apply _ hbad_meas,
          Measure.restrict_restrict hbad_meas]
        dsimp [badSet]
        rw [compl_inter_self, setLIntegral_empty]
      have hsub_null : {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
          l.length + 1 + r_list.length = n ∧
          sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
          sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
          (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε} ⊆
          (N ×ˢ univ) ∪ (univ ×ˢ N) := by
        rintro ⟨u, v⟩ ⟨l, r_list, hlen, h1, h2, hmem⟩
        by_contra hnot
        simp only [mem_union, mem_prod, mem_univ, and_true, true_and, not_or] at hnot
        have h_all_L : ∀ j : Fin l.length, l.getD j.val 0 ∈ Ioo 0 (t - w) := by
          by_contra hbad
          exact hnot.1 (mem_iUnion.mpr ⟨l.length, l, rfl, h1, hbad⟩)
        have h_all_R : ∀ j : Fin r_list.length, r_list.getD j.val 0 ∈ Ioo 0 (t - w) := by
          by_contra hbad
          exact hnot.2 (mem_iUnion.mpr ⟨r_list.length, r_list, rfl, h2, hbad⟩)
        have hxm := hmem ⟨m, by dsimp [n] at hlen ⊢; omega⟩ (mem_univ _)
        dsimp [I_box] at hxm
        simp only [lt_irrefl, ↓reduceDIte] at hxm
        have hm_le : (l ++ [t - w] ++ r_list).getD m 0 ≤ t - w := by
          rcases lt_trichotomy m l.length with hlt | heq | hgt
          · have hval : (l ++ [t - w] ++ r_list).getD m 0 = l.getD m 0 := by
              simp [List.getD_eq_getElem?_getD, List.append_assoc,
                List.getElem?_append_left hlt]
            rw [hval]; exact (h_all_L ⟨m, hlt⟩).2.le
          · have hval : (l ++ [t - w] ++ r_list).getD m 0 = t - w := by
              rw [heq]; simp [List.getD_eq_getElem?_getD, List.append_assoc]
            rw [hval]
          · have hval : (l ++ [t - w] ++ r_list).getD m 0 = r_list.getD (m - l.length - 1) 0 := by
              have h1' : ¬ m < l.length := by omega
              simp only [List.getD_eq_getElem?_getD, List.append_assoc]
              rw [List.getElem?_append_right (Nat.le_of_not_lt h1'),
                show m - l.length = (m - l.length - 1) + 1 by omega]; rfl
            have hm_r : m - l.length - 1 < r_list.length := by dsimp [n] at hlen; omega
            rw [hval]; exact (h_all_R ⟨m - l.length - 1, hm_r⟩).2.le
        linarith [hxm.1]
      refine measure_mono_null hsub_null (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, hN_null, zero_mul]
      · rw [Measure.prod_prod, hN_null, mul_zero]
    rw [hobs0, ENNReal.toReal_zero, mul_zero, hB0, ENNReal.toReal_zero, add_zero]
  -- Wait: let's also bound `observedLaw (t - w)` and `B (t - w)` for `w ∈ Ioo 0 ε`!
  have h_above_obs : ∀ w ∈ Ioo 0 ε,
      (observedLaw ν birth death η f i (t - w) n A_ε).toReal ≤ M_D * (volume A_ε).toReal := by
    intro w hw
    have hs : t - w ∈ Ioo a t := ⟨by simp [t]; linarith [hw.2], by simp [t]; linarith [hw.1]⟩
    have hs0 : 0 ≤ t - w := ha.le.trans hs.1.le
    rw [hD.2.2 i n (t - w) hs0, withDensity_apply _ hA_meas, Measure.restrict_restrict hA_meas]
    have hA_fin : volume A_ε < ⊤ := by rw [hvol_A]; exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict A_ε) := ⟨by simpa using hA_fin⟩
    have hset_eq_pi : {x : Fin n → ℝ | ∀ idx, x idx ∈ Ioo 0 (t - w)} =
        Set.pi univ (fun _ : Fin n => Ioo 0 (t - w)) := by ext x; simp
    have hsub_meas : MeasurableSet (A_ε ∩ {x : Fin n → ℝ | ∀ idx, x idx ∈ Ioo 0 (t - w)}) := by
      rw [hset_eq_pi]; exact hA_meas.inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
    have hsub_int : ∫⁻ x in A_ε ∩ {x : Fin n → ℝ | ∀ idx, x idx ∈ Ioo 0 (t - w)},
          ENNReal.ofReal (D i (t - w) (List.ofFn x)) ≤
        ∫⁻ _ in A_ε, ENNReal.ofReal M_D := by
      refine le_trans (setLIntegral_mono' hsub_meas fun x hx => ?_)
        (lintegral_mono_set inter_subset_left)
      have hmemK : (t - w, x) ∈ K_n :=
        hKn_mem (t - w) x ⟨hs.1.le, by simp [t] at hs; linarith [hs.2]⟩
          (fun idx => Ioo_subset_Icc_self (hx.2 idx))
      exact ENNReal.ofReal_le_ofReal ((hMD hmemK).trans (le_max_left _ _))
    have hfin_int : ∫⁻ _ in A_ε, ENNReal.ofReal M_D < ⊤ := by
      rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA_fin
    refine (ENNReal.toReal_mono hfin_int.ne hsub_int).trans_eq ?_
    rw [setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_D_nonneg]
  have h_above_B : ∀ w ∈ Ioo 0 ε,
      |((noiseLaw ν).prod (noiseLaw ν)
          {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
            l.length + 1 + r_list.length = n ∧
            sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
            sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
            (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal -
          D i a (List.ofFn l₀) * D i a (List.ofFn r₀) * (volume B_L).toReal * (volume B_R).toReal| ≤
        η₀ * (D i a (List.ofFn l₀) + D i a (List.ofFn r₀) + 1) *
          (volume B_L).toReal * (volume B_R).toReal := by
    intro w hw
    set s := t - w
    have hs : s ∈ Ioo a t := ⟨by dsimp [s, t]; linarith [hw.2], by dsimp [s, t]; linarith [hw.1]⟩
    have hs0 : 0 ≤ s := ha.le.trans hs.1.le
    let E_L : Set (Noise Regime) := {u | ∃ l : List ℝ, l.length = m ∧
      sampledGenealogy birth death η f i s u = some (true, l) ∧
      (fun j : Fin m => l.getD j.val 0) ∈ B_L}
    let E_R : Set (Noise Regime) := {v | ∃ r_list : List ℝ, r_list.length = k ∧
      sampledGenealogy birth death η f i s v = some (true, r_list) ∧
      (fun j : Fin k => r_list.getD j.val 0) ∈ B_R}
    have hset_eq : {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
        l.length + 1 + r_list.length = n ∧
        sampledGenealogy birth death η f i s q.1 = some (true, l) ∧
        sampledGenealogy birth death η f i s q.2 = some (true, r_list) ∧
        (fun idx : Fin n => (l ++ [s] ++ r_list).getD idx.val 0) ∈ A_ε} = E_L ×ˢ E_R := by
      ext ⟨u, v⟩
      simp only [mem_prod]
      dsimp only [E_L, E_R]
      constructor
      · rintro ⟨l, r_list, hlen, h1, h2, hmem⟩
        have hl_eq : l.length = m := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hxl := hmem ⟨l.length, by dsimp [n] at hlen ⊢; omega⟩ (mem_univ _)
            dsimp [I_box] at hxl; simp only [hlt, ↓reduceDIte] at hxl
            have hval : (l ++ [s] ++ r_list).getD l.length 0 = s := by
              simp [List.getD_eq_getElem?_getD, List.append_assoc]
            rw [hval] at hxl
            have h2' := (hδL_mem ⟨l.length, hlt⟩).2.2
            have hδ_le : δ / 2 ≤ δL := by
              linarith [min_le_right (min δ₁ (min δ₂ δ₃)) (min δL δR), min_le_left δL δR]
            linarith [hxl.2, hδ_le, h2', hs.1]
          · have hxl := hmem ⟨l.length, by dsimp [n] at hlen ⊢; omega⟩ (mem_univ _)
            dsimp [I_box] at hxl
            simp only [show ¬ l.length < m by omega, show l.length ≠ m by omega,
              ↓reduceDIte] at hxl
            have hval : (l ++ [s] ++ r_list).getD l.length 0 = s := by
              simp [List.getD_eq_getElem?_getD, List.append_assoc]
            rw [hval] at hxl
            have h2' := (hδR_mem ⟨l.length - m - 1, by dsimp [n] at hlen; omega⟩).2.2
            have hδ_le : δ / 2 ≤ δR := by
              linarith [min_le_right (min δ₁ (min δ₂ δ₃)) (min δL δR), min_le_right δL δR]
            linarith [hxl.2, hδ_le, h2', hs.1]
        have hr_eq : r_list.length = k := by dsimp [n] at hlen; omega
        refine ⟨⟨l, hl_eq, h1, fun j _ => ?_⟩, ⟨r_list, hr_eq, h2, fun j _ => ?_⟩⟩
        · have hxj := hmem ⟨j.val, by dsimp [n]; omega⟩ (mem_univ _)
          dsimp [I_box] at hxj; simp only [j.isLt, ↓reduceDIte] at hxj
          have hval : (l ++ [s] ++ r_list).getD j.val 0 = l.getD j.val 0 := by
            simp [List.getD_eq_getElem?_getD, List.append_assoc,
              List.getElem?_append_left (by rw [hl_eq]; exact j.isLt)]
          dsimp only; rw [← hval]; exact hxj
        · have hxj := hmem ⟨m + 1 + j.val, by dsimp [n]; omega⟩ (mem_univ _)
          dsimp [I_box] at hxj
          simp only [show ¬ m + 1 + j.val < m by omega, show m + 1 + j.val ≠ m by omega,
            ↓reduceDIte] at hxj
          have hval : (l ++ [s] ++ r_list).getD (m + 1 + j.val) 0 = r_list.getD j.val 0 := by
            have h1' : ¬ m + 1 + j.val < l.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.append_assoc]
            rw [List.getElem?_append_right (Nat.le_of_not_lt h1'), hl_eq,
              show m + 1 + j.val - m = j.val + 1 by omega]; rfl
          have hj_eq : (⟨(⟨m + 1 + j.val, by dsimp [n]; omega⟩ : Fin n).val - m - 1,
              by dsimp [n]; omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
          rw [hj_eq] at hxj
          dsimp only; rw [← hval]; exact hxj
      · rintro ⟨⟨l, hl_eq, h1, hL⟩, ⟨r_list, hr_eq, h2, hR⟩⟩
        refine ⟨l, r_list, by omega, h1, h2, fun idx _ => ?_⟩
        dsimp [I_box]
        split_ifs with hlt heq
        · have hval : (l ++ [s] ++ r_list).getD idx.val 0 = l.getD idx.val 0 := by
            simp [List.getD_eq_getElem?_getD, List.append_assoc,
              List.getElem?_append_left (by omega : idx.val < l.length)]
          rw [hval]; exact hL ⟨idx.val, hlt⟩ (mem_univ _)
        · have hval : (l ++ [s] ++ r_list).getD idx.val 0 = s := by
            have : idx.val = l.length := by omega
            rw [this]; simp [List.getD_eq_getElem?_getD, List.append_assoc]
          rw [hval]; exact hs
        · have hval : (l ++ [s] ++ r_list).getD idx.val 0 =
              r_list.getD (idx.val - m - 1) 0 := by
            have h1' : ¬ idx.val < l.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.append_assoc]
            rw [List.getElem?_append_right (Nat.le_of_not_lt h1'), hl_eq,
              show idx.val - m = (idx.val - m - 1) + 1 by omega]; rfl
          rw [hval]; exact hR ⟨idx.val - m - 1, by omega⟩ (mem_univ _)
    rw [hset_eq, Measure.prod_prod, ENNReal.toReal_mul]
    have hEL_eq : noiseLaw ν E_L = observedLaw ν birth death η f i s m B_L :=
      (observedLaw_apply ν birth death η f hbirth hdeath hfinite i s hs0 m hBL_meas).symm
    have hER_eq : noiseLaw ν E_R = observedLaw ν birth death η f i s k B_R :=
      (observedLaw_apply ν birth death η f hbirth hdeath hfinite i s hs0 k hBR_meas).symm
    rw [hEL_eq, hER_eq]
    -- Bound `(observedLaw ... s m B_L).toReal` and `(observedLaw ... s k B_R).toReal`
    have hL_bnd : |(observedLaw ν birth death η f i s m B_L).toReal -
        D i a (List.ofFn l₀) * (volume B_L).toReal| ≤ η₀ * (volume B_L).toReal := by
      have hμ := congrArg (fun μ => μ B_L) (hD.2.2 i m s hs0)
      rw [withDensity_apply _ hBL_meas, Measure.restrict_restrict hBL_meas,
        inter_eq_self_of_subset_left (show B_L ⊆ {x : Fin m → ℝ | ∀ j, x j ∈ Ioo 0 s} from
          fun x hx j => ⟨(hBL_sub hx j).1, (hBL_sub hx j).2.trans hs.1⟩)] at hμ
      have hfin : volume B_L < ⊤ := by rw [hvol_BL]; exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure (volume.restrict B_L) := ⟨by simpa using hfin⟩
      have hcont_L : ContinuousOn (fun x => D i s (List.ofFn x)) B_L :=
        (hD.1 i m).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x hx => ⟨hs0, fun j => ⟨(hBL_sub hx j).1.le, (hBL_sub hx j).2.le.trans hs.1.le⟩⟩)
      have hint_L : IntegrableOn (fun x => D i s (List.ofFn x)) B_L := by
        refine Integrable.of_bound (hcont_L.aestronglyMeasurable hBL_meas)
          (D i a (List.ofFn l₀) + η₀) ?_
        filter_upwards [ae_restrict_mem hBL_meas] with x hx
        have h0 := hD.2.1 i m s x hs0 (fun j => ⟨(hBL_sub hx j).1.le, (hBL_sub hx j).2.le.trans
          hs.1.le⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        linarith [(abs_le.mp (hD_BL_close s hs x hx)).2]
      have hnn_L : ∀ᵐ x ∂(volume.restrict B_L), 0 ≤ D i s (List.ofFn x) := by
        filter_upwards [ae_restrict_mem hBL_meas] with x hx
        exact hD.2.1 i m s x hs0 (fun j => ⟨(hBL_sub hx j).1.le, (hBL_sub hx j).2.le.trans hs.1.le⟩)
      rw [hμ, ← ofReal_integral_eq_lintegral_ofReal hint_L hnn_L, ENNReal.toReal_ofReal
        (setIntegral_nonneg hBL_meas fun x hx =>
          hD.2.1 i m s x hs0 (fun j => ⟨(hBL_sub hx j).1.le, (hBL_sub hx j).2.le.trans hs.1.le⟩))]
      have h_const : D i a (List.ofFn l₀) * (volume B_L).toReal = ∫ _ in B_L, D i a (List.ofFn l₀)
        := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      rw [h_const, ← integral_sub hint_L integrableOn_const, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
          norm_nonneg (D i s (List.ofFn x) - D i a (List.ofFn l₀)))
        (integrableOn_const : IntegrableOn (fun _ => η₀) B_L) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem hBL_meas] with x hx
        rw [Real.norm_eq_abs]; exact hD_BL_close s hs x hx
      · rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hR_bnd : |(observedLaw ν birth death η f i s k B_R).toReal -
        D i a (List.ofFn r₀) * (volume B_R).toReal| ≤ η₀ * (volume B_R).toReal := by
      have hμ := congrArg (fun μ => μ B_R) (hD.2.2 i k s hs0)
      rw [withDensity_apply _ hBR_meas, Measure.restrict_restrict hBR_meas,
        inter_eq_self_of_subset_left (show B_R ⊆ {z : Fin k → ℝ | ∀ j, z j ∈ Ioo 0 s} from
          fun z hz j => ⟨(hBR_sub hz j).1, (hBR_sub hz j).2.trans hs.1⟩)] at hμ
      have hfin : volume B_R < ⊤ := by rw [hvol_BR]; exact ENNReal.ofReal_lt_top
      have : IsFiniteMeasure (volume.restrict B_R) := ⟨by simpa using hfin⟩
      have hcont_R : ContinuousOn (fun z => D i s (List.ofFn z)) B_R :=
        (hD.1 i k).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun z hz => ⟨hs0, fun j => ⟨(hBR_sub hz j).1.le, (hBR_sub hz j).2.le.trans hs.1.le⟩⟩)
      have hint_R : IntegrableOn (fun z => D i s (List.ofFn z)) B_R := by
        refine Integrable.of_bound (hcont_R.aestronglyMeasurable hBR_meas)
          (D i a (List.ofFn r₀) + η₀) ?_
        filter_upwards [ae_restrict_mem hBR_meas] with z hz
        have h0 := hD.2.1 i k s z hs0 (fun j => ⟨(hBR_sub hz j).1.le, (hBR_sub hz j).2.le.trans
          hs.1.le⟩)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        linarith [(abs_le.mp (hD_BR_close s hs z hz)).2]
      have hnn_R : ∀ᵐ z ∂(volume.restrict B_R), 0 ≤ D i s (List.ofFn z) := by
        filter_upwards [ae_restrict_mem hBR_meas] with z hz
        exact hD.2.1 i k s z hs0 (fun j => ⟨(hBR_sub hz j).1.le, (hBR_sub hz j).2.le.trans hs.1.le⟩)
      rw [hμ, ← ofReal_integral_eq_lintegral_ofReal hint_R hnn_R, ENNReal.toReal_ofReal
        (setIntegral_nonneg hBR_meas fun z hz =>
          hD.2.1 i k s z hs0 (fun j => ⟨(hBR_sub hz j).1.le, (hBR_sub hz j).2.le.trans hs.1.le⟩))]
      have h_const : D i a (List.ofFn r₀) * (volume B_R).toReal = ∫ _ in B_R, D i a (List.ofFn r₀)
        := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      rw [h_const, ← integral_sub hint_R integrableOn_const, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
          norm_nonneg (D i s (List.ofFn z) - D i a (List.ofFn r₀)))
        (integrableOn_const : IntegrableOn (fun _ => η₀) B_R) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem hBR_meas] with z hz
        rw [Real.norm_eq_abs]; exact hD_BR_close s hs z hz
      · rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    set pL := (observedLaw ν birth death η f i s m B_L).toReal
    set pR := (observedLaw ν birth death η f i s k B_R).toReal
    set dL := D i a (List.ofFn l₀)
    set dR := D i a (List.ofFn r₀)
    have hdL0 : 0 ≤ dL := hD.2.1 i m a l₀ ha.le (fun j => Ioo_subset_Icc_self (hl₀ j))
    have hdR0 : 0 ≤ dR := hD.2.1 i k a r₀ ha.le (fun j => Ioo_subset_Icc_self (hr₀ j))
    have hpR0 : 0 ≤ pR := ENNReal.toReal_nonneg
    have h_pR_ub : pR ≤ (dR + η₀) * (volume B_R).toReal := by
      linarith [(abs_le.mp hR_bnd).2]
    have hdiff_id : pL * pR - dL * dR * (volume B_L).toReal * (volume B_R).toReal =
        (pL - dL * (volume B_L).toReal) * pR +
        dL * (volume B_L).toReal * (pR - dR * (volume B_R).toReal) := by ring
    rw [hdiff_id]
    calc |(pL - dL * (volume B_L).toReal) * pR +
          dL * (volume B_L).toReal * (pR - dR * (volume B_R).toReal)|
        ≤ |(pL - dL * (volume B_L).toReal) * pR| +
          |dL * (volume B_L).toReal * (pR - dR * (volume B_R).toReal)| := abs_add_le _ _
      _ = |pL - dL * (volume B_L).toReal| * pR +
          dL * (volume B_L).toReal * |pR - dR * (volume B_R).toReal| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hpR0,
              abs_of_nonneg (mul_nonneg hdL0 hvol_BL_pos.le)]
      _ ≤ (η₀ * (volume B_L).toReal) * ((dR + η₀) * (volume B_R).toReal) +
          dL * (volume B_L).toReal * (η₀ * (volume B_R).toReal) := by
            gcongr
      _ ≤ η₀ * (dL + dR + 1) * (volume B_L).toReal * (volume B_R).toReal := by
            have hη_sq : η₀ * η₀ ≤ η₀ * 1 := mul_le_mul_of_nonneg_left hη₀1 hη₀.le
            calc (η₀ * (volume B_L).toReal) * ((dR + η₀) * (volume B_R).toReal) +
                  dL * (volume B_L).toReal * (η₀ * (volume B_R).toReal)
                = (η₀ * (dL + dR) + η₀ * η₀) * (volume B_L).toReal * (volume B_R).toReal := by ring
              _ ≤ (η₀ * (dL + dR) + η₀ * 1) * (volume B_L).toReal * (volume B_R).toReal := by
                  gcongr
              _ = η₀ * (dL + dR + 1) * (volume B_L).toReal * (volume B_R).toReal := by ring
  have hint_t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp hsplit.2
  have hint_Ioo : IntegrableOn (fun w => (birth i : ℝ) * Real.exp (-r * w) *
      (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A_ε).toReal +
        ((noiseLaw ν).prod (noiseLaw ν)
          {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
            l.length + 1 + r_list.length = n ∧
            sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
            sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
            (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal))
      (Ioo 0 t) :=
    hint_t.mono_set Ioo_subset_Ioc_self
  have hint_ε : IntegrableOn (fun w => (birth i : ℝ) * Real.exp (-r * w) *
      (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A_ε).toReal +
        ((noiseLaw ν).prod (noiseLaw ν)
          {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
            l.length + 1 + r_list.length = n ∧
            sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
            sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
            (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal))
      (Ioo 0 ε) :=
    hint_Ioo.mono_set (Ioo_subset_Ioo_right (by simp [t]; linarith))
  have hint_rest : IntegrableOn (fun w => (birth i : ℝ) * Real.exp (-r * w) *
      (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A_ε).toReal +
        ((noiseLaw ν).prod (noiseLaw ν)
          {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
            l.length + 1 + r_list.length = n ∧
            sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
            sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
            (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal))
      (Ico ε t) :=
    hint_Ioo.mono_set (Ico_subset_Ioo_left hε)
  have h_int_eq_ε : ((observedLaw ν birth death η f i t n) A_ε).toReal =
      ∫ w in Ioo 0 ε, (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A_ε).toReal
          +
          ((noiseLaw ν).prod (noiseLaw ν)
            {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
              l.length + 1 + r_list.length = n ∧
              sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
              sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
              (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal) := by
    rw [hsplit.1]
    have h_union : Ioo 0 t = Ioo 0 ε ∪ Ico ε t :=
      (Ioo_union_Ico_eq_Ioo hε (by change ε ≤ a + ε; linarith)).symm
    rw [h_union, setIntegral_union
      (Set.disjoint_left.mpr fun _ hx1 hx2 => by linarith [hx1.2, hx2.1])
      measurableSet_Ico hint_ε hint_rest]
    have hrest0 : ∫ w in Ico ε t, (birth i : ℝ) * Real.exp (-r * w) *
        (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n A_ε).toReal
          +
          ((noiseLaw ν).prod (noiseLaw ν)
            {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
              l.length + 1 + r_list.length = n ∧
              sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
              sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
              (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal) = 0 := by
      have h_ae : ∀ᵐ w ∂(volume.restrict (Ico ε t)),
          (birth i : ℝ) * Real.exp (-r * w) *
            (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n
              A_ε).toReal +
              ((noiseLaw ν).prod (noiseLaw ν)
                {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
                  l.length + 1 + r_list.length = n ∧
                  sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
                  sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
                  (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal) = 0
                    := by
        have hne_ae : ∀ᵐ w ∂(volume.restrict (Ico ε t)), w ≠ ε := by
          rw [ae_iff]
          refine measure_mono_null
            (fun w hw => show w ∈ ({ε} : Set ℝ) from by simpa using hw) ?_
          exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
        filter_upwards [ae_restrict_mem measurableSet_Ico, hne_ae] with w hw hne
        have hw' : w ∈ Ioo ε t := ⟨lt_of_le_of_ne hw.1 (Ne.symm hne), hw.2⟩
        rw [h_below w hw', mul_zero]
      rw [integral_eq_zero_of_ae h_ae]
    rw [hrest0, add_zero]
  -- Bound `|∫ w in Ioo 0 ε, ... - (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) *
  -- vol A_ε|`
  have hε_fin : volume (Ioo (0 : ℝ) ε) < ⊤ := measure_Ioo_lt_top
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) ε)) := ⟨by simp⟩
  have h_rhs_close : |(observedLaw ν birth death η f i t n A_ε).toReal -
      (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) * (volume A_ε).toReal| ≤
      ((birth i : ℝ) * (2 * M_D + D i a (List.ofFn l₀) + D i a (List.ofFn r₀) +
        D i a (List.ofFn l₀) * D i a (List.ofFn r₀) + 1)) * η₀ * (volume A_ε).toReal := by
    rw [h_int_eq_ε]
    have h_const_int : (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) *
        (volume A_ε).toReal =
        ∫ _ in Ioo (0 : ℝ) ε, (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) *
          (volume B_L).toReal * (volume B_R).toReal := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal hε.le, hvol_prod]; ring
    rw [h_const_int, ← integral_sub hint_ε integrableOn_const, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ w ∈ Ioo (0 : ℝ) ε,
        ‖(birth i : ℝ) * Real.exp (-r * w) *
            (2 * E ν birth death η f i (t - w) * (observedLaw ν birth death η f i (t - w) n
              A_ε).toReal +
              ((noiseLaw ν).prod (noiseLaw ν)
                {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
                  l.length + 1 + r_list.length = n ∧
                  sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
                  sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
                  (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal) -
          (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) *
            (volume B_L).toReal * (volume B_R).toReal‖ ≤
        ((birth i : ℝ) * (2 * M_D + D i a (List.ofFn l₀) + D i a (List.ofFn r₀) +
          D i a (List.ofFn l₀) * D i a (List.ofFn r₀) + 1)) *
          η₀ * (volume B_L).toReal * (volume B_R).toReal := by
      intro w hw
      rw [Real.norm_eq_abs]
      set obs_w := (observedLaw ν birth death η f i (t - w) n A_ε).toReal
      set B_w := ((noiseLaw ν).prod (noiseLaw ν)
        {q : Noise Regime × Noise Regime | ∃ l r_list : List ℝ,
          l.length + 1 + r_list.length = n ∧
          sampledGenealogy birth death η f i (t - w) q.1 = some (true, l) ∧
          sampledGenealogy birth death η f i (t - w) q.2 = some (true, r_list) ∧
          (fun idx : Fin n => (l ++ [t - w] ++ r_list).getD idx.val 0) ∈ A_ε}).toReal
      set dL := D i a (List.ofFn l₀)
      set dR := D i a (List.ofFn r₀)
      have hbi : (0 : ℝ) ≤ birth i := (birth i).2
      have hexp01 : 0 ≤ Real.exp (-r * w) ∧ Real.exp (-r * w) ≤ 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrpos.le) hw.1.le)⟩
      have hexp_close : |Real.exp (-r * w) - 1| ≤ η₀ := by
        have hdist : dist w 0 < ε₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hw.1]; exact hw.2.trans hε_ε₁
        simpa [Real.dist_eq] using (hε₁_exp hdist).le
      have hobs_bnd : |2 * E ν birth death η f i (t - w) * obs_w| ≤
          2 * M_D * (volume A_ε).toReal := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (E_nonneg _ _ _ _ _ _ _))
          ENNReal.toReal_nonneg)]
        have hE1 := E_le_one ν birth death η f i (t - w)
        have hobs_w := h_above_obs w hw
        calc 2 * E ν birth death η f i (t - w) * obs_w
            ≤ 2 * 1 * (M_D * (volume A_ε).toReal) := by gcongr
          _ = 2 * M_D * (volume A_ε).toReal := by ring
      have hBw_bnd := h_above_B w hw
      have hdL0 : 0 ≤ dL := hD.2.1 i m a l₀ ha.le (fun j => Ioo_subset_Icc_self (hl₀ j))
      have hdR0 : 0 ≤ dR := hD.2.1 i k a r₀ ha.le (fun j => Ioo_subset_Icc_self (hr₀ j))
      have h_split_id : (birth i : ℝ) * Real.exp (-r * w) * (2 * E ν birth death η f i (t - w) *
        obs_w + B_w) -
          (birth i : ℝ) * dL * dR * (volume B_L).toReal * (volume B_R).toReal =
          (birth i : ℝ) * Real.exp (-r * w) * (2 * E ν birth death η f i (t - w) * obs_w) +
          (birth i : ℝ) * Real.exp (-r * w) * (B_w - dL * dR * (volume B_L).toReal * (volume
            B_R).toReal) +
          (birth i : ℝ) * (Real.exp (-r * w) - 1) * (dL * dR * (volume B_L).toReal * (volume
            B_R).toReal) := by
        ring
      rw [h_split_id]
      have ht1 : |(birth i : ℝ) * Real.exp (-r * w) * (2 * E ν birth death η f i (t - w) * obs_w)| ≤
          (birth i : ℝ) * (2 * M_D * (volume A_ε).toReal) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hbi, abs_of_nonneg hexp01.1]
        have h1 : (birth i : ℝ) * Real.exp (-r * w) ≤ (birth i : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp01.2 hbi
        have h2 : (birth i : ℝ) * Real.exp (-r * w) * |2 * E ν birth death η f i (t - w) * obs_w| ≤
            (birth i : ℝ) * 1 * (2 * M_D * (volume A_ε).toReal) :=
          mul_le_mul h1 hobs_bnd (abs_nonneg _) (mul_nonneg hbi zero_le_one)
        linarith
      have ht2 : |(birth i : ℝ) * Real.exp (-r * w) * (B_w - dL * dR * (volume B_L).toReal *
        (volume B_R).toReal)| ≤
          (birth i : ℝ) * (η₀ * (dL + dR + 1) * (volume B_L).toReal * (volume B_R).toReal) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hbi, abs_of_nonneg hexp01.1]
        have h1 : (birth i : ℝ) * Real.exp (-r * w) ≤ (birth i : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp01.2 hbi
        have h2 : (birth i : ℝ) * Real.exp (-r * w) *
              |B_w - dL * dR * (volume B_L).toReal * (volume B_R).toReal| ≤
            (birth i : ℝ) * 1 * (η₀ * (dL + dR + 1) * (volume B_L).toReal * (volume B_R).toReal) :=
          mul_le_mul h1 hBw_bnd (abs_nonneg _) (mul_nonneg hbi zero_le_one)
        linarith
      have ht3 : |(birth i : ℝ) * (Real.exp (-r * w) - 1) * (dL * dR * (volume B_L).toReal *
        (volume B_R).toReal)| ≤
          (birth i : ℝ) * η₀ * (dL * dR * (volume B_L).toReal * (volume B_R).toReal) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hbi,
          abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hdL0 hdR0) hvol_BL_pos.le)
            hvol_BR_pos.le)]
        gcongr
      have ht1' : (birth i : ℝ) * (2 * M_D * (volume A_ε).toReal) ≤
          (birth i : ℝ) * (2 * M_D * η₀ * (volume B_L).toReal * (volume B_R).toReal) := by
        rw [hvol_prod]
        calc (birth i : ℝ) * (2 * M_D * (ε * (volume B_L).toReal * (volume B_R).toReal))
            ≤ (birth i : ℝ) * (2 * M_D * (η₀ * (volume B_L).toReal * (volume B_R).toReal)) := by
              gcongr
          _ = _ := by ring
      calc |(birth i : ℝ) * Real.exp (-r * w) * (2 * E ν birth death η f i (t - w) * obs_w) +
            (birth i : ℝ) * Real.exp (-r * w) * (B_w - dL * dR * (volume B_L).toReal * (volume
              B_R).toReal) +
            (birth i : ℝ) * (Real.exp (-r * w) - 1) * (dL * dR * (volume B_L).toReal * (volume
              B_R).toReal)|
          ≤ |(birth i : ℝ) * Real.exp (-r * w) * (2 * E ν birth death η f i (t - w) * obs_w) +
              (birth i : ℝ) * Real.exp (-r * w) * (B_w - dL * dR * (volume B_L).toReal * (volume
                B_R).toReal)| +
            |(birth i : ℝ) * (Real.exp (-r * w) - 1) * (dL * dR * (volume B_L).toReal * (volume
              B_R).toReal)| :=
              abs_add_le _ _
        _ ≤ |(birth i : ℝ) * Real.exp (-r * w) * (2 * E ν birth death η f i (t - w) * obs_w)| +
            |(birth i : ℝ) * Real.exp (-r * w) * (B_w - dL * dR * (volume B_L).toReal * (volume
              B_R).toReal)| +
            |(birth i : ℝ) * (Real.exp (-r * w) - 1) * (dL * dR * (volume B_L).toReal * (volume
              B_R).toReal)| := by
              gcongr; exact abs_add_le _ _
        _ ≤ (birth i : ℝ) * (2 * M_D * η₀ * (volume B_L).toReal * (volume B_R).toReal) +
            (birth i : ℝ) * (η₀ * (dL + dR + 1) * (volume B_L).toReal * (volume B_R).toReal) +
            (birth i : ℝ) * η₀ * (dL * dR * (volume B_L).toReal * (volume B_R).toReal) := by
              gcongr; exact ht1.trans ht1'
        _ = ((birth i : ℝ) * (2 * M_D + dL + dR + dL * dR + 1)) *
              η₀ * (volume B_L).toReal * (volume B_R).toReal := by ring
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg (_ : ℝ))
      (integrableOn_const : IntegrableOn (fun _ =>
        ((birth i : ℝ) * (2 * M_D + D i a (List.ofFn l₀) + D i a (List.ofFn r₀) +
          D i a (List.ofFn l₀) * D i a (List.ofFn r₀) + 1)) *
          η₀ * (volume B_L).toReal * (volume B_R).toReal) (Ioo 0 ε)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact hpt w hw
    · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal hε.le, hvol_prod]; ring
  have hcomb : |D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) -
        (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀)| * (volume A_ε).toReal ≤
      (1 + (birth i : ℝ) * (2 * M_D + D i a (List.ofFn l₀) + D i a (List.ofFn r₀) +
        D i a (List.ofFn l₀) * D i a (List.ofFn r₀) + 1)) * η₀ * (volume A_ε).toReal := by
    have hid : (D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) -
          (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀)) * (volume A_ε).toReal =
        (D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) * (volume A_ε).toReal -
          (observedLaw ν birth death η f i t n A_ε).toReal) +
        ((observedLaw ν birth death η f i t n A_ε).toReal -
          (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) * (volume A_ε).toReal) := by
      ring
    rw [← abs_of_pos hvol_A_pos, ← abs_mul, hid]
    calc |(D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) * (volume A_ε).toReal -
            (observedLaw ν birth death η f i t n A_ε).toReal) +
          ((observedLaw ν birth death η f i t n A_ε).toReal -
            (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) * (volume A_ε).toReal)|
        ≤ |D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) * (volume A_ε).toReal -
            (observedLaw ν birth death η f i t n A_ε).toReal| +
          |(observedLaw ν birth death η f i t n A_ε).toReal -
            (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) * (volume A_ε).toReal| :=
            abs_add_le _ _
      _ = |(observedLaw ν birth death η f i t n A_ε).toReal -
            D i a (List.ofFn l₀ ++ [a] ++ List.ofFn r₀) * (volume A_ε).toReal| +
          |(observedLaw ν birth death η f i t n A_ε).toReal -
            (birth i : ℝ) * D i a (List.ofFn l₀) * D i a (List.ofFn r₀) * (volume A_ε).toReal| := by
            rw [abs_sub_comm]
      _ ≤ η₀ * (volume A_ε).toReal +
          ((birth i : ℝ) * (2 * M_D + D i a (List.ofFn l₀) + D i a (List.ofFn r₀) +
            D i a (List.ofFn l₀) * D i a (List.ofFn r₀) + 1)) * η₀ * (volume A_ε).toReal :=
            add_le_add h_lhs_close h_rhs_close
      _ = _ := by rw [abs_of_pos hvol_A_pos]; ring
  exact le_of_mul_le_mul_right hcomb hvol_A_pos

private lemma D_speciation_glue {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (D : Regime → ℝ → List ℝ → ℝ) (hD : IsLikelihood ν birth death η f D)
    (i : Regime) (a : ℝ) (l r : List ℝ) (ha : 0 ≤ a)
    (hl : ∀ s ∈ l, s ∈ Icc 0 a) (hr_mem : ∀ s ∈ r, s ∈ Icc 0 a) :
    D i a (l ++ [a] ++ r) = (birth i : ℝ) * D i a l * D i a r := by
  let r_rate : ℝ := (birth i : ℝ) + death i + η
  by_cases hr : r_rate = 0
  · have hb0 : (birth i : ℝ) = 0 := by
      have hb' : (0 : ℝ) ≤ birth i := (birth i).2
      have hd' : (0 : ℝ) ≤ death i := (death i).2
      have hη' : (0 : ℝ) ≤ η := η.2
      dsimp [r_rate] at hr; linarith
    obtain ⟨_, hpos⟩ := D_eq_of_rate_zero ν birth death η f hbirth hdeath hfinite D hD i hr
    let h := l ++ [a] ++ r
    let x₀ : Fin h.length → ℝ := fun idx => h.getD idx.val 0
    have hx₀ : List.ofFn x₀ = h := by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp [x₀, List.getD_eq_getElem?_getD]
    have hx₀_mem : ∀ idx, x₀ idx ∈ Icc 0 a := fun idx => by
      have hk : idx.val < h.length := idx.isLt
      have hget : x₀ idx = h[idx.val] := by
        simp [x₀, List.getD_eq_getElem?_getD]
      rw [hget]
      have hmem := List.getElem_mem hk
      rcases List.mem_append.mp hmem with hmem1 | hmem2
      · rcases List.mem_append.mp hmem1 with hml | hma
        · exact hl _ hml
        · rw [List.mem_singleton.mp hma]; exact ⟨ha, le_rfl⟩
      · exact hr_mem _ hmem2
    have hlen : 0 < h.length := by simp [h]
    change D i a h = (birth i : ℝ) * D i a l * D i a r
    rw [← hx₀, hpos h.length a x₀ hlen ha hx₀_mem, hb0]; ring
  · have hrpos : 0 < r_rate := lt_of_le_of_ne (by positivity) (Ne.symm hr)
    let m := l.length
    let k := r.length
    let l₀ : Fin m → ℝ := fun j => l.getD j.val 0
    let r₀ : Fin k → ℝ := fun j => r.getD j.val 0
    have hl₀_list : List.ofFn l₀ = l := by
      refine List.ext_getElem (by simp [m]) fun j h1 h2 => ?_
      simp [l₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    have hr₀_list : List.ofFn r₀ = r := by
      refine List.ext_getElem (by simp [k]) fun j h1 h2 => ?_
      simp [r₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    have hl₀_mem : ∀ j, l₀ j ∈ Icc 0 a := fun j => by
      have hj : j.val < l.length := j.isLt
      have hget : l₀ j = l[j.val] := by
        simp [l₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [hget]; exact hl _ (List.getElem_mem hj)
    have hr₀_mem : ∀ j, r₀ j ∈ Icc 0 a := fun j => by
      have hj : j.val < r.length := j.isLt
      have hget : r₀ j = r[j.val] := by
        simp [r₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rw [hget]; exact hr_mem _ (List.getElem_mem hj)
    have hpos_a : ∀ (a' : ℝ) (ha' : 0 < a') (x : Fin m → ℝ) (z : Fin k → ℝ),
        (∀ j, x j ∈ Icc 0 a') → (∀ j, z j ∈ Icc 0 a') →
        D i a' (List.ofFn x ++ [a'] ++ List.ofFn z) =
          (birth i : ℝ) * D i a' (List.ofFn x) * D i a' (List.ofFn z) := by
      intro a' ha' x z hx hz
      let ax : ℕ → Fin m → ℝ := fun q j =>
        (1 - 1 / ((q : ℝ) + 2)) * x j + (1 / ((q : ℝ) + 2)) * (a' / 2)
      let az : ℕ → Fin k → ℝ := fun q j =>
        (1 - 1 / ((q : ℝ) + 2)) * z j + (1 / ((q : ℝ) + 2)) * (a' / 2)
      have hax_mem : ∀ q j, ax q j ∈ Ioo 0 a' := fun q j => by
        have hq0 : (0 : ℝ) < 1 / ((q : ℝ) + 2) := by positivity
        have hq1 : (1 : ℝ) / ((q : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hxj := hx j
        dsimp [ax]; constructor <;> nlinarith [hxj.1, hxj.2]
      have haz_mem : ∀ q j, az q j ∈ Ioo 0 a' := fun q j => by
        have hq0 : (0 : ℝ) < 1 / ((q : ℝ) + 2) := by positivity
        have hq1 : (1 : ℝ) / ((q : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hzj := hz j
        dsimp [az]; constructor <;> nlinarith [hzj.1, hzj.2]
      have h0 : Filter.Tendsto (fun q : ℕ => (1 : ℝ) / ((q : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        have h0' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h0'
      have hlim_x : Filter.Tendsto ax Filter.atTop (𝓝 x) := by
        refine tendsto_pi_nhds.mpr fun j => ?_
        have h1 : Filter.Tendsto
            (fun q : ℕ => (1 - 1 / ((q : ℝ) + 2)) * x j + (1 / ((q : ℝ) + 2)) * (a' / 2))
            Filter.atTop (𝓝 ((1 - 0) * x j + 0 * (a' / 2))) :=
          ((tendsto_const_nhds.sub h0).mul tendsto_const_nhds).add (h0.mul tendsto_const_nhds)
        simpa [ax] using h1
      have hlim_z : Filter.Tendsto az Filter.atTop (𝓝 z) := by
        refine tendsto_pi_nhds.mpr fun j => ?_
        have h1 : Filter.Tendsto
            (fun q : ℕ => (1 - 1 / ((q : ℝ) + 2)) * z j + (1 / ((q : ℝ) + 2)) * (a' / 2))
            Filter.atTop (𝓝 ((1 - 0) * z j + 0 * (a' / 2))) :=
          ((tendsto_const_nhds.sub h0).mul tendsto_const_nhds).add (h0.mul tendsto_const_nhds)
        simpa [az] using h1
      have hlim_c : Filter.Tendsto (fun q => concatVec (ax q) a' (az q)) Filter.atTop
          (𝓝 (concatVec x a' z)) := by
        refine tendsto_pi_nhds.mpr fun idx => ?_
        rcases lt_trichotomy idx.val m with hlt | heq | hgt
        · have hidx : idx = ⟨(⟨idx.val, hlt⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
          rw [hidx]
          have h_eq : (fun q => concatVec (ax q) a' (az q) ⟨(⟨idx.val, hlt⟩ : Fin m).val, by
            omega⟩) =
              fun q => ax q ⟨idx.val, hlt⟩ := funext fun q => concatVec_lt _ _ _ _
          rw [h_eq, concatVec_lt]
          exact (tendsto_pi_nhds.mp hlim_x) ⟨idx.val, hlt⟩
        · have hidx : idx = ⟨m, by omega⟩ := Fin.ext heq
          rw [hidx]
          have h_eq : (fun q => concatVec (ax q) a' (az q) ⟨m, by omega⟩) = fun _ => a' :=
            funext fun q => concatVec_mid _ _ _
          rw [h_eq, concatVec_mid]; exact tendsto_const_nhds
        · have hlt_k : idx.val - m - 1 < k := by omega
          have hidx : idx = ⟨m + 1 + (⟨idx.val - m - 1, hlt_k⟩ : Fin k).val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]
          have h_eq : (fun q => concatVec (ax q) a' (az q)
              ⟨m + 1 + (⟨idx.val - m - 1, hlt_k⟩ : Fin k).val, by omega⟩) =
              fun q => az q ⟨idx.val - m - 1, hlt_k⟩ := funext fun q => concatVec_gt _ _ _ _
          rw [h_eq, concatVec_gt]
          exact (tendsto_pi_nhds.mp hlim_z) ⟨idx.val - m - 1, hlt_k⟩
      have hlim_lhs : Filter.Tendsto (fun q => D i a' (List.ofFn (ax q) ++ [a'] ++ List.ofFn (az
        q)))
          Filter.atTop (𝓝 (D i a' (List.ofFn x ++ [a'] ++ List.ofFn z))) := by
        simp_rw [← concatVec_ofFn]
        exact ((hD.1 i (m + 1 + k)).continuousWithinAt
          ⟨ha'.le, concatVec_mem x a' z hx hz ha'.le⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.prodMk_nhds hlim_c)
            (Filter.Eventually.of_forall fun q => ⟨ha'.le,
              concatVec_mem (ax q) a' (az q) (fun j => Ioo_subset_Icc_self (hax_mem q j))
                (fun j => Ioo_subset_Icc_self (haz_mem q j)) ha'.le⟩))
      have hlim_Lx : Filter.Tendsto (fun q => D i a' (List.ofFn (ax q))) Filter.atTop
          (𝓝 (D i a' (List.ofFn x))) :=
        ((hD.1 i m).continuousWithinAt ⟨ha'.le, hx⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.prodMk_nhds hlim_x)
            (Filter.Eventually.of_forall fun q =>
              ⟨ha'.le, fun j => Ioo_subset_Icc_self (hax_mem q j)⟩))
      have hlim_Rz : Filter.Tendsto (fun q => D i a' (List.ofFn (az q))) Filter.atTop
          (𝓝 (D i a' (List.ofFn z))) :=
        ((hD.1 i k).continuousWithinAt ⟨ha'.le, hz⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_const_nhds.prodMk_nhds hlim_z)
            (Filter.Eventually.of_forall fun q =>
              ⟨ha'.le, fun j => Ioo_subset_Icc_self (haz_mem q j)⟩))
      have hlim_rhs : Filter.Tendsto
          (fun q => (birth i : ℝ) * D i a' (List.ofFn (ax q)) * D i a' (List.ofFn (az q)))
          Filter.atTop (𝓝 ((birth i : ℝ) * D i a' (List.ofFn x) * D i a' (List.ofFn z))) :=
        (tendsto_const_nhds.mul hlim_Lx).mul hlim_Rz
      exact tendsto_nhds_unique hlim_lhs
        (hlim_rhs.congr (fun q =>
          (D_speciation_glue_interior ν birth death η f hbirth hdeath hfinite D hD i ha' hrpos
            (ax q) (az q) (hax_mem q) (haz_mem q)).symm))
    by_cases ha0 : 0 < a
    · rw [← hl₀_list, ← hr₀_list]
      exact hpos_a a ha0 l₀ r₀ hl₀_mem hr₀_mem
    · have ha_eq : a = 0 := le_antisymm (not_lt.mp ha0) ha
      subst ha_eq
      rw [← hl₀_list, ← hr₀_list]
      let am : ℕ → ℝ := fun q => 1 / ((q : ℝ) + 2)
      have ham_pos : ∀ q, 0 < am q := fun q => by positivity
      have ham_lim : Filter.Tendsto am Filter.atTop (𝓝 0) := by
        have h0' := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        simpa [am, Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h0'
      have hl₀0 : ∀ j, l₀ j = 0 := fun j => le_antisymm (hl₀_mem j).2 (hl₀_mem j).1
      have hr₀0 : ∀ j, r₀ j = 0 := fun j => le_antisymm (hr₀_mem j).2 (hr₀_mem j).1
      have hlim_c : Filter.Tendsto (fun q => concatVec l₀ (am q) r₀) Filter.atTop
          (𝓝 (concatVec l₀ 0 r₀)) := by
        refine tendsto_pi_nhds.mpr fun idx => ?_
        rcases lt_trichotomy idx.val m with hlt | heq | hgt
        · have hidx : idx = ⟨(⟨idx.val, hlt⟩ : Fin m).val, by omega⟩ := Fin.ext rfl
          rw [hidx]
          have h_eq : (fun q => concatVec l₀ (am q) r₀ ⟨(⟨idx.val, hlt⟩ : Fin m).val, by omega⟩) =
              fun _ => l₀ ⟨idx.val, hlt⟩ := funext fun q => concatVec_lt _ _ _ _
          rw [h_eq, concatVec_lt]; exact tendsto_const_nhds
        · have hidx : idx = ⟨m, by omega⟩ := Fin.ext heq
          rw [hidx]
          have h_eq : (fun q => concatVec l₀ (am q) r₀ ⟨m, by omega⟩) = am :=
            funext fun q => concatVec_mid _ _ _
          rw [h_eq, concatVec_mid]; exact ham_lim
        · have hlt_k : idx.val - m - 1 < k := by omega
          have hidx : idx = ⟨m + 1 + (⟨idx.val - m - 1, hlt_k⟩ : Fin k).val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]
          have h_eq : (fun q => concatVec l₀ (am q) r₀
              ⟨m + 1 + (⟨idx.val - m - 1, hlt_k⟩ : Fin k).val, by omega⟩) =
              fun _ => r₀ ⟨idx.val - m - 1, hlt_k⟩ := funext fun q => concatVec_gt _ _ _ _
          rw [h_eq, concatVec_gt]; exact tendsto_const_nhds
      have hlim_lhs : Filter.Tendsto
          (fun q => D i (am q) (List.ofFn l₀ ++ [am q] ++ List.ofFn r₀))
          Filter.atTop (𝓝 (D i 0 (List.ofFn l₀ ++ [0] ++ List.ofFn r₀))) := by
        simp_rw [← concatVec_ofFn]
        exact ((hD.1 i (m + 1 + k)).continuousWithinAt ⟨le_rfl, concatVec_mem l₀ 0 r₀
          hl₀_mem hr₀_mem le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (ham_lim.prodMk_nhds hlim_c)
            (Filter.Eventually.of_forall fun q => ⟨(ham_pos q).le,
              concatVec_mem l₀ (am q) r₀
                (fun j => ⟨(hl₀_mem j).1, (hl₀_mem j).2.trans (ham_pos q).le⟩)
                (fun j => ⟨(hr₀_mem j).1, (hr₀_mem j).2.trans (ham_pos q).le⟩)
                (ham_pos q).le⟩))
      have hlim_L : Filter.Tendsto (fun q => D i (am q) (List.ofFn l₀)) Filter.atTop
          (𝓝 (D i 0 (List.ofFn l₀))) :=
        ((hD.1 i m).continuousWithinAt ⟨le_rfl, hl₀_mem⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (ham_lim.prodMk_nhds tendsto_const_nhds)
            (Filter.Eventually.of_forall fun q =>
              ⟨(ham_pos q).le, fun j => ⟨(hl₀_mem j).1, (hl₀_mem j).2.trans (ham_pos q).le⟩⟩))
      have hlim_R : Filter.Tendsto (fun q => D i (am q) (List.ofFn r₀)) Filter.atTop
          (𝓝 (D i 0 (List.ofFn r₀))) :=
        ((hD.1 i k).continuousWithinAt ⟨le_rfl, hr₀_mem⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (ham_lim.prodMk_nhds tendsto_const_nhds)
            (Filter.Eventually.of_forall fun q =>
              ⟨(ham_pos q).le, fun j => ⟨(hr₀_mem j).1, (hr₀_mem j).2.trans (ham_pos q).le⟩⟩))
      have hlim_rhs : Filter.Tendsto
          (fun q => (birth i : ℝ) * D i (am q) (List.ofFn l₀) * D i (am q) (List.ofFn r₀))
          Filter.atTop (𝓝 ((birth i : ℝ) * D i 0 (List.ofFn l₀) * D i 0 (List.ofFn r₀))) :=
        (tendsto_const_nhds.mul hlim_L).mul hlim_R
      exact tendsto_nhds_unique hlim_lhs
        (hlim_rhs.congr (fun q =>
          (hpos_a (am q) (ham_pos q) l₀ r₀
            (fun j => ⟨(hl₀_mem j).1, (hl₀_mem j).2.trans (ham_pos q).le⟩)
            (fun j => ⟨(hr₀_mem j).1, (hr₀_mem j).2.trans (ham_pos q).le⟩)).symm))

end Helpers

/-- **Backward equations for a birth–death process with regime shifts.** Rates are
nonnegative, fresh regimes have probability law `ν`, and present-day sampling is independent
with fraction `f`. `hfinite` expresses the nonexplosive, finite-horizon branching construction;
measurable rates and a continuous likelihood density specify the probabilistic meaning of
the source's observables. Regime space need not be finite, and neither rate must be positive.

Time is measured backward from the present. For any fixed observed planar descendant tree
with divergence ages `h`, `D i t h` is its likelihood with no shift on the observed genealogy.
Shifts in unsampled side branches are allowed and are integrated out through `E`. Its backward
equation holds above that tree's root, with a right derivative at the root. `E` is the
probability of no sampled descendant, and `Φ t η` averages it over a newly drawn regime.
At tips `E i 0 = 1 - f` and `D i 0 [] = f`. At an observed speciation of age `a`, the two
ordered daughter likelihoods multiply with the birth rate. With no shifts and complete
sampling, unequal birth and death rates give the stated negative-exponential extinction law.

Sources: D. L. Rabosky, J. S. Mitchell and J. Chang, "Is BAMM flawed? Theoretical and practical
concerns in the analysis of multi-rate diversification models", Systematic Biology (2017),
https://doi.org/10.1093/sysbio/syx037, section "Likelihoods of Rate-Shift Models", equations
(1)–(2); W. P. Maddison, P. E. Midford and S. P. Otto, "Estimating a binary
character's effect on speciation and extinction", Systematic Biology (2007). -/
public theorem backward_equations {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (D : Regime → ℝ → List ℝ → ℝ) (hD : IsLikelihood ν birth death η f D) :
    (∀ i (h : List ℝ) (a t : ℝ), 0 ≤ a → (∀ s ∈ h, s ∈ Icc 0 a) → a ≤ t →
      HasDerivWithinAt (fun s => D i s h)
        (-((birth i : ℝ) + death i + η) * D i t h +
          2 * birth i * D i t h * E ν birth death η f i t) (Ici a) t) ∧
    (∀ i t, 0 ≤ t → HasDerivWithinAt (E ν birth death η f i)
      ((death i : ℝ) - ((birth i : ℝ) + death i + η) * E ν birth death η f i t +
        birth i * E ν birth death η f i t ^ 2 + η * Φ ν birth death f t η) (Ici 0) t) ∧
    (∀ i, E ν birth death η f i 0 = 1 - (f : ℝ) ∧ D i 0 [] = (f : ℝ)) ∧
    (∀ i a (l r : List ℝ), 0 ≤ a → (∀ s ∈ l, s ∈ Icc 0 a) →
      (∀ s ∈ r, s ∈ Icc 0 a) → D i a (l ++ [a] ++ r) = birth i * D i a l * D i a r) ∧
    (η = 0 → (f : ℝ) = 1 → ∀ i t, 0 ≤ t → birth i ≠ death i →
      E ν birth death η f i t =
        (death i : ℝ) * (1 - Real.exp (-(((birth i : ℝ) - death i) * t))) /
          ((birth i : ℝ) - death i * Real.exp (-(((birth i : ℝ) - death i) * t)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i h a t ha hh hat
    exact D_hasDerivWithinAt ν birth death η f hbirth hdeath hfinite D hD i h a t ha hh hat
  · intro i t ht
    exact E_hasDerivWithinAt ν birth death η f hbirth hdeath hfinite i ht
  · intro i
    exact ⟨E_zero ν birth death η f i, D_zero_nil ν birth death η f hbirth hdeath hfinite D hD i⟩
  · intro i a l r ha hl hr
    exact D_speciation_glue ν birth death η f hbirth hdeath hfinite D hD i a l r ha hl hr
  · intro hη hf i t ht hne
    exact E_riccati ν birth death η f hbirth hdeath hfinite hη hf i ht hne

end WantedExt.Biology.RateShiftBirthDeathWanted
