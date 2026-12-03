/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berkson's finite hospital selection model

Consider a finite set of diagnoses that occur independently with incidences `p i ∈ (0, 1)`.
Let `t i ∈ [0, 1]` be the probability that diagnosis `i` does not trigger admission, with
independent triggers and a background non-admission factor `t₀ ∈ (0, 1]`. For any group
specified by the diagnoses other than `c`, with positive total admitted mass, the admitted
frequency of `c` is its population incidence if `t c = 1`. This extends Berkson's zero-rate
comparison to arbitrary finite diagnostic groups and allows background admission (`t₀ < 1`).

## References

* Joseph Berkson, *Limitations of the Application of Fourfold Table Analysis to Hospital Data*,
  Biometrics Bulletin 2 (1946), no. 3, pp. 47–53, “Comment” (the unnumbered zero-selective-rate
  comparison); reprinted in International Journal of Epidemiology 43 (2014), no. 2, pp. 511–515,
  https://doi.org/10.1093/ije/dyu022.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.BerksonFiniteSelection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The population probability `∏_{i ∈ S} p_i ∏_{i ∉ S} (1 - p_i)` that the set of diseases of a
person is exactly `S`. -/
def diseaseSetProb (p : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

/-- The admission probability `f_S = 1 - t₀ ∏_{i ∈ S} t_i` of a person whose set of diseases is
`S`. -/
def admissionProb (t₀ : ℝ) (t : ι → ℝ) (S : Finset ι) : ℝ :=
  1 - t₀ * ∏ i ∈ S, t i

/-- The hospital mass `P(diseases = S, admitted) = P(S) f_S`. -/
def hospitalMass (p : ι → ℝ) (t₀ : ℝ) (t : ι → ℝ) (S : Finset ι) : ℝ :=
  diseaseSetProb p S * admissionProb t₀ t S

/-- The frequency of disease `c` among admitted persons whose disease set satisfies `G`:
`∑_{S ∈ G, c ∈ S} P(S, admitted) / ∑_{S ∈ G} P(S, admitted)`. It is meaningful when the group has
positive admitted mass; if that mass is `0`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def hospitalFrequency (p : ι → ℝ) (t₀ : ℝ) (t : ι → ℝ) (G : Finset ι → Prop)
    [DecidablePred G] (c : ι) : ℝ :=
  (∑ S ∈ Finset.univ.filter (fun S => G S ∧ c ∈ S), hospitalMass p t₀ t S) /
    ∑ S ∈ Finset.univ.filter G, hospitalMass p t₀ t S

open Finset

-- Inserting `c` pairs each group member without it with one that has it.
private theorem sum_group_with (c : ι) (G : Finset ι → Prop) [DecidablePred G]
    (f : Finset ι → ℝ) :
    ∑ S ∈ univ.filter (fun S => G (S.erase c) ∧ c ∈ S), f S =
      ∑ S ∈ univ.filter (fun S => G S ∧ c ∉ S), f (insert c S) := by
  symm
  refine sum_nbij' (insert c) (·.erase c) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    obtain ⟨hG, hcS⟩ := (mem_filter.mp hS).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [erase_insert hcS] using hG,
      mem_insert_self _ _⟩
  · intro T hT
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2.1, notMem_erase _ _⟩
  · intro S hS
    exact erase_insert (mem_filter.mp hS).2.2
  · intro T hT
    exact insert_erase (mem_filter.mp hT).2.2

private theorem sum_group (c : ι) (G : Finset ι → Prop) [DecidablePred G]
    (f : Finset ι → ℝ) :
    ∑ S ∈ univ.filter (fun S => G (S.erase c)), f S =
      ∑ S ∈ univ.filter (fun S => G S ∧ c ∉ S), (f (insert c S) + f S) := by
  have hfilter : (univ.filter (fun S => G (S.erase c))).filter (fun S => c ∉ S) =
      univ.filter (fun S => G S ∧ c ∉ S) := by
    ext S
    simp only [mem_filter, mem_univ, true_and]
    exact and_congr_left (fun hcS => by rw [erase_eq_of_notMem hcS])
  rw [sum_add_distrib, ← sum_group_with, ← filter_filter, ← hfilter,
    sum_filter_add_sum_filter_not]

-- Pull out the population factor for `c` from each of the two paired masses.
private theorem hospitalMass_pair (p t : ι → ℝ) (t₀ : ℝ) {c : ι} {S : Finset ι}
    (hcS : c ∉ S) :
    let w := (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase c, (1 - p i)
    let u := t₀ * ∏ i ∈ S, t i
    hospitalMass p t₀ t (insert c S) = p c * w * (1 - t c * u) ∧
      hospitalMass p t₀ t S = (1 - p c) * w * (1 - u) := by
  have hcSc : c ∈ Sᶜ := mem_compl.mpr hcS
  dsimp only
  constructor
  · rw [hospitalMass, diseaseSetProb, admissionProb, compl_insert, prod_insert hcS, prod_insert hcS]
    ring
  · rw [hospitalMass, diseaseSetProb, admissionProb,
      ← prod_erase_mul _ (fun i => 1 - p i) hcSc]
    ring

/-- **Pair formula for the admitted frequency.** For a group specified by the other diagnoses,
write `w S = (∏ i ∈ S, p i) * ∏ i ∉ S, i ≠ c, (1 - p i)` for the population probability that the
other diagnoses are exactly `S`. Write `u S = t₀ * ∏ i ∈ S, t i` for the probability of not being
admitted with exactly those diagnoses and without `c`, including the background factor `t₀`.
The admitted masses with and without `c` are
`p c * w S * (1 - t c * u S)` and `(1 - p c) * w S * (1 - u S)`, respectively. The frequency is
the sum of the first masses divided by the sum of both, over the qualifying sets without `c`.
The identity holds algebraically for all parameters, including when both denominators vanish. -/
theorem hospitalFrequency_eq_sum_erase (p t : ι → ℝ) (t₀ : ℝ) (c : ι)
    (G : Finset ι → Prop) [DecidablePred G] :
    let sets := univ.filter (fun S => G S ∧ c ∉ S)
    let w (S : Finset ι) := (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase c, (1 - p i)
    let u (S : Finset ι) := t₀ * ∏ i ∈ S, t i
    hospitalFrequency p t₀ t (fun S => G (S.erase c)) c =
      (∑ S ∈ sets, p c * w S * (1 - t c * u S)) /
        ∑ S ∈ sets, (p c * w S * (1 - t c * u S) + (1 - p c) * w S * (1 - u S)) := by
  dsimp only
  rw [hospitalFrequency, sum_group_with, sum_group]
  congr 1
  · exact sum_congr rfl (fun _ hS => (hospitalMass_pair p t t₀ (mem_filter.mp hS).2.2).1)
  · refine sum_congr rfl (fun _ hS => ?_)
    obtain ⟨hwith, hwithout⟩ := hospitalMass_pair p t t₀ (mem_filter.mp hS).2.2
    exact congrArg₂ (· + ·) hwith hwithout

/-- **A disease with selective rate zero is compared validly** (Berkson 1946). Under the
independent population disease law (`diseaseSetProb`), let the diseases occur independently with
incidences `p_i ∈ (0, 1)` and probabilities `t_i ∈ [0, 1]` of not triggering admission, let
`t₀ ∈ (0, 1]`, and let disease `c` have selective rate zero, `t_c = 1`. For a diagnostic group
given by a predicate `G` on the other diseases, `S ∈ group ↔ G (S.erase c)`, with positive
admitted mass, the frequency of `c` among admitted members of the group is its population
incidence `p_c`.

Source: Berkson (1946), comment on valid comparisons. -/
theorem hospitalFrequency_eq_of_rate_zero (p t : ι → ℝ) (t₀ : ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1) (c : ι) (hc : t c = 1) (G : Finset ι → Prop) [DecidablePred G]
    (hpos : 0 < ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c)), hospitalMass p t₀ t S) :
    hospitalFrequency p t₀ t (fun S => G (S.erase c)) c = p c := by
  -- The probability bounds specify the model; the algebra needs only `hc` and `hpos`.
  have _modelBounds : (∀ i, 0 < p i ∧ p i < 1 ∧ 0 ≤ t i ∧ t i ≤ 1) ∧ 0 < t₀ ∧ t₀ ≤ 1 :=
    ⟨fun i => ⟨hp0 i, hp1 i, ht0 i, ht1 i⟩, ht₀, ht₀'⟩
  rw [hospitalFrequency, div_eq_iff hpos.ne', sum_group_with, sum_group, mul_sum]
  refine sum_congr rfl (fun _ hS => ?_)
  obtain ⟨hwith, hwithout⟩ := hospitalMass_pair p t t₀ (mem_filter.mp hS).2.2
  rw [hwith, hwithout, hc, one_mul]
  ring

private theorem hospitalFrequency_congr (p t : ι → ℝ) (t₀ : ℝ) {G₁ G₂ : Finset ι → Prop}
    [DecidablePred G₁] [DecidablePred G₂] (hG : ∀ S, G₁ S ↔ G₂ S) (c : ι) :
    hospitalFrequency p t₀ t G₁ c = hospitalFrequency p t₀ t G₂ c := by
  unfold hospitalFrequency
  congr 1
  · exact Finset.sum_congr (Finset.filter_congr fun S _ => and_congr_left' (hG S)) fun _ _ => rfl
  · exact Finset.sum_congr (Finset.filter_congr fun S _ => hG S) fun _ _ => rfl

omit [Fintype ι] in
private theorem sum_powerset_weight (p : ι → ℝ) (R : Finset ι) :
    ∑ U ∈ R.powerset, (∏ i ∈ U, p i) * ∏ i ∈ R \ U, (1 - p i) = 1 := by
  rw [← Finset.prod_add]
  simp

omit [Fintype ι] in
private theorem sum_powerset_weight_mul (p t : ι → ℝ) (R : Finset ι) :
    ∑ U ∈ R.powerset, ((∏ i ∈ U, p i) * ∏ i ∈ R \ U, (1 - p i)) * (∏ i ∈ U, t i) =
      ∏ i ∈ R, (p i * t i + (1 - p i)) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

private theorem hospitalFrequency_mem_eq (p t : ι → ℝ) (t₀ : ℝ) {a b : ι} (hab : a ≠ b)
    (hpb : p b ≠ 0) :
    let R : Finset ι := (univ.erase a).erase b
    let K : ℝ := t₀ * ∏ i ∈ R, (p i * t i + (1 - p i))
    hospitalFrequency p t₀ t (fun S => b ∈ S) a =
      (p a * (1 - K * t a * t b)) /
        (p a * (1 - K * t a * t b) + (1 - p a) * (1 - K * t b)) := by
  intro R K
  rw [hospitalFrequency_congr p t t₀ (G₂ := fun S => b ∈ S.erase a)
      (fun _ => (Finset.mem_erase.trans (and_iff_right hab.symm)).symm) a,
    hospitalFrequency_eq_sum_erase p t t₀ a (fun S => b ∈ S)]
  dsimp only
  have hbij (F : Finset ι → ℝ) :
      ∑ S ∈ univ.filter (fun S => b ∈ S ∧ a ∉ S), F S =
        ∑ U ∈ R.powerset, F (insert b U) := by
    symm
    refine Finset.sum_nbij' (insert b) (·.erase b) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro U hU
      have hsub := Finset.mem_powerset.mp hU
      have haU : a ∉ U := fun ha => (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub ha)).2).1 rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self b U, ?_⟩
      simp [haU, hab]
    · intro S hS
      obtain ⟨hbS, haS⟩ := (Finset.mem_filter.mp hS).2
      refine Finset.mem_powerset.mpr fun x hx => ?_
      have hxb := Finset.mem_erase.mp hx
      refine Finset.mem_erase.mpr ⟨hxb.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩⟩
      rintro rfl
      exact haS hxb.2
    · intro U hU
      have hsub := Finset.mem_powerset.mp hU
      have hbU : b ∉ U := fun hb => (Finset.mem_erase.mp (hsub hb)).1 rfl
      exact Finset.erase_insert hbU
    · intro S hS
      exact Finset.insert_erase (Finset.mem_filter.mp hS).2.1
  have hcompl (U : Finset ι) (hU : U ∈ R.powerset) :
      (insert b U)ᶜ.erase a = R \ U := by
    ext x
    simp only [R, Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff,
      Finset.mem_univ, not_or, and_true]
    tauto
  have hbNotMem (U : Finset ι) (hU : U ∈ R.powerset) : b ∉ U := fun hb =>
    (Finset.mem_erase.mp (Finset.mem_powerset.mp hU hb)).1 rfl
  let wt : Finset ι → ℝ := fun U => (∏ i ∈ U, p i) * ∏ i ∈ R \ U, (1 - p i)
  have hsum_wt : ∑ U ∈ R.powerset, wt U = 1 := sum_powerset_weight p R
  have hsum_wt_t : ∑ U ∈ R.powerset, wt U * ∏ i ∈ U, t i = ∏ i ∈ R, (p i * t i + (1 - p i)) :=
    sum_powerset_weight_mul p t R
  have hnum : ∑ S ∈ univ.filter (fun S => b ∈ S ∧ a ∉ S),
      p a * ((∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase a, (1 - p i)) * (1 - t a * (t₀ * ∏ i ∈ S, t i)) =
      p b * (p a * (1 - K * t a * t b)) := by
    rw [hbij]
    have hterm : ∑ U ∈ R.powerset,
        p a * ((∏ i ∈ insert b U, p i) * ∏ i ∈ (insert b U)ᶜ.erase a, (1 - p i)) *
          (1 - t a * (t₀ * ∏ i ∈ insert b U, t i)) =
        ∑ U ∈ R.powerset,
          (p b * p a * wt U - p b * p a * t a * t₀ * t b * (wt U * ∏ i ∈ U, t i)) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [hcompl U hU, Finset.prod_insert (hbNotMem U hU), Finset.prod_insert (hbNotMem U hU)]
      dsimp only [wt]
      ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_wt, hsum_wt_t]
    dsimp only [K]
    ring
  have hden2 : ∑ S ∈ univ.filter (fun S => b ∈ S ∧ a ∉ S),
      (1 - p a) * ((∏ i ∈ S, p i) * ∏ i ∈ Sᶜ.erase a, (1 - p i)) * (1 - t₀ * ∏ i ∈ S, t i) =
      p b * ((1 - p a) * (1 - K * t b)) := by
    rw [hbij]
    have hterm : ∑ U ∈ R.powerset,
        (1 - p a) * ((∏ i ∈ insert b U, p i) * ∏ i ∈ (insert b U)ᶜ.erase a, (1 - p i)) *
          (1 - t₀ * ∏ i ∈ insert b U, t i) =
        ∑ U ∈ R.powerset,
          (p b * (1 - p a) * wt U - p b * (1 - p a) * t₀ * t b * (wt U * ∏ i ∈ U, t i)) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [hcompl U hU, Finset.prod_insert (hbNotMem U hU), Finset.prod_insert (hbNotMem U hU)]
      dsimp only [wt]
      ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_wt, hsum_wt_t]
    dsimp only [K]
    ring
  rw [Finset.sum_add_distrib, hnum, hden2, ← mul_add, mul_div_mul_left _ _ hpb]

private theorem hospitalFrequency_notMem_eq (p t : ι → ℝ) (t₀ : ℝ) {a b : ι} (hab : a ≠ b)
    (h1pb : 1 - p b ≠ 0) :
    let R : Finset ι := (univ.erase a).erase b
    let K : ℝ := t₀ * ∏ i ∈ R, (p i * t i + (1 - p i))
    hospitalFrequency p t₀ t (fun S => b ∉ S) a =
      (p a * (1 - K * t a)) /
        (p a * (1 - K * t a) + (1 - p a) * (1 - K)) := by
  intro R K
  rw [hospitalFrequency_congr p t t₀ (G₂ := fun S => b ∉ S.erase a)
      (fun _ => (not_congr (Finset.mem_erase.trans (and_iff_right hab.symm))).symm) a,
    hospitalFrequency_eq_sum_erase p t t₀ a (fun S => b ∉ S)]
  dsimp only
  have hset : univ.filter (fun S => b ∉ S ∧ a ∉ S) = R.powerset := by
    ext S
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨hbS, haS⟩ x hx
      refine ⟨?_, ?_⟩
      · rintro rfl; exact hbS hx
      · rintro rfl; exact haS hx
    · intro hsub
      exact ⟨fun hb => (hsub hb).1 rfl, fun ha => (hsub ha).2 rfl⟩
  have hcompl (U : Finset ι) (hU : U ∈ R.powerset) :
      Uᶜ.erase a = insert b (R \ U) := by
    have hbU : b ∉ U := fun hb => (Finset.mem_erase.mp (Finset.mem_powerset.mp hU hb)).1 rfl
    ext x
    simp only [R, Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hxa, hxU⟩
      by_cases hxb : x = b
      · exact Or.inl hxb
      · exact Or.inr ⟨⟨hxb, hxa⟩, hxU⟩
    · rintro (rfl | ⟨⟨_, hxa⟩, hxU⟩)
      · exact ⟨hab.symm, hbU⟩
      · exact ⟨hxa, hxU⟩
  have hbNotSdiff (U : Finset ι) : b ∉ R \ U := fun hb =>
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1 rfl
  let wt : Finset ι → ℝ := fun U => (∏ i ∈ U, p i) * ∏ i ∈ R \ U, (1 - p i)
  have hsum_wt : ∑ U ∈ R.powerset, wt U = 1 := sum_powerset_weight p R
  have hsum_wt_t : ∑ U ∈ R.powerset, wt U * ∏ i ∈ U, t i = ∏ i ∈ R, (p i * t i + (1 - p i)) :=
    sum_powerset_weight_mul p t R
  rw [hset]
  have hnum : ∑ U ∈ R.powerset,
      p a * ((∏ i ∈ U, p i) * ∏ i ∈ Uᶜ.erase a, (1 - p i)) * (1 - t a * (t₀ * ∏ i ∈ U, t i)) =
      (1 - p b) * (p a * (1 - K * t a)) := by
    have hterm : ∑ U ∈ R.powerset,
        p a * ((∏ i ∈ U, p i) * ∏ i ∈ Uᶜ.erase a, (1 - p i)) * (1 - t a * (t₀ * ∏ i ∈ U, t i)) =
        ∑ U ∈ R.powerset,
          ((1 - p b) * p a * wt U - (1 - p b) * p a * t a * t₀ * (wt U * ∏ i ∈ U, t i)) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [hcompl U hU, Finset.prod_insert (hbNotSdiff U)]
      dsimp only [wt]
      ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_wt, hsum_wt_t]
    dsimp only [K]
    ring
  have hden2 : ∑ U ∈ R.powerset,
      (1 - p a) * ((∏ i ∈ U, p i) * ∏ i ∈ Uᶜ.erase a, (1 - p i)) * (1 - t₀ * ∏ i ∈ U, t i) =
      (1 - p b) * ((1 - p a) * (1 - K)) := by
    have hterm : ∑ U ∈ R.powerset,
        (1 - p a) * ((∏ i ∈ U, p i) * ∏ i ∈ Uᶜ.erase a, (1 - p i)) * (1 - t₀ * ∏ i ∈ U, t i) =
        ∑ U ∈ R.powerset,
          ((1 - p b) * (1 - p a) * wt U - (1 - p b) * (1 - p a) * t₀ * (wt U * ∏ i ∈ U, t i)) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [hcompl U hU, Finset.prod_insert (hbNotSdiff U)]
      dsimp only [wt]
      ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_wt, hsum_wt_t]
    dsimp only [K]
    ring
  rw [Finset.sum_add_distrib, hnum, hden2, ← mul_add, mul_div_mul_left _ _ h1pb]

private theorem hospitalFrequency_erase_singleton (p t : ι → ℝ) (t₀ : ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) {c d : ι} (hcd : c ≠ d) :
    hospitalFrequency p t₀ t (fun S => S.erase c = {d}) c =
      (p c * (1 - t c * (t₀ * t d))) /
        (p c * (1 - t c * (t₀ * t d)) + (1 - p c) * (1 - t₀ * t d)) := by
  rw [hospitalFrequency_eq_sum_erase p t t₀ c (fun S => S = {d})]
  dsimp only
  have hfilter : univ.filter (fun S : Finset ι => S = {d} ∧ c ∉ S) = {{d}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, by simp [hcd]⟩
  rw [hfilter, Finset.sum_singleton, Finset.sum_singleton, Finset.prod_singleton,
    Finset.prod_singleton]
  let w : ℝ := p d * ∏ i ∈ ({d} : Finset ι)ᶜ.erase c, (1 - p i)
  have hw_pos : 0 < w :=
    mul_pos (hp0 d) (Finset.prod_pos fun i _ => sub_pos.mpr (hp1 i))
  have hnum : p c * w * (1 - t c * (t₀ * t d)) = w * (p c * (1 - t c * (t₀ * t d))) := by ring
  have hden : p c * w * (1 - t c * (t₀ * t d)) + (1 - p c) * w * (1 - t₀ * t d) =
      w * (p c * (1 - t c * (t₀ * t d)) + (1 - p c) * (1 - t₀ * t d)) := by ring
  change (p c * w * (1 - t c * (t₀ * t d))) /
      (p c * w * (1 - t c * (t₀ * t d)) + (1 - p c) * w * (1 - t₀ * t d)) = _
  rw [hden, hnum, mul_div_mul_left _ _ hw_pos.ne']

/-- **Berkson's inequality** (Berkson 1946): under `diseaseSetProb` with independent incidences
`p i ∈ (0, 1)`, non-admission probabilities `t i ∈ [0, 1]`, and background factor `t₀ ∈ (0, 1]`,
for any two distinct diseases `a ≠ b` with `t a < 1` and `t b < 1`, the frequency of `a` among
admitted persons with `b` is strictly less than among admitted persons without `b`:
`hospitalFrequency p t₀ t (fun S => b ∈ S) a < hospitalFrequency p t₀ t (fun S => b ∉ S) a`.

Source: Berkson (1946); derived from his selection model. -/
theorem hospitalFrequency_lt (p t : ι → ℝ) (t₀ : ℝ) (hp0 : ∀ i, 0 < p i)
    (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (ht₀ : 0 < t₀)
    (ht₀' : t₀ ≤ 1) (a b : ι) (hab : a ≠ b) (ha : t a < 1) (hb : t b < 1) :
    hospitalFrequency p t₀ t (fun S => b ∈ S) a < hospitalFrequency p t₀ t (fun S => b ∉ S) a := by
  have hpb : p b ≠ 0 := (hp0 b).ne'
  have h1pb : 1 - p b ≠ 0 := (sub_pos.mpr (hp1 b)).ne'
  rw [hospitalFrequency_mem_eq p t t₀ hab hpb, hospitalFrequency_notMem_eq p t t₀ hab h1pb]
  let R : Finset ι := (univ.erase a).erase b
  let K : ℝ := t₀ * ∏ i ∈ R, (p i * t i + (1 - p i))
  have hK_pos : 0 < K := by
    refine mul_pos ht₀ (Finset.prod_pos fun i _ => ?_)
    have h1 : 0 ≤ p i * t i := mul_nonneg (hp0 i).le (ht0 i)
    have h2 : 0 < 1 - p i := sub_pos.mpr (hp1 i)
    linarith
  have hK_le : K ≤ 1 := by
    have hprod_le : ∏ i ∈ R, (p i * t i + (1 - p i)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
      · have h1 : 0 ≤ p i * t i := mul_nonneg (hp0 i).le (ht0 i)
        have h2 : 0 < 1 - p i := sub_pos.mpr (hp1 i)
        linarith
      · have hpt : p i * t i ≤ p i * 1 := mul_le_mul_of_nonneg_left (ht1 i) (hp0 i).le
        linarith
    have hprod_nn : 0 ≤ ∏ i ∈ R, (p i * t i + (1 - p i)) :=
      Finset.prod_nonneg fun i _ => by
        have h1 : 0 ≤ p i * t i := mul_nonneg (hp0 i).le (ht0 i)
        have h2 : 0 < 1 - p i := sub_pos.mpr (hp1 i)
        linarith
    calc K = t₀ * ∏ i ∈ R, (p i * t i + (1 - p i)) := rfl
      _ ≤ 1 * 1 := mul_le_mul ht₀' hprod_le hprod_nn zero_le_one
      _ = 1 := one_mul 1
  have hKta : K * t a < 1 := calc
    K * t a ≤ 1 * t a := mul_le_mul_of_nonneg_right hK_le (ht0 a)
    _ < 1 := by linarith
  have hKtb : K * t b < 1 := calc
    K * t b ≤ 1 * t b := mul_le_mul_of_nonneg_right hK_le (ht0 b)
    _ < 1 := by linarith
  have hKtab : K * t a * t b < 1 := calc
    K * t a * t b ≤ K * t a * 1 := mul_le_mul_of_nonneg_left (ht1 b) (mul_nonneg hK_pos.le (ht0 a))
    _ < 1 := by linarith
  have hd1 : 0 < p a * (1 - K * t a * t b) + (1 - p a) * (1 - K * t b) := by
    have h1 : 0 < p a * (1 - K * t a * t b) := mul_pos (hp0 a) (sub_pos.mpr hKtab)
    have h2 : 0 < (1 - p a) * (1 - K * t b) := mul_pos (sub_pos.mpr (hp1 a)) (sub_pos.mpr hKtb)
    linarith
  have hd2 : 0 < p a * (1 - K * t a) + (1 - p a) * (1 - K) := by
    have h1 : 0 < p a * (1 - K * t a) := mul_pos (hp0 a) (sub_pos.mpr hKta)
    have h2 : 0 ≤ (1 - p a) * (1 - K) := mul_nonneg (sub_pos.mpr (hp1 a)).le (sub_nonneg.mpr hK_le)
    linarith
  change (p a * (1 - K * t a * t b)) / (p a * (1 - K * t a * t b) + (1 - p a) * (1 - K * t b)) <
    (p a * (1 - K * t a)) / (p a * (1 - K * t a) + (1 - p a) * (1 - K))
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff_pos : 0 < p a * (1 - p a) * K * (1 - t a) * (1 - t b) :=
    mul_pos (mul_pos (mul_pos (mul_pos (hp0 a) (sub_pos.mpr (hp1 a))) hK_pos) (sub_pos.mpr ha))
      (sub_pos.mpr hb)
  have hid :
      p a * (1 - K * t a) * (p a * (1 - K * t a * t b) + (1 - p a) * (1 - K * t b)) -
        p a * (1 - K * t a * t b) * (p a * (1 - K * t a) + (1 - p a) * (1 - K)) =
      p a * (1 - p a) * K * (1 - t a) * (1 - t b) := by
    ring
  linarith

/-- **The spurious difference can have either sign** (Berkson 1946, Tables 5, 7, and 9): for three
diseases (`Fin 3`) with incidences `p = ![0.03, 0.01, 0.1]` and `t₀ = 1`, the admitted frequency
of disease `0` in `{S | 1 ∈ S}` is strictly less than in `{S | 2 ∈ S ∧ 1 ∉ S}` when
`t = ![0.95, 0.95, 0.95]` (Table 7), and strictly greater when `t = ![0.85, 0.95, 0.80]`
(Table 9).

Source: Berkson (1946), Tables 5, 7 and 9. -/
theorem hospitalFrequency_tables :
    hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 1 ∈ S) 0 <
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 ∧
      hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 <
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 1 ∈ S) 0 := by
  have hpred : ∀ S : Finset (Fin 3), ((2 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S) ↔ S.erase 0 = {2} := by
    intro S
    constructor
    · rintro ⟨h2, h1⟩
      ext x
      fin_cases x <;> simp [h1, h2]
    · intro heq
      have h2 : (2 : Fin 3) ∈ S.erase 0 := by rw [heq]; simp
      have h1 : (1 : Fin 3) ∉ S.erase 0 := by rw [heq]; simp
      exact ⟨(Finset.mem_erase.mp h2).2, fun h1S => h1 (Finset.mem_erase.mpr ⟨by decide, h1S⟩)⟩
  have hR : ((univ : Finset (Fin 3)).erase 0).erase 1 = {2} := by decide
  have hp0 : ∀ i : Fin 3, 0 < (![0.03, 0.01, 0.1] : Fin 3 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hp1 : ∀ i : Fin 3, (![0.03, 0.01, 0.1] : Fin 3 → ℝ) i < 1 := fun i => by
    fin_cases i <;> norm_num
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  constructor
  · rw [hospitalFrequency_congr _ _ _ hpred 0,
      hospitalFrequency_mem_eq ![0.03, 0.01, 0.1] ![0.95, 0.95, 0.95] 1 h01 (by norm_num),
      hospitalFrequency_erase_singleton ![0.03, 0.01, 0.1] ![0.95, 0.95, 0.95] 1 hp0 hp1 h02]
    rw [hR, Finset.prod_singleton]
    norm_num
  · rw [hospitalFrequency_congr _ _ _ hpred 0,
      hospitalFrequency_erase_singleton ![0.03, 0.01, 0.1] ![0.85, 0.95, 0.80] 1 hp0 hp1 h02,
      hospitalFrequency_mem_eq ![0.03, 0.01, 0.1] ![0.85, 0.95, 0.80] 1 h01 (by norm_num)]
    rw [hR, Finset.prod_singleton]
    norm_num

/-- **Single-disease groups with equal selective rates are compared validly** (Berkson 1946):
under `diseaseSetProb` with incidences `p i ∈ (0, 1)`, non-admission probabilities `t i ∈ [0, 1]`,
and `t₀ ∈ (0, 1]`, if `c`, `d`, `r` are pairwise distinct with `t d = t r` and both groups
`{S | S.erase c = {d}}` and `{S | S.erase c = {r}}` have positive admitted mass, then
`hospitalFrequency p t₀ t (fun S => S.erase c = {d}) c =
hospitalFrequency p t₀ t (fun S => S.erase c = {r}) c`.

Source: Berkson (1946), comment on valid comparisons. -/
theorem hospitalFrequency_eq_of_equal_rates (p t : ι → ℝ) (t₀ : ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1) (c d r : ι) (hcd : c ≠ d) (hcr : c ≠ r) (hdr : d ≠ r)
    (heq : t d = t r)
    (hposd : 0 < ∑ S ∈ Finset.univ.filter (fun S => S.erase c = {d}), hospitalMass p t₀ t S)
    (hposr : 0 < ∑ S ∈ Finset.univ.filter (fun S => S.erase c = {r}), hospitalMass p t₀ t S) :
    hospitalFrequency p t₀ t (fun S => S.erase c = {d}) c =
      hospitalFrequency p t₀ t (fun S => S.erase c = {r}) c := by
  have _modelBounds :
      (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ d ≠ r ∧
        0 < ∑ S ∈ Finset.univ.filter (fun S => S.erase c = {d}), hospitalMass p t₀ t S ∧
        0 < ∑ S ∈ Finset.univ.filter (fun S => S.erase c = {r}), hospitalMass p t₀ t S :=
    ⟨fun i => ⟨ht0 i, ht1 i⟩, ht₀, ht₀', hdr, hposd, hposr⟩
  rw [hospitalFrequency_erase_singleton p t t₀ hp0 hp1 hcd,
    hospitalFrequency_erase_singleton p t t₀ hp0 hp1 hcr, heq]

end Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
