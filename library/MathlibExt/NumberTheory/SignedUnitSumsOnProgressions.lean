/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Vanishing signed unit fraction sums (Erdős Problem 318)

Erdős Problem 318: let `A ⊆ ℕ` be an infinite arithmetic progression and `f : A → {-1, 1}`
non-constant. Must some finite nonempty `S ⊂ A` have `∑_{n ∈ S} f(n)/n = 0`? What if `A` is any set
of positive density? What if `A` is the set of squares other than `1`?
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.SignedUnitFractionZeroSumErdosProblem318PositiveDensitySetsHaveSignedZeroSumsRefuted

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.UpperDensityUnitSumErdosProblem298

/-!
# Vanishing signed unit sums in arithmetic progressions

In the absence of a zero sum, the multipliers that change the sign of a given term
have upper density zero by the unit-sum theorem. Two terms with different signs
would give two such exceptional sets covering a progression of common multiples.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SignedUnitFractionZeroSumErdosProblem318Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #318, https://www.erdosproblems.com/318 (status SOLVED
(LEAN)). UnsolvedMath record UM-00002044 (`EP-318`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

One target per question, for the property `P₁` of a set `A` of positive integers. Arithmetic
progressions are `{a + k d}` with `a, d ≥ 1`. Positive density is read as natural density `δ > 0`,
the stronger hypothesis, so the refutation of the second question is the stronger statement.
Compared with the formal-conjectures statement `ErdosProblems/318.lean` (equivalent to
`erdos_318.variants.infinite_AP`, `erdos_318.parts.i` and `erdos_318.parts.ii`; no code imported).
-/

open Filter Topology

/-- Erdős Problem 318, first question: every infinite arithmetic progression
`{a + k d : k ∈ ℕ}` of positive integers has property `P₁`. -/
def arithmeticProgressionsHaveSignedZeroSums : Prop :=
  ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → HasSignedZeroSums {n | ∃ k : ℕ, n = a + k * d}

open UpperDensityUnitSumErdosProblem298Wanted

-- A multiplier is bad for x when its multiple is in the progression with the other sign.
private def bad (A : Set ℕ) (f : ℕ → ℤ) (x : ℕ) : Set ℕ :=
  {r | 0 < r ∧ x * r ∈ A ∧ f (x * r) ≠ f x}

private theorem sparse {A : Set ℕ} {f : ℕ → ℤ} (hf : ∀ i ∈ A, f i = 1 ∨ f i = -1)
    (hno : ¬ ∃ S : Finset ℕ, S.Nonempty ∧ (S : Set ℕ) ⊆ A ∧ ∑ i ∈ S, (f i : ℚ) / i = 0)
    {x : ℕ} (hx : 0 < x) (hA : x ∈ A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((bad A f x ∩ Set.Icc 1 N).ncard : ℝ) < δ * N := by
  by_contra h
  obtain ⟨S, hS, hsum⟩ := positiveUpperDensityHasUnitSum_holds (bad A f x)
    (fun ht ↦ (lt_irrefl 0) ht.1) ⟨δ, hδ, (not_eventually.mp h).mono fun _ hn ↦ le_of_not_gt hn⟩
  have hsign (r : ℕ) (hr : r ∈ S) : f (x * r) = -f x := by
    obtain ⟨_, hm, hne⟩ := hS hr
    have := hf _ hm
    have := hf x hA
    omega
  have hnot : x ∉ S.image (x * ·) := by
    intro ht
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp ht
    exact (hS hr).2.2 (congrArg f he)
  apply hno
  refine ⟨insert x (S.image (x * ·)), Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | ht
    · exact hA
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    exact (hS hr).2.1
  · rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hx he)]
    have term (r : ℕ) (hr : r ∈ S) :
        (f (x * r) : ℚ) / (x * r : ℕ) = -((f x : ℚ) / x) * (1 / r) := by
      rw [hsign r hr, Int.cast_neg, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [Finset.sum_congr rfl term, ← Finset.mul_sum, hsum, mul_one, add_neg_cancel]

-- A positive common multiple of a and n still in a + dℕ. Solve for a multiplier
-- of n after dividing the two moduli by gcd(a,d).
private theorem common_term {a d n : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hn : ∃ k : ℕ, n = a + k * d) :
    ∃ b : ℕ, a ∣ b ∧ n ∣ b ∧ ∃ j : ℕ, b = a + j * d := by
  obtain ⟨k, hk⟩ := hn
  let g := a.gcd d
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hgn : g ∣ n := by rw [hk]; exact dvd_add hga (dvd_mul_of_dvd_right hgd _)
  have hc : (a / g).Coprime (d / g) := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d ha)
  obtain ⟨t, ht, hu⟩ := Nat.chineseRemainder hc 0 1
  let r := t + a * d
  have hr : 1 ≤ r := (Nat.mul_pos ha hd).trans_le (Nat.le_add_left _ _)
  have hdiv : a / g ∣ r := dvd_add (Nat.modEq_zero_iff_dvd.mp ht)
    (dvd_mul_of_dvd_left (Nat.div_dvd_of_dvd hga) _)
  have he : r ≡ 1 [MOD d / g] := by
    have hz : d / g ∣ a * d := dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hgd) _
    simpa only [Nat.add_zero] using hu.add (Nat.modEq_zero_iff_dvd.mpr hz)
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_exists_eq_add hr).mp he.symm
  obtain ⟨q, hq⟩ := hgn
  refine ⟨n * r, ?_, dvd_mul_right _ _, k + q * s, ?_⟩
  · have hv := Nat.mul_dvd_mul (show g ∣ n from ⟨q, hq⟩) hdiv
    rwa [Nat.mul_div_cancel' hga] at hv
  · calc
      n * r = n + n * (d / g) * s := by rw [hs]; ring
      _ = n + q * s * d := by
        rw [hq, show g * q * (d / g) = q * d by
          rw [mul_comm g q, mul_assoc, Nat.mul_div_cancel' hgd]]
        ring
      _ = a + (k + q * s) * d := by rw [hk]; ring

-- Count the bad multiples themselves. Multiplying by x cannot increase the count
-- below a cutoff, since any contributing multiplier was already below that cutoff.
private def exceptions (A : Set ℕ) (f : ℕ → ℤ) (x N : ℕ) : Set ℕ :=
  (x * ·) '' (bad A f x ∩ Set.Icc 1 N)

private theorem mem_exceptions {A : Set ℕ} {f : ℕ → ℤ} {x N y : ℕ}
    (hy : 0 < y) (hle : y ≤ N) (hm : y ∈ A) (hd : x ∣ y) (hne : f y ≠ f x) :
    y ∈ exceptions A f x N := by
  obtain ⟨r, hr⟩ := hd
  have hpos : 0 < r := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hr; omega
  have hrle := Nat.le_of_dvd hy (show r ∣ y from ⟨x, hr.trans (mul_comm _ _)⟩)
  refine ⟨r, ⟨⟨hpos, ?_, ?_⟩, hpos, hrle.trans hle⟩, hr.symm⟩ <;> rwa [← hr]

private theorem sign_agreement {A : Set ℕ} {f : ℕ → ℤ} (hf : ∀ i ∈ A, f i = 1 ∨ f i = -1)
    (hno : ¬ ∃ S : Finset ℕ, S.Nonempty ∧ (S : Set ℕ) ⊆ A ∧ ∑ i ∈ S, (f i : ℚ) / i = 0)
    {a n b d : ℕ} (ha : 0 < a) (hn : 0 < n) (haA : a ∈ A) (hnA : n ∈ A)
    (hb : 0 < b) (hd : 0 < d) (hab : a ∣ b) (hnb : n ∣ b)
    (hmem : ∀ i, b + i * (b * d) ∈ A) : f a = f n := by
  by_contra hne
  let L := b + b * d
  have hL : 0 < L := Nat.add_pos_left hb _
  let δ : ℝ := 1 / (2 * L : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((sparse hf hno ha haA hδ).and (sparse hf hno hn hnA hδ))
  let N := M + 1
  let T := N * L
  have ht : M ≤ T := (Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ hL)
  obtain ⟨h₁, h₂⟩ := hM T ht
  let u (i : ℕ) := b + i * (b * d)
  have hu : StrictMono u := fun _ _ h ↦ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h
    (Nat.mul_pos hb hd)) b
  have hfin (x : ℕ) : (bad A f x ∩ Set.Icc 1 T).Finite :=
    (Set.finite_Icc 1 T).subset Set.inter_subset_right
  have he (x : ℕ) : (exceptions A f x T).Finite := (hfin x).image _
  have cover : u '' Set.Icc 1 N ⊆ exceptions A f a T ∪ exceptions A f n T := by
    rintro _ ⟨i, hi, rfl⟩
    have hpos : 0 < u i := Nat.add_pos_left hb _
    have hle : u i ≤ T := by
      unfold T L u
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
        (Nat.mul_le_mul_right _ hi.2)
    have hdiv : b ∣ u i := dvd_add dvd_rfl (dvd_mul_of_dvd_right (dvd_mul_right b d) i)
    by_cases h : f (u i) = f a
    · exact Or.inr (mem_exceptions hpos hle (hmem i) (hnb.trans hdiv) (h.symm ▸ hne))
    · exact Or.inl (mem_exceptions hpos hle (hmem i) (hab.trans hdiv) h)
  have hc := (Set.ncard_le_ncard cover ((he a).union (he n))).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ hu.injective, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hcount : N ≤ (bad A f a ∩ Set.Icc 1 T).ncard + (bad A f n ∩ Set.Icc 1 T).ncard :=
    hc.trans (Nat.add_le_add (Set.ncard_image_le (hfin a)) (Set.ncard_image_le (hfin n)))
  have hscale : δ * T + δ * T = (N : ℝ) := by
    unfold δ T
    rw [Nat.cast_mul]
    have hp : (L : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hl := add_lt_add h₁ h₂
  rw [hscale] at hl
  exact (not_lt_of_ge hcount) (by exact_mod_cast hl)

/--
Resolved true: Sattler proved that every infinite arithmetic progression has property `P₁` (Erdős
and Straus had the case `A = ℕ`, Sattler the odd numbers). erdosproblems.com/318 lists the problem
as solved. Source: T. F. Bloom, Erdős Problems, Problem #318, https://www.erdosproblems.com/318
(status SOLVED (LEAN)); resolution: R. Sattler, On Erdős property P1 for the arithmetical sequence,
Nederl. Akad. Wetensch. Indag. Math. (1982), 347-352 (first question); R. Sattler, On Erdős property
P1 for the sequence of squarefree numbers, Nederl. Akad. Wetensch. Indag. Math. (1982), 341-346,
crediting Erdős (second question); D. Larsen, Erdős problem 318 (2026),
github.com/Larsen-Daniel/Erdos-318/blob/main/318.pdf (third question), erdosproblems.com/318:
Sattler proved every arithmetic progression has the property; it fails for any A containing exactly
one even number; Larsen proved it for the squares other than 1, https://www.erdosproblems.com/318.
-/
public theorem arithmeticProgressionsHaveSignedZeroSums_holds :
    arithmeticProgressionsHaveSignedZeroSums := by
  intro a d ha hd f hf hdiff
  obtain ⟨m, hm, n, hn, hne⟩ := hdiff
  by_contra hno
  have same (t : ℕ) (ht : ∃ k : ℕ, t = a + k * d) : f a = f t := by
    obtain ⟨b, hab, htb, j, hj⟩ := common_term ha hd ht
    have htpos : 0 < t := by obtain ⟨k, hk⟩ := ht; omega
    have hb : 0 < b := by omega
    refine sign_agreement hf hno ha htpos ⟨0, by simp⟩ ht hb hd hab htb ?_
    intro i
    exact ⟨j + i * b, by rw [hj]; ring⟩
  exact hne ((same m hm).symm.trans (same n hn))

end MathlibExt.NumberTheory.SignedUnitFractionZeroSumErdosProblem318Wanted
