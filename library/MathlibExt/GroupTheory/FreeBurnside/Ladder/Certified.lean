/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.WinnerChoice
import Mathlib.Tactic

/-!
# Certified sides on ladders

The sites after site `j` of a ladder split at any later site (`rights_split`). So the certified
sides of the next site do not depend on what follows a site that ignores its right neighbour, or a
periodic block of `2 p + 1` sites (`certified_rights_cut`, `certified_rights_periodic`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

namespace Ladder

variable {Λ Λ' : Ladder}

/- The measures of the sites `j + 1, …, k`. -/
noncomputable def between (Λ : Ladder) (j k : ℕ) : List Site :=
  (List.range' (j + 1) (k - j)).map fun i => (Λ.site i).toSite

/- The sites behind `j` are those up to `k` and those behind `k`. -/
theorem rights_split {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Λ.t) :
    Λ.rights j = Λ.between j k ++ Λ.rights k := by
  rw [rights, rights, between, ← List.map_append]
  congr 1
  have h := List.range'_append_1 (s := j + 1) (m := k - j) (n := Λ.t - k)
  rw [show j + 1 + (k - j) = k + 1 by omega, show k - j + (Λ.t - k) = Λ.t - j by omega] at h
  exact h.symm

/- The first site behind `j` is site `j + 1`. -/
theorem rights_cons {j : ℕ} (hj : j < Λ.t) :
    Λ.rights j = (Λ.site (j + 1)).toSite :: Λ.rights (j + 1) := by
  rw [rights, rights, show Λ.t - j = (Λ.t - (j + 1)) + 1 by omega, List.range'_succ, List.map_cons]

/- There are `k - j` sites behind `j` and up to `k`. -/
theorem between_length (j k : ℕ) : (Λ.between j k).length = k - j := by
  simp [between]

/- The `i`-th site behind `j`. -/
theorem between_getElem? {j k i : ℕ} (hi : i < k - j) :
    (Λ.between j k)[i]? = some (Λ.site (j + 1 + i)).toSite := by
  simp [between, hi]

private theorem between_congr {j k : ℕ} (h : ∀ i, j < i → i ≤ k → Λ.site i = Λ'.site i) :
    Λ.between j k = Λ'.between j k := by
  unfold between
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range'_1] at hi
  rw [h i (by omega) (by omega)]

/- The sites of a good ladder satisfy the conditions of the chain lemmas. -/
private theorem Good.siteOK (G : Λ.Good D n r) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ Λ.t) :
    SiteOK (2 * τ + 1) (n + 2 * τ) (Λ.site j).toSite := by
  have := (G.bounds j hj1 hj).siteOK (by positivity)
  simpa using this

/- The sites behind `j` of a good ladder satisfy the bounds of the chain lemmas. -/
theorem Good.rights_siteOK (G : Λ.Good D n r) (j : ℕ) :
    ∀ q ∈ Λ.rights j, SiteOK (2 * τ + 1) (n + 2 * τ) q := by
  intro q hq
  simp only [rights, List.mem_map, List.mem_range'_1] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  exact G.siteOK (by omega) (by omega)

variable {lam₁ lam₂ : ℚ}

/- **A site that ignores its right neighbour cuts the chains.** -/
theorem certified_rights_cut (h : ThresholdOK (2 * τ + 1) (n + 2 * τ) lam₁ lam₂)
    (G : Λ.Good D n r) (G' : Λ'.Good D n r) {j k : ℕ} (hjk : j < k) (hk : k ≤ Λ.t)
    (hk' : k ≤ Λ'.t) (hsame : ∀ i, j < i → i ≤ k → Λ.site i = Λ'.site i)
    (hfree : RightFree (Λ.site k).toSite) (s : Bool) :
    Certified lam₁ lam₂ (Λ.rights j) s ↔ Certified lam₁ lam₂ (Λ'.rights j) s := by
  rw [rights_split (k := k - 1) (by omega) (by omega), rights_cons (j := k - 1) (by omega),
    rights_split (Λ := Λ') (k := k - 1) (by omega) (by omega),
    rights_cons (Λ := Λ') (j := k - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ k),
    between_congr (Λ' := Λ') fun i h1 h2 => hsame i h1 (by omega), hsame k hjk le_rfl]
  rw [hsame k hjk le_rfl] at hfree
  exact certified_cut h hfree _ (G.rights_siteOK k) (G'.rights_siteOK k) s

/- **A periodic block of `2 p + 1` sites cuts the chains.** -/
theorem certified_rights_periodic (h : ThresholdOK (2 * τ + 1) (n + 2 * τ) lam₁ lam₂)
    (G : Λ.Good D n r) (G' : Λ'.Good D n r) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Λ.t)
    (hk' : k ≤ Λ'.t) (hsame : ∀ i, j < i → i ≤ k → Λ.site i = Λ'.site i) {c p N : ℕ}
    (hp : 0 < p) (hN : 2 * p + 1 ≤ N) (hc : c + N ≤ k - j)
    (hper : ∀ i, c ≤ i → i + p < c + N → Λ.site (j + 1 + i) = Λ.site (j + 1 + i + p)) (s : Bool) :
    Certified lam₁ lam₂ (Λ.rights j) s ↔ Certified lam₁ lam₂ (Λ'.rights j) s := by
  rw [rights_split hjk hk, rights_split (Λ := Λ') hjk hk', ← between_congr hsame]
  have hall : ∀ {Θ : Ladder}, Θ.Good D n r → k ≤ Θ.t →
      ∀ q ∈ Λ.between j k ++ Θ.rights k, SiteOK (2 * τ + 1) (n + 2 * τ) q := by
    intro Θ GΘ hkΘ q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [between, List.mem_map, List.mem_range'_1] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      exact G.siteOK (by omega) (by omega)
    · exact GΘ.rights_siteOK k q hq
  refine exists_congr fun l => avail_append_iff h (hall G hk) (hall G' hk') hp hN
    (by rw [between_length]; exact hc) (fun i h1 h2 => ?_) 1 l s
  rw [between_getElem? (by omega), between_getElem? (by omega),
    show j + 1 + (i + p) = j + 1 + i + p by omega, hper i h1 h2]

/- The mirrored measures of the sites `k - 1, …, j + 1`, the nearest to `k` first. -/
noncomputable def betweenL (Λ : Ladder) (j k : ℕ) : List Site :=
  ((List.range' (j + 1) (k - 1 - j)).map fun i => (Λ.site i).toSite.mirror).reverse

/- The sites before `k`, from right to left, are those behind `j` and those up to `j`. -/
theorem lefts_split {j k : ℕ} (hjk : j < k) :
    Λ.lefts k = Λ.betweenL j k ++ Λ.lefts (j + 1) := by
  rw [lefts, lefts, betweenL, ← List.reverse_append, ← List.map_append]
  congr 2
  have h := List.range'_append_1 (s := 1) (m := j + 1 - 1) (n := k - 1 - j)
  rw [show 1 + (j + 1 - 1) = j + 1 by omega, show j + 1 - 1 + (k - 1 - j) = k - 1 by omega] at h
  exact h.symm

/- The first site before `k + 1` is site `k`. -/
theorem lefts_cons {k : ℕ} (hk1 : 1 ≤ k) :
    Λ.lefts (k + 1) = (Λ.site k).toSite.mirror :: Λ.lefts k := by
  rw [lefts, lefts, show k + 1 - 1 = (k - 1) + 1 by omega, List.range'_1_concat,
    List.map_append, List.reverse_append]
  simp [show 1 + (k - 1) = k by omega]

/- The sites before `j` of a good ladder satisfy the bounds of the chain lemmas. -/
theorem Good.lefts_siteOK (G : Λ.Good D n r) {j : ℕ} (hj : j ≤ Λ.t + 1) :
    ∀ q ∈ Λ.lefts j, SiteOK (2 * τ + 1) (n + 2 * τ) q := by
  intro q hq
  simp only [lefts, List.mem_reverse, List.mem_map, List.mem_range'_1] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  have h := G.siteOK (j := i) (by omega) (by omega)
  exact ⟨fun l l' s r => h.right r s l l', fun l s r r' => h.left r r' s l,
    fun l r => h.sum r l⟩

/- There are `k - 1 - j` sites behind `j` and before `k`. -/
theorem betweenL_length (j k : ℕ) : (Λ.betweenL j k).length = k - 1 - j := by
  simp [betweenL]

/- The `i`-th site before `k`, counted from the right. -/
theorem betweenL_getElem? {j k i : ℕ} (hi : i < k - 1 - j) :
    (Λ.betweenL j k)[i]? = some (Λ.site (k - 1 - i)).toSite.mirror := by
  rw [betweenL, List.getElem?_reverse (by simpa using hi)]
  simp only [List.length_map, List.length_range']
  rw [List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Option.map_some]
  rw [show j + 1 + 1 * (k - 1 - j - 1 - i) = k - 1 - i by omega]

/- The sites between two cuts are the same list after an index shift. -/
theorem between_shift {j j' m : ℕ}
    (h : ∀ i, 0 < i → i ≤ m → Λ.site (j + i) = Λ'.site (j' + i)) :
    Λ.between j (j + m) = Λ'.between j' (j' + m) := by
  unfold between
  rw [show j + m - j = m by omega, show j' + m - j' = m by omega]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range']
  simp only [List.length_map, List.length_range'] at h1
  rw [show j + 1 + 1 * i = j + (i + 1) by omega, show j' + 1 + 1 * i = j' + (i + 1) by omega,
    h (i + 1) (by omega) (by omega)]

/- **A site that ignores its right neighbour cuts the chains**, with an index shift. -/
theorem certified_rights_cut' (h : ThresholdOK (2 * τ + 1) (n + 2 * τ) lam₁ lam₂)
    (G : Λ.Good D n r) (G' : Λ'.Good D n r) {j j' m : ℕ} (hm : 0 < m) (hk : j + m ≤ Λ.t)
    (hk' : j' + m ≤ Λ'.t) (hsame : ∀ i, 0 < i → i ≤ m → Λ.site (j + i) = Λ'.site (j' + i))
    (hfree : RightFree (Λ.site (j + m)).toSite) (s : Bool) :
    Certified lam₁ lam₂ (Λ.rights j) s ↔ Certified lam₁ lam₂ (Λ'.rights j') s := by
  have e1 := rights_split (Λ := Λ) (j := j) (k := j + (m - 1)) (by omega) (by omega)
  have e2 := rights_split (Λ := Λ') (j := j') (k := j' + (m - 1)) (by omega) (by omega)
  have e3 := rights_cons (Λ := Λ) (j := j + (m - 1)) (by omega)
  have e4 := rights_cons (Λ := Λ') (j := j' + (m - 1)) (by omega)
  rw [show j + (m - 1) + 1 = j + m by omega] at e3
  rw [show j' + (m - 1) + 1 = j' + m by omega] at e4
  rw [e1, e2, e3, e4, between_shift (Λ' := Λ') (j' := j') fun i h1 h2 => hsame i h1 (by omega),
    hsame m hm le_rfl]
  rw [hsame m hm le_rfl] at hfree
  exact certified_cut h hfree _ (G.rights_siteOK _) (G'.rights_siteOK _) s

/- **A periodic block of `2 p + 1` sites cuts the chains**, with an index shift. -/
theorem certified_rights_periodic' (h : ThresholdOK (2 * τ + 1) (n + 2 * τ) lam₁ lam₂)
    (G : Λ.Good D n r) (G' : Λ'.Good D n r) {j j' m : ℕ} (hk : j + m ≤ Λ.t)
    (hk' : j' + m ≤ Λ'.t) (hsame : ∀ i, 0 < i → i ≤ m → Λ.site (j + i) = Λ'.site (j' + i))
    {c p N : ℕ} (hp : 0 < p) (hN : 2 * p + 1 ≤ N) (hc : c + N ≤ m)
    (hper : ∀ i, c ≤ i → i + p < c + N → Λ.site (j + 1 + i) = Λ.site (j + 1 + i + p))
    (s : Bool) :
    Certified lam₁ lam₂ (Λ.rights j) s ↔ Certified lam₁ lam₂ (Λ'.rights j') s := by
  rw [rights_split (k := j + m) (by omega) hk, rights_split (Λ := Λ') (k := j' + m) (by omega) hk',
    ← between_shift (Λ := Λ) (j := j) hsame]
  have hall : ∀ {Θ : Ladder} {k : ℕ}, Θ.Good D n r →
      ∀ q ∈ Λ.between j (j + m) ++ Θ.rights k, SiteOK (2 * τ + 1) (n + 2 * τ) q := by
    intro Θ k GΘ q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [between, List.mem_map, List.mem_range'_1] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      exact G.siteOK (by omega) (by omega)
    · exact GΘ.rights_siteOK k q hq
  refine exists_congr fun l => avail_append_iff h (hall G) (hall G') (c := c) hp hN
    (by rw [between_length]; omega) (fun i h1 h2 => ?_) 1 l s
  rw [between_getElem? (by omega), between_getElem? (by omega),
    show j + 1 + (i + p) = j + 1 + i + p by omega, hper i h1 h2]

/- Equal sites at shifted places give equal lists of sites between. -/
theorem betweenL_shift {j j' m : ℕ}
    (h : ∀ i, 0 < i → i ≤ m → Λ.site (j + i) = Λ'.site (j' + i)) :
    Λ.betweenL j (j + m + 1) = Λ'.betweenL j' (j' + m + 1) := by
  unfold betweenL
  rw [show j + m + 1 - 1 - j = m by omega, show j' + m + 1 - 1 - j' = m by omega]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range']
  simp only [List.length_map, List.length_range'] at h1
  rw [show j + 1 + 1 * i = j + (i + 1) by omega, show j' + 1 + 1 * i = j' + (i + 1) by omega,
    h (i + 1) (by omega) (by omega)]

/- **A site that ignores its left neighbour cuts the chains from the left**, with an index
shift. -/
theorem certified_lefts_cut' (h : ThresholdOK (2 * τ + 1) (n + 2 * τ) lam₁ lam₂)
    (G : Λ.Good D n r) (G' : Λ'.Good D n r) {j j' m : ℕ} (hj1 : 1 ≤ j) (hj1' : 1 ≤ j')
    (hk : j + m + 1 ≤ Λ.t + 1) (hk' : j' + m + 1 ≤ Λ'.t + 1)
    (hsame : ∀ i, i ≤ m → Λ.site (j + i) = Λ'.site (j' + i))
    (hfree : RightFree (Λ.site j).toSite.mirror) (s : Bool) :
    Certified lam₁ lam₂ (Λ.lefts (j + m + 1)) s ↔
      Certified lam₁ lam₂ (Λ'.lefts (j' + m + 1)) s := by
  rw [lefts_split (j := j) (by omega), lefts_cons hj1,
    lefts_split (Λ := Λ') (j := j') (by omega), lefts_cons (Λ := Λ') hj1',
    betweenL_shift (Λ' := Λ') (j' := j') fun i h1 h2 => hsame i h2]
  have h0 := hsame 0 (Nat.zero_le _)
  simp only [Nat.add_zero] at h0
  rw [h0] at hfree ⊢
  exact certified_cut h hfree _ (G.lefts_siteOK (by omega)) (G'.lefts_siteOK (by omega)) s

/- **A periodic block of `2 p + 1` sites cuts the chains from the left**, with an index shift. -/
theorem certified_lefts_periodic' (h : ThresholdOK (2 * τ + 1) (n + 2 * τ) lam₁ lam₂)
    (G : Λ.Good D n r) (G' : Λ'.Good D n r) {j j' m : ℕ} (hk : j + m + 1 ≤ Λ.t + 1)
    (hk' : j' + m + 1 ≤ Λ'.t + 1) (hsame : ∀ i, 0 < i → i ≤ m → Λ.site (j + i) = Λ'.site (j' + i))
    {c p N : ℕ} (hp : 0 < p) (hN : 2 * p + 1 ≤ N) (hc : c + N ≤ m)
    (hper : ∀ i, c ≤ i → i + p < c + N → Λ.site (j + m - i) = Λ.site (j + m - (i + p)))
    (s : Bool) :
    Certified lam₁ lam₂ (Λ.lefts (j + m + 1)) s ↔
      Certified lam₁ lam₂ (Λ'.lefts (j' + m + 1)) s := by
  rw [lefts_split (j := j) (by omega), lefts_split (Λ := Λ') (j := j') (by omega),
    ← betweenL_shift (Λ := Λ) (j := j) hsame]
  have hall : ∀ {Θ : Ladder} {k : ℕ}, Θ.Good D n r → k ≤ Θ.t + 1 →
      ∀ q ∈ Λ.betweenL j (j + m + 1) ++ Θ.lefts k, SiteOK (2 * τ + 1) (n + 2 * τ) q := by
    intro Θ k GΘ hkΘ q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [betweenL, List.mem_reverse, List.mem_map, List.mem_range'_1] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      have h1 := G.siteOK (j := i) (by omega) (by omega)
      exact ⟨fun l l' s r => h1.right r s l l', fun l s r r' => h1.left r r' s l,
        fun l r => h1.sum r l⟩
    · exact GΘ.lefts_siteOK hkΘ q hq
  refine exists_congr fun l => avail_append_iff h (hall G (by omega)) (hall G' (by omega))
    (c := c) hp hN (by rw [betweenL_length]; omega) (fun i h1 h2 => ?_) 1 l s
  rw [betweenL_getElem? (by omega), betweenL_getElem? (by omega),
    show j + m + 1 - 1 - i = j + m - i by omega,
    show j + m + 1 - 1 - (i + p) = j + m - (i + p) by omega, hper i h1 h2]

end Ladder

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
