/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.AroundPower
public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Marker
public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Triangle
import Mathlib.Tactic

/-!
# Turns at the seam of a product

The product of two semicanonical words of rank `r` can contain a very long fractional power of rank
`r` across the seam. Turning it, again and again, gives a semicanonical word that keeps a prefix of
the first factor and a suffix of the second one (Atkarskaya, Rips and Tent, arXiv:2303.15997v5,
Lemma 4.70). `turn_general` describes all turns of measure between `2 τ` and `n + τ` in one
statement.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n : ℕ}

private theorem suffix_wpow (b : Word) {k l : ℕ} (h : k ≤ l) : wpow b k <:+ wpow b l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [wpow_add]; exact List.suffix_append _ _

/- **Turns of measure between `2 τ` and `n + τ`** (their Lemma 4.25, types 2, 3 and 4 together):
turning the occurrence `a ^ k a₁` in `L a ^ k a₁ R` gives `L' P v E S` with a prefix `L'` of `L`, a
suffix `S` of `a ^ k a₁ R` with at most `2 τ + 1` periods of `a` before `R`, parts `P` and `E` of
sides of canonical triangles of rank `r - 1`, and a fractional power `v` of `a⁻¹` that is not longer
than the complement. Moreover, unless `P v` is empty, only a thin word `D₁` is lost at the end of
`L`; and if `v` is not empty, `S` is `R` with a part of `a₁` before it, or `R` without a
prolongation `θ` of the occurrence and a thin word. -/
private theorem turn_general (hb : D.Base) {r : ℕ} (hr : 2 ≤ r)
    (hih : ∀ j, 1 ≤ j → j ≤ r - 1 → D.IH n j)
    (hdisj : ∀ j < r, Disjoint (D.Root j) (D.Root r)) (hprim : ∀ a ∈ D.Root r, Primitive a)
    (hinv : ∀ a ∈ D.Root r, FreeGroup.invRev a ∈ D.Root r) {a a₁ a₂ L R : Word} {k : ℕ}
    (ha : a ∈ D.Root r) (ha12 : a = a₁ ++ a₂) (hk : 2 * τ ≤ k) (hkn : k ≤ n + τ)
    (hA : L ++ (wpow a k ++ a₁) ++ R ∈ D.Can (r - 1))
    (hmaxL : ∀ x ∈ a.getLast?, ∀ y ∈ L.getLast?, x ≠ y) :
    ∃ L' P v E S, D.Thin (r - 1) P ∧ D.Thin (r - 1) E ∧ L' <+: L ∧
      (∃ m, v <:+: wpow (FreeGroup.invRev a) m) ∧
      (v ≠ [] → v.length + k * a.length ≤ n * a.length) ∧ S <:+ wpow a k ++ a₁ ++ R ∧
      S.length ≤ (2 * τ + 1) * a.length + R.length ∧
      D.turn n r a L (wpow a k ++ a₁) R = L' ++ P ++ v ++ E ++ S ∧
      ((P = [] ∧ v = []) ∨ ∃ D₁, D.Thin (r - 1) D₁ ∧ L = L' ++ D₁ ∧
        (v ≠ [] → (∃ y, y <:+ a₁ ∧ S = y ++ R) ∨ ∃ θ E' j, a₁ ++ θ <+: wpow a j ∧
          D.Thin (r - 1) E' ∧ R = θ ++ E' ++ S)) := by
  have h := hih (r - 1) (by omega) le_rfl
  have hap := hprim a ha
  have hnot : ∀ j, 1 ≤ j → j ≤ r - 1 → a ∉ D.Root j := fun j _ hj haj =>
    Set.disjoint_left.mp (hdisj j (by omega)) haj ha
  set b := FreeGroup.invRev a with hbdef
  have hbr : b ∈ D.Root r := hinv a ha
  have hbp : Primitive b := primitive_invRev hap
  have hbnot : ∀ j, 1 ≤ j → j ≤ r - 1 → b ∉ D.Root j := fun j _ hj hbj =>
    Set.disjoint_left.mp (hdisj j (by omega)) hbj hbr
  have hblen : b.length = a.length := by simp [hbdef, FreeGroup.invRev]
  have hτ : τ = 15 := rfl
  have ha₁len : a₁.length ≤ a.length := by rw [ha12, List.length_append]; omega
  set N := 3 * τ with hNdef
  set m := 2 * N + 2 * τ + n - k with hmdef
  -- pumped canonical words
  have hAk : L ++ wpow a k ++ (a₁ ++ R) ∈ D.Can (r - 1) := by
    simpa only [List.append_assoc] using hA
  have hWL : L ++ wpow a (N + τ) ++ (a₁ ++ R) ∈ D.Can (r - 1) :=
    mem_Can_wpow h (by omega : τ ≤ k) (by omega) hap hnot hAk
  have hWm : L ++ wpow a m ++ (a₁ ++ R) ∈ D.Can (r - 1) :=
    mem_Can_wpow h (by omega : τ ≤ k) (by omega) hap hnot hAk
  obtain ⟨X, hX, hXeq⟩ := exists_can_prefix_wpow h (by omega : τ ≤ N + τ) hap hnot hWL
  rw [Nat.add_sub_cancel] at hX
  obtain ⟨Y, hY, hYeq⟩ := exists_can_suffix_wpow hb hih h (by omega : τ ≤ N + τ) hap hnot hWL
  rw [Nat.add_sub_cancel] at hY
  -- the first product
  obtain ⟨Lt, D₁, D₂, D₃, R', htriD, hLD, hDR, hZ⟩ :=
    can_mul_invRev_wpow hb hr hih hdisj hprim ha (by omega : 2 * τ ≤ N)
      (by omega : N + 2 * τ + 1 ≤ m) hX hXeq hY hYeq hWL hWm hmaxL
  set P1 := m - 2 * τ - N with hP1
  have hP1v : P1 + k = N + n := by omega
  have hDR' : D₂ ++ R' = wpow b P1 ++ FreeGroup.invRev Y := by
    rw [hDR]
    have e : wpow b P1 = b ++ wpow b (P1 - 1) := by
      rw [show P1 = 1 + (P1 - 1) by omega, wpow_add, show wpow b 1 = b by simp [wpow]]
      simp
    rw [e]
    simp only [FreeGroup.invRev_append, invRev_wpow, hbdef, List.append_assoc]
  have hD₂pre : D₂ <+: wpow b P1 := by
    have h1 : D₂ <+: wpow b P1 ++ FreeGroup.invRev Y := ⟨R', hDR'⟩
    rcases Nat.lt_or_ge (wpow b P1).length D₂.length with hlt | hle
    · exfalso
      have h2 : wpow b P1 <+: D₂ :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) h1 hlt.le
      exact htriD.2.1 b hbp hbnot ((wpow_prefix b (by omega : τ ≤ P1)).trans h2).isInfix
    · exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) hle
  have hD₂len := length_lt_of_prefix_wpow htriD.2.1 hbp hbnot hD₂pre
  obtain ⟨v₀, hv₀⟩ := hD₂pre
  have hR' : R' = v₀ ++ FreeGroup.invRev Y := by
    have : D₂ ++ R' = D₂ ++ (v₀ ++ FreeGroup.invRev Y) := by
      rw [hDR', ← hv₀, List.append_assoc]
    exact List.append_cancel_left this
  have hv₀len : D₂.length + v₀.length = P1 * a.length := by
    have := congrArg List.length hv₀
    rwa [List.length_append, wpow_length, hblen] at this
  rw [hblen] at hD₂len
  -- the second product
  have hZmem : Lt ++ D₃ ++ (v₀ ++ FreeGroup.invRev Y) ∈ D.Can (r - 1) := by
    rw [← hR', ← hZ]; exact can_mem hb _ hih _
  have hS'mem : Y ++ wpow a N ++ (a₁ ++ R) ∈ D.Can (r - 1) := by
    rw [← hY]; exact can_mem hb _ hih _
  obtain ⟨Z', S, X', E₁, E₂, E₃, htriE, hZ', hS', hred, hcan⟩ := h.triangle _ hZmem _ hS'mem
  have hturn : D.turn n r a L (wpow a k ++ a₁) R = Z' ++ E₃ ++ S := by
    rw [← hcan, ← hR', ← hZ, ← hY, can_append_can hb hih h, turn]
    refine can_congr h ?_
    rw [complement, wmul]
    simp only [← FreeGroup.mul_mk, FreeGroup.reduce.self, ← FreeGroup.inv_mk, mk_wpow]
    have hm' : (m : ℤ) = 2 * (N + τ) + n - k := by
      rw [hmdef]; push_cast [Nat.cast_sub (by omega : k ≤ 2 * N + 2 * τ + n)]; ring
    simp only [← zpow_natCast, ← zpow_neg]
    have hpow : (FreeGroup.mk a) ^ (-(n : ℤ)) * (FreeGroup.mk a) ^ (k : ℤ) =
        (FreeGroup.mk a) ^ ((N + τ : ℕ) : ℤ) * (FreeGroup.mk a) ^ (-(m : ℤ)) *
          (FreeGroup.mk a) ^ ((N + τ : ℕ) : ℤ) := by
      rw [← zpow_add, ← zpow_add, ← zpow_add]; congr 1; push_cast; rw [hm']; ring
    calc FreeGroup.mk L * ((FreeGroup.mk a) ^ (-(n : ℤ)) * ((FreeGroup.mk a) ^ (k : ℤ) *
          FreeGroup.mk a₁)) * FreeGroup.mk R =
        FreeGroup.mk L * ((FreeGroup.mk a) ^ (-(n : ℤ)) * (FreeGroup.mk a) ^ (k : ℤ)) *
          FreeGroup.mk a₁ * FreeGroup.mk R := by simp only [mul_assoc]
      _ = _ := by rw [hpow]; simp only [mul_assoc]
  have hLt : Lt <+: L := ⟨D₁, hLD.symm⟩
  have hred' : FreeGroup.reduce (Lt ++ D₃ ++ (v₀ ++ FreeGroup.invRev Y) ++
      (Y ++ wpow a N ++ (a₁ ++ R))) = (Z' ++ E₁) ++ (E₂ ++ S) := by
    rw [hred]; simp only [List.append_assoc]
  have lZ := congrArg List.length hZ'
  have lS := congrArg List.length hS'
  simp only [List.length_append, FreeGroup.invRev_length, wpow_length] at lZ lS
  -- `S` is a suffix of the original word
  have hSsuf : ∀ {j : ℕ}, S.length ≤ (wpow a j ++ (a₁ ++ R)).length → S.length ≤
      (wpow a k ++ (a₁ ++ R)).length → S <:+ wpow a N ++ (a₁ ++ R) →
      S <:+ wpow a k ++ a₁ ++ R := by
    intro j _ h2 h3
    rw [List.append_assoc]
    rcases le_total N k with hNk | hNk
    · obtain ⟨t, ht⟩ := suffix_wpow a hNk
      refine h3.trans ⟨t, ?_⟩
      rw [← List.append_assoc, ht]
    · obtain ⟨t, ht⟩ := suffix_wpow a hNk
      refine List.suffix_of_suffix_length_le h3 ⟨t, ?_⟩ h2
      rw [← List.append_assoc, ht]
  have hSS : S <:+ Y ++ (wpow a N ++ (a₁ ++ R)) := by
    rw [← List.append_assoc, hS']; exact List.suffix_append _ _
  rcases Nat.lt_or_ge (N * a.length) v₀.length with hlong | hshort
  · -- part of the complement survives
    have hnk : k < n := by
      by_contra hc
      push Not at hc
      have : P1 * a.length ≤ N * a.length := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨v₁, hv₁⟩ : wpow b N <:+ v₀ := by
      refine List.suffix_of_suffix_length_le (l₃ := wpow b (P1 + N))
        (suffix_wpow b (Nat.le_add_left _ _)) ?_ (by rw [wpow_length, hblen]; omega)
      exact List.IsSuffix.trans ⟨D₂, hv₀⟩ (suffix_wpow b (Nat.le_add_right _ _))
    have hX' : N * a.length + Y.length ≤ X'.length := by
      have := length_le_of_common_suffix (X := X') (Y := wpow b N ++ FreeGroup.invRev Y)
        (A₀ := Z' ++ E₁) (B₀ := E₂ ++ S) (C₁ := Lt ++ D₃ ++ v₁) (C₂ := a₁ ++ R) hred'
        hZ' (by rw [hS', List.append_assoc])
        (by rw [← hv₁]; simp only [List.append_assoc])
        (by rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, invRev_wpow, hbdef,
              FreeGroup.invRev_invRev])
      rwa [List.length_append, FreeGroup.invRev_length, wpow_length, hblen] at this
    have lv₁ : v₁.length + N * a.length = v₀.length := by
      have := congrArg List.length hv₁
      rwa [List.length_append, wpow_length, hblen] at this
    have hSlen : S.length ≤ a₁.length + R.length := by omega
    have hS1 : S <:+ wpow a k ++ a₁ ++ R := by
      refine hSsuf (j := N) (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega) ?_
      exact List.suffix_of_suffix_length_le hSS (List.suffix_append _ _)
        (by simp only [List.length_append]; omega)
    have hS2 : S.length ≤ (2 * τ + 1) * a.length + R.length := by
      have : 1 * a.length ≤ (2 * τ + 1) * a.length := Nat.mul_le_mul_right _ (by omega)
      omega
    have hZpre : Z' <+: Lt ++ (D₃ ++ v₁) := by
      refine List.prefix_of_prefix_length_le (l₃ := Lt ++ D₃ ++ (v₀ ++ FreeGroup.invRev Y))
        (by rw [hZ', List.append_assoc]; exact List.prefix_append _ _) ?_ (by
          simp only [List.length_append]; omega)
      rw [← hv₁]; exact ⟨wpow b N ++ FreeGroup.invRev Y, by simp only [List.append_assoc]⟩
    rcases le_total Z'.length Lt.length with h1 | h1
    · refine ⟨Z', [], [], E₃, S, htriE.thin_three.infix List.nil_infix, htriE.thin_three, ?_,
        ⟨0, ?_⟩,
        fun hc => absurd rfl hc, hS1, hS2, by rw [hturn]; simp, Or.inl ⟨rfl, rfl⟩⟩
      · exact (List.prefix_of_prefix_length_le hZpre (List.prefix_append _ _) h1).trans hLt
      · exact List.nil_infix
    · obtain ⟨Z₁, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) hZpre h1
      have hZ₁ : Z₁ <+: D₃ ++ v₁ := (List.prefix_append_right_inj Lt).mp hZpre
      rcases le_total Z₁.length D₃.length with h2 | h2
      · have h3 := List.prefix_of_prefix_length_le hZ₁ (List.prefix_append _ _) h2
        exact ⟨Lt, Z₁, [], E₃, S, htriD.thin_three.infix h3.isInfix, htriE.thin_three, hLt,
          ⟨0, List.nil_infix⟩, fun hc => absurd rfl hc, hS1, hS2, by rw [hturn]; simp,
          Or.inr ⟨D₁, htriD.thin_one, hLD, fun hc => absurd rfl hc⟩⟩
      · obtain ⟨v', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) hZ₁ h2
        have hv' : v' <+: v₁ := (List.prefix_append_right_inj D₃).mp hZ₁
        -- what is left of `R`
        have hright : (∃ y, y <:+ a₁ ∧ S = y ++ R) ∨ ∃ θ E' j, a₁ ++ θ <+: wpow a j ∧
            D.Thin (r - 1) E' ∧ R = θ ++ E' ++ S := by
          obtain ⟨v₂, hv₂⟩ := hv'
          have e1 : v₂ ++ (wpow b N ++ FreeGroup.invRev Y) = E₁ ++ X' := by
            refine List.append_cancel_left (as := Lt ++ D₃ ++ v') ?_
            have h5 := hZ'
            rw [← hv₁, ← hv₂] at h5
            simpa only [List.append_assoc] using h5
          obtain ⟨X₁, hX₁⟩ : wpow b N ++ FreeGroup.invRev Y <:+ X' :=
            List.suffix_of_suffix_length_le (l₃ := E₁ ++ X') ⟨v₂, e1⟩ (List.suffix_append _ _)
              (by rw [List.length_append, wpow_length, hblen, FreeGroup.invRev_length]; exact hX')
          have e2 : v₂ = E₁ ++ X₁ :=
            List.append_cancel_right (bs := wpow b N ++ FreeGroup.invRev Y)
              (by rw [e1, ← hX₁, List.append_assoc])
          have e3 : a₁ ++ R = FreeGroup.invRev X₁ ++ (E₂ ++ S) := by
            refine List.append_cancel_left (as := Y ++ wpow a N) ?_
            rw [hS', ← hX₁]
            simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, invRev_wpow, hbdef,
              List.append_assoc]
          have hNP : N ≤ P1 := by
            by_contra hc
            push Not at hc
            have : P1 * a.length ≤ N * a.length := Nat.mul_le_mul_right _ hc.le
            omega
          have e4 : FreeGroup.invRev X₁ <+: wpow a (P1 - N) := by
            have e5 : D₂ ++ v₁ = wpow b (P1 - N) := by
              refine List.append_cancel_right (bs := wpow b N) ?_
              rw [← wpow_add, Nat.sub_add_cancel hNP, ← hv₀, ← hv₁, List.append_assoc]
            have e6 : (D₂ ++ v' ++ E₁) ++ X₁ = wpow b (P1 - N) := by
              rw [← e5, ← hv₂, e2]; simp only [List.append_assoc]
            refine ⟨FreeGroup.invRev (D₂ ++ v' ++ E₁), ?_⟩
            rw [← FreeGroup.invRev_append, e6, invRev_wpow, hbdef, FreeGroup.invRev_invRev]
          rcases le_total (FreeGroup.invRev X₁).length a₁.length with h5 | h5
          · obtain ⟨a', ha'⟩ : FreeGroup.invRev X₁ <+: a₁ :=
              List.prefix_of_prefix_length_le (l₃ := a₁ ++ R) ⟨_, e3.symm⟩ (List.prefix_append _ _)
                h5
            have e6 : a' ++ R = E₂ ++ S :=
              List.append_cancel_left (as := FreeGroup.invRev X₁)
                (by rw [← List.append_assoc, ha', e3])
            rcases le_total E₂.length a'.length with h6 | h6
            · obtain ⟨y, hy⟩ : E₂ <+: a' :=
                List.prefix_of_prefix_length_le (l₃ := a' ++ R) ⟨S, e6.symm⟩
                  (List.prefix_append _ _) h6
              refine Or.inl ⟨y, ⟨FreeGroup.invRev X₁ ++ E₂, by rw [List.append_assoc, hy, ha']⟩, ?_⟩
              exact List.append_cancel_left (as := E₂)
                (by rw [← e6, ← List.append_assoc, hy])
            · obtain ⟨E', hE'⟩ : a' <+: E₂ :=
                List.prefix_of_prefix_length_le (l₃ := a' ++ R) (List.prefix_append _ _)
                  ⟨S, e6.symm⟩ h6
              refine Or.inr ⟨[], E', 1, ⟨a₂, ?_⟩,
                htriE.thin_two.infix (hE' ▸ (List.suffix_append a' E').isInfix), ?_⟩
              · rw [List.append_nil, show wpow a 1 = a by simp [wpow]]; exact ha12.symm
              · exact List.append_cancel_left (as := a')
                  (by rw [e6, ← hE']; simp only [List.nil_append, List.append_assoc])
          · obtain ⟨θ, hθ⟩ : a₁ <+: FreeGroup.invRev X₁ :=
              List.prefix_of_prefix_length_le (l₃ := a₁ ++ R) (List.prefix_append _ _)
                ⟨_, e3.symm⟩ h5
            refine Or.inr ⟨θ, E₂, P1 - N, by rw [hθ]; exact e4, htriE.thin_two, ?_⟩
            exact List.append_cancel_left (as := a₁)
              (by rw [e3, ← hθ]; simp only [List.append_assoc])
        refine ⟨Lt, D₃, v', E₃, S, htriD.thin_three, htriE.thin_three, hLt, ⟨P1, ?_⟩,
          fun _ => ?_, hS1, hS2,
          by rw [hturn]; simp only [List.append_assoc],
          Or.inr ⟨D₁, htriD.thin_one, hLD, fun _ => hright⟩⟩
        · exact (hv'.isInfix.trans ⟨[], wpow b N, by rw [List.nil_append, hv₁]⟩).trans
            ⟨D₂, [], by rw [List.append_nil, hv₀]⟩
        · have h3 := hv'.length_le
          have h4 : P1 * a.length + k * a.length = N * a.length + n * a.length := by
            rw [← add_mul, hP1v, add_mul]
          omega
  · -- the complement is swallowed
    obtain ⟨t, ht⟩ : v₀ <:+ wpow b N := by
      refine List.suffix_of_suffix_length_le (l₃ := wpow b (P1 + N)) ?_
        (suffix_wpow b (Nat.le_add_left _ _)) (by rw [wpow_length, hblen]; omega)
      exact List.IsSuffix.trans ⟨D₂, hv₀⟩ (suffix_wpow b (Nat.le_add_right _ _))
    have hX' : v₀.length + Y.length ≤ X'.length := by
      have := length_le_of_common_suffix (X := X') (Y := v₀ ++ FreeGroup.invRev Y)
        (A₀ := Z' ++ E₁) (B₀ := E₂ ++ S) (C₁ := Lt ++ D₃)
        (C₂ := FreeGroup.invRev t ++ (a₁ ++ R)) hred' hZ' (by rw [hS', List.append_assoc]) rfl
        (by
          have h1 := congrArg FreeGroup.invRev ht
          rw [FreeGroup.invRev_append, invRev_wpow, hbdef, FreeGroup.invRev_invRev] at h1
          rw [← h1, FreeGroup.invRev_append, FreeGroup.invRev_invRev]
          simp only [List.append_assoc])
      rwa [List.length_append, FreeGroup.invRev_length] at this
    have hSlen : S.length ≤ 2 * τ * a.length + a₁.length + R.length := by
      have h4 : P1 * a.length + k * a.length = N * a.length + n * a.length := by
        rw [← add_mul, hP1v, add_mul]
      have h5 : k * a.length ≤ n * a.length + τ * a.length := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ hkn
      have h6 : 2 * τ * a.length = τ * a.length + τ * a.length := by ring
      omega
    have h2k : 2 * τ * a.length ≤ k * a.length := Nat.mul_le_mul_right _ hk
    have h2N : 2 * τ * a.length ≤ N * a.length := Nat.mul_le_mul_right _ (by omega)
    have hS1 : S <:+ wpow a k ++ a₁ ++ R := by
      refine hSsuf (j := N) (by simp only [List.length_append, wpow_length]; omega)
        (by simp only [List.length_append, wpow_length]; omega) ?_
      exact List.suffix_of_suffix_length_le hSS (List.suffix_append _ _)
        (by simp only [List.length_append, wpow_length]; omega)
    have hS2 : S.length ≤ (2 * τ + 1) * a.length + R.length := by
      rw [add_mul, one_mul]; omega
    have hZpre : Z' <+: Lt ++ D₃ := by
      refine List.prefix_of_prefix_length_le (l₃ := Lt ++ D₃ ++ (v₀ ++ FreeGroup.invRev Y))
        (by rw [hZ', List.append_assoc]; exact List.prefix_append _ _) (List.prefix_append _ _) (by
          simp only [List.length_append]; omega)
    rcases le_total Z'.length Lt.length with h1 | h1
    · exact ⟨Z', [], [], E₃, S, htriE.thin_three.infix List.nil_infix, htriE.thin_three,
        (List.prefix_of_prefix_length_le hZpre (List.prefix_append _ _) h1).trans hLt,
        ⟨0, List.nil_infix⟩, fun hc => absurd rfl hc, hS1, hS2, by rw [hturn]; simp,
        Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨Z₁, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) hZpre h1
      have hZ₁ : Z₁ <+: D₃ := (List.prefix_append_right_inj Lt).mp hZpre
      exact ⟨Lt, Z₁, [], E₃, S, htriD.thin_three.infix hZ₁.isInfix, htriE.thin_three, hLt,
        ⟨0, List.nil_infix⟩, fun hc => absurd rfl hc, hS1, hS2, by rw [hturn]; simp,
        Or.inr ⟨D₁, htriD.thin_one, hLD, fun hc => absurd rfl hc⟩⟩

variable {r : ℕ}

/- A word that is not `K`-bounded has a maximal occurrence of measure above `K`. -/
theorem exists_long_maxOcc (hr : 1 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {Z : Word} {K : ℚ} (hK : (τ : ℚ) + 1 ≤ K) (hZ : ¬ D.Bounded r K Z) :
    ∃ L w R b, Z = L ++ w ++ R ∧ D.MaxOcc r L w R ∧ b ∈ D.Root r ∧ IsFracPowOf w b ∧
      K * b.length < w.length := by
  unfold Bounded at hZ
  push Not at hZ
  obtain ⟨c, hc, u, ⟨s, t, hst⟩, hu, hlen⟩ := hZ
  obtain ⟨L₁, L₂, R₂, R₁, rfl, rfl, hmax⟩ := exists_maxOcc _ s u t le_rfl ⟨c, hc, hu⟩
  obtain ⟨b, hb, hwb⟩ := hmax.1
  obtain ⟨k, hk⟩ := hwb.infix (v := u) ⟨L₂, R₂, rfl⟩
  have hc0 : (0 : ℚ) ≤ c.length := by positivity
  have h1 : (τ + 1) * c.length ≤ u.length := by
    have : ((τ : ℚ) + 1) * c.length ≤ u.length :=
      (mul_le_mul_of_nonneg_right hK hc0).trans hlen.le
    exact_mod_cast this
  obtain ⟨k', rfl⟩ := eq_rotate_of_common hr hn hsc hR hb hc (k₁ := 0)
    (by rwa [List.rotate_zero]) hk (Or.inr h1)
  refine ⟨L₁, _, R₁, b, by rw [← hst]; simp only [List.append_assoc], hmax, hb, hwb, ?_⟩
  rw [List.length_rotate] at hlen
  have : u.length ≤ (L₂ ++ u ++ R₂).length := by simp only [List.length_append]; omega
  exact hlen.trans_le (by exact_mod_cast this)

/- A maximal occurrence has no prolongation to the left. -/
theorem MaxOcc.eq_nil_left (hR : D.RootsOK r) {L w R x b : Word} {k : ℕ} (hmax : D.MaxOcc r L w R)
    (hb : b ∈ D.Root r) (hx : x <:+ L) (h : IsFracPowOf (x ++ w) (b.rotate k)) : x = [] := by
  by_contra hne
  obtain ⟨L₁, rfl⟩ := hx
  exact hmax.2 L₁ x R [] rfl (by simp) (Or.inl hne) ⟨_, hR.rotate b hb k, by simpa using h⟩

/- A maximal occurrence has no prolongation to the right. -/
theorem MaxOcc.eq_nil_right (hR : D.RootsOK r) {L w R y b : Word} {k : ℕ}
    (hmax : D.MaxOcc r L w R) (hb : b ∈ D.Root r) (hy : y <+: R)
    (h : IsFracPowOf (w ++ y) (b.rotate k)) : y = [] := by
  by_contra hne
  obtain ⟨R₁, rfl⟩ := hy
  exact hmax.2 L [] R₁ y (by simp) rfl (Or.inr hne) ⟨_, hR.rotate b hb k, by simpa using h⟩

/- The letter before a maximal occurrence does not continue it. -/
private theorem MaxOcc.left_ne (hR : D.RootsOK r) {L w R a : Word} {N : ℕ} (hmax : D.MaxOcc r L w R)
    (ha : a ∈ D.Root r) (hN : w <+: wpow a N) :
    ∀ x ∈ a.getLast?, ∀ y ∈ L.getLast?, x ≠ y := by
  rintro x hx y hy rfl
  obtain ⟨a₀, ha₀⟩ := List.getLast?_eq_some_iff.mp hx
  obtain ⟨L₀, hL₀⟩ := List.getLast?_eq_some_iff.mp hy
  refine hmax.2 L₀ [x] R [] hL₀ (by simp) (Or.inl (by simp)) ⟨a.rotate a₀.length,
    hR.rotate a ha _, ?_⟩
  refine isFracPowOf_rotate_of_prefix (m := N + 1) (s := a₀) ?_
  rw [wpow_succ', List.append_nil, ← List.append_assoc, ← ha₀]
  exact (List.prefix_append_right_inj a).mpr hN

/- **A seam turn of measure at least `n + τ + 1`** ends the process: the shortened occurrence has
no prolongation, and everything else stays short. -/
private theorem RootData.seam_long (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r) {κ₀ : ℚ}
    (h0 : 0 ≤ κ₀) (hκn : κ₀ ≤ n) {L R b b₁ b₂ : Word} {k : ℕ} (hb : b ∈ D.Root r)
    (hb12 : b = b₁ ++ b₂) (hk : n + τ + 1 ≤ k) (hmax : D.MaxOcc r L (wpow b k ++ b₁) R)
    (hA : L ++ (wpow b k ++ b₁) ++ R ∈ D.Can (r - 1)) (hL : D.Bounded r κ₀ L)
    (hRb : D.Bounded r κ₀ R)
    (hw : ((wpow b k ++ b₁).length : ℚ) ≤ (2 * κ₀ + 4 * τ) * b.length) :
    D.turn n r b L (wpow b k ++ b₁) R = L ++ (wpow b (k - n) ++ b₁) ++ R ∧
      D.Bounded r (κ₀ + 4 * τ) (L ++ (wpow b (k - n) ++ b₁) ++ R) := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hsc := H.small r (by omega) le_rfl
  have hbp := hR.primitive b hb
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  have hb₁ : b₁ <+: b := ⟨b₂, hb12.symm⟩
  have hw' : wpow b k ++ b₁ <+: wpow b (k + 1) := by
    rw [wpow_add]
    exact (List.prefix_append_right_inj _).mpr (by simpa [wpow] using hb₁)
  have hv' : wpow b (k - n) ++ b₁ <+: wpow b (k - n + 1) := by
    rw [wpow_add]
    exact (List.prefix_append_right_inj _).mpr (by simpa [wpow] using hb₁)
  have hsplit : wpow b k ++ b₁ = wpow b n ++ (wpow b (k - n) ++ b₁) := by
    rw [← List.append_assoc, ← wpow_add, Nat.add_sub_cancel' (by omega)]
  have hvlen : (τ + 1) * b.length ≤ (wpow b (k - n) ++ b₁).length := by
    rw [List.length_append, wpow_length]
    have : (τ + 1) * b.length ≤ (k - n) * b.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hbv : b.length ≤ (wpow b (k - n) ++ b₁).length := by
    have : 1 * b.length ≤ (τ + 1) * b.length := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨turn_of_long hr hr1 hR.disjoint hR.primitive hb hb₁ (by omega) hA, ?_⟩
  refine bounded_around (by omega) (by simp only [τ]; omega) hsc hR (k₀ := 0) hb
    ⟨k - n + 1, by rw [List.rotate_zero]; exact hv'⟩ hvlen h0 (le_refl 0) hL hRb ?_ ?_
    (by have : (τ : ℚ) = 15 := by rw [show τ = 15 from rfl]; norm_num
        rw [this]; linarith) ?_
  · intro x j hx hxv
    obtain ⟨w', hw''⟩ : wpow b (k - n) ++ b₁ <+: wpow b k ++ b₁ :=
      (hv'.trans (wpow_prefix b (by omega))).trans (List.prefix_append _ _)
    have h1 := join_frac hbp.2.1 hbv (w := w') (k' := 0) hxv ⟨k + 1, by
      rw [hw'', List.rotate_zero]; exact hw'⟩
    rw [List.append_assoc, hw''] at h1
    rw [hmax.eq_nil_left hR hb hx h1]; simp
  · intro y j hy hvy
    have h1 := join_frac hbp.2.1 hbv (x := wpow b n) (k := 0) ⟨k + 1, by
      rw [← hsplit, List.rotate_zero]; exact hw'⟩ hvy
    rw [← hsplit] at h1
    rw [hmax.eq_nil_right hR hb hy h1]; simp
  · rw [hsplit, List.length_append, wpow_length] at hw
    push_cast at hw
    have hb0 : (0 : ℚ) ≤ b.length := by positivity
    have h1 := mul_le_mul_of_nonneg_right hκn hb0
    linarith

/- The empty word is thin. -/
theorem thin_nil {i : ℕ} : D.Thin i [] := by
  refine ⟨fun a ha _ h => ha.2.1 ?_, fun _ => letterPower_nil⟩
  have h1 := h.length_le
  rw [wpow_length, List.length_nil] at h1
  exact List.length_eq_zero_iff.mp (by simp only [τ] at h1; omega)

/- The form of the middle part after turns at the seam: `P v E` with thin words `P` and `E`, where
`v` is empty or a fractional power of a root of rank `r`. -/
def SeamWord (D : Data) (r : ℕ) (Q : Word) : Prop :=
  ∃ P v E, Q = P ++ v ++ E ∧ D.Thin (r - 1) P ∧ D.Thin (r - 1) E ∧
    (v = [] ∨ ∃ b ∈ D.Root r, IsFracPowOf v b)

/- A middle part contains at most three markers of a period. -/
theorem SeamWord.few {Q c T g : Word} (h : D.SeamWord r Q) (hT : D.Marker r c T g) :
    Few T g 3 Q := by
  obtain ⟨P, v, E, rfl, hP, hE, hv⟩ := h
  have h1 : Few T g 1 v := by
    rcases hv with rfl | ⟨b, hb, hv⟩
    · exact (hT.few_thin thin_nil).mono (by omega)
    · exact hT.few_power hb hv
  exact ((hT.few_thin hP).append h1).append (hT.few_thin hE)

/- A middle part with a short fractional power is `4 τ`-bounded. -/
private theorem bounded_middle (hr : 2 ≤ r) (hn : τ + 1 ≤ n) (hsc : D.SmallCancellation n r)
    (hR : D.RootsOK r) {P v E b : Word} (hP : D.Thin (r - 1) P)
    (hE : D.Thin (r - 1) E) (hb : b ∈ D.Root r) (hv : ∃ k, IsFracPowOf v (b.rotate k))
    (hlen : v.length ≤ 2 * τ * b.length) : D.Bounded r (4 * τ) (P ++ v ++ E) := by
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  have hvb : D.Bounded r (2 * τ) v := by
    intro c hc u hu huc
    rcases Nat.lt_or_ge u.length ((τ + 1) * c.length) with h | h
    · have h1 : u.length ≤ 2 * τ * c.length :=
        h.le.trans (Nat.mul_le_mul_right _ (by simp [τ]))
      exact_mod_cast h1
    · obtain ⟨k₀, hv⟩ := hv
      obtain ⟨k, hk⟩ := hv.infix hu
      rw [List.rotate_rotate] at hk
      obtain ⟨j, rfl⟩ := eq_rotate_of_common (by omega) hn hsc hR hb hc (k₁ := 0)
        (by rwa [List.rotate_zero]) hk (Or.inr h)
      rw [List.length_rotate]
      exact_mod_cast hu.length_le.trans hlen
  have h1 := ((hR.bounded (by omega) hP.1).append hR.rotate hτ0 (by positivity) hvb).append
    hR.rotate (by positivity) hτ0 (hR.bounded (by omega) hE.1)
  exact h1.mono (by linarith)

/- **The trace of a turn at the seam.** `L P v E S` comes from a turn of a run `x … z` of the root
`b`, where `x` lies in the left word `A` and `z` in the right word `B`: up to a thin word, `L` ends
where the run starts in `A`; and if `v` is not empty, `S` starts where the run ends in `B`, up to a
thin word or less than one period. The runs `x` and `v` together have at least `n - κ₀ - 6 τ`
periods, and so have `z` and `v`, if `v` is not empty. -/
structure SeamTurn (D : Data) (n r : ℕ) (κ₀ : ℚ) (A B L S v b : Word) : Prop where
  root : b ∈ D.Root r
  left : ∃ D₁ x u R, D.Thin (r - 1) D₁ ∧ L ++ D₁ ++ x <+: A ∧ D.MaxOcc r (L ++ D₁) u R ∧
    IsFracPowOf u b ∧ x <+: u ∧ ((n : ℚ) - κ₀ - 6 * τ) * b.length ≤ x.length + v.length
  right : v ≠ [] → ∃ z L₂ u S₀, z ++ S₀ <:+ B ∧ D.MaxOcc r L₂ u S₀ ∧ IsFracPowOf u b ∧
    z <:+ u ∧ ((n : ℚ) - κ₀ - 6 * τ) * b.length ≤ z.length + v.length ∧
      ((∃ E₂, D.Thin (r - 1) E₂ ∧ S₀ = E₂ ++ S) ∨
        ∃ y, y <:+ z ∧ y.length < b.length ∧ S = y ++ S₀)

/- **The form of a product after turns at the seam**: a beginning `L` of `A`, an end `S` of `B` and
a middle part `Q` that is thin or was left by a turn. -/
def SeamForm (D : Data) (n r : ℕ) (κ₀ : ℚ) (A B L Q S : Word) : Prop :=
  L <+: A ∧ S <:+ B ∧ (D.Thin (r - 1) Q ∨ ∃ P v E b, Q = P ++ v ++ E ∧ D.Thin (r - 1) P ∧
    D.Thin (r - 1) E ∧ (v = [] ∨ ∃ a ∈ D.Root r, IsFracPowOf v a ∧ a.length = b.length) ∧
      D.SeamTurn n r κ₀ A B L S v b)

/- The middle part of a product is a seam word. -/
theorem SeamForm.seamWord {κ₀ : ℚ} {A B L Q S : Word} (h : D.SeamForm n r κ₀ A B L Q S) :
    D.SeamWord r Q := by
  obtain ⟨-, -, hQ | ⟨P, v, E, b, hQ, hP, hE, hv, -⟩⟩ := h
  · exact ⟨Q, [], [], by simp, hQ, thin_nil, Or.inl rfl⟩
  · refine ⟨P, v, E, hQ, hP, hE, hv.imp_right ?_⟩
    rintro ⟨a, ha, hva, -⟩
    exact ⟨a, ha, hva⟩

private theorem SeamForm.mono {κ₀ : ℚ} {A B A' B' L Q S : Word} (h : D.SeamForm n r κ₀ A B L Q S)
    (hA : A <+: A') (hB : B <:+ B') : D.SeamForm n r κ₀ A' B' L Q S := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.trans hA, h2.trans hB, h3.imp_right ?_⟩
  rintro ⟨P, v, E, b, hQ, hP, hE, hv, hT⟩
  refine ⟨P, v, E, b, hQ, hP, hE, hv, hT.root, ?_, fun hv0 => ?_⟩
  · obtain ⟨D₁, x, u, R, c1, c2, c3⟩ := hT.left
    exact ⟨D₁, x, u, R, c1, c2.trans hA, c3⟩
  · obtain ⟨z, L₂, u, S₀, c1, c2⟩ := hT.right hv0
    exact ⟨z, L₂, u, S₀, c1.trans hB, c2⟩

/- **Turns at the seam** (their Lemma 4.70): from a canonical word `L Q S` of rank `r - 1` with
`κ₀`-bounded `L` and `S` and a short middle part `Q` one reaches, by turns at the seam, a
semicanonical word `L' Q' S'` with a prefix `L'` of `L` and a suffix `S'` of `S`. -/
private theorem RootData.seam (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r) {κ₀ : ℚ}
    (hlow : (n : ℚ) / 2 + 2 * τ + 1 ≤ κ₀) (hhigh : κ₀ + 8 * τ + 1 ≤ n) {A B : Word} :
    ∀ (m : ℕ) (L Q S : Word), L.length + S.length ≤ m → D.Bounded r κ₀ L → D.Bounded r κ₀ S →
      D.SeamForm n r κ₀ A B L Q S → D.Bounded r (4 * τ) Q → L ++ Q ++ S ∈ D.Can (r - 1) →
      ∃ L' Q' S', D.SeamForm n r κ₀ A B L' Q' S' ∧
        L' ++ Q' ++ S' ∈ D.Scan r (κ₀ + 4 * τ) ∧
        D.Equiv n r (L ++ Q ++ S) (L' ++ Q' ++ S') := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hsc := H.small r (by omega) le_rfl
  have he := equiv_can H.base H.ih hr1
  have hm := can_mem H.base (r - 1) H.ih
  have hτq : (τ : ℚ) = 15 := by rw [show τ = 15 from rfl]; norm_num
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  have hnq : (584 : ℚ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℚ) ≤ κ₀ := by linarith
  have hτn : τ + 1 ≤ n := by simp only [τ]; omega
  intro m
  induction m with
  | zero =>
    intro L Q S hlen hL hS hQ hQb hZ
    refine ⟨L, Q, S, hQ, ⟨hZ, ?_⟩, equiv_of_mk_eq rfl⟩
    rw [List.length_eq_zero_iff.mp (by omega : L.length = 0),
      List.length_eq_zero_iff.mp (by omega : S.length = 0), List.nil_append, List.append_nil]
    exact hQb.mono (by linarith)
  | succ m ih =>
    intro L Q S hlen hL hS hQ hQb hZ
    by_cases hbd : D.Bounded r (κ₀ + 4 * τ) (L ++ Q ++ S)
    · exact ⟨L, Q, S, hQ, ⟨hZ, hbd⟩, equiv_of_mk_eq rfl⟩
    -- a long occurrence `w`; it meets both `L` and `S`
    obtain ⟨L₀, w, S₀, b, hZw, hmax, hb, hwb, hwlen⟩ :=
      exists_long_maxOcc (by omega) hτn hsc hR (by linarith) hbd
    have hbp := hR.primitive b hb
    have hb0 : 0 < b.length := List.length_pos_iff.mpr hbp.2.1
    have hL₀ : L₀.length < L.length := by
      by_contra hc
      push Not at hc
      have h1 : w <:+: Q ++ S := by
        have h2 : w ++ S₀ <:+ Q ++ S := by
          refine List.suffix_of_suffix_length_le (l₃ := L ++ Q ++ S) ⟨L₀, ?_⟩ ⟨L, ?_⟩ ?_
          · rw [hZw, List.append_assoc]
          · rw [List.append_assoc]
          · have := congrArg List.length hZw
            simp only [List.length_append] at this ⊢
            omega
        exact (List.prefix_append w S₀).isInfix.trans h2.isInfix
      have h2 := (hQb.append hR.rotate (by positivity) h0 hS) b hb w h1 hwb
      linarith
    have hS₀ : S₀.length < S.length := by
      by_contra hc
      push Not at hc
      have h1 : w <:+: L ++ Q := by
        have h2 : L₀ ++ w <+: L ++ Q := by
          refine List.prefix_of_prefix_length_le (l₃ := L ++ Q ++ S) ⟨S₀, hZw.symm⟩
            (List.prefix_append _ _) ?_
          have := congrArg List.length hZw
          simp only [List.length_append] at this ⊢
          omega
        exact (List.suffix_append L₀ w).isInfix.trans h2.isInfix
      have h2 := (hL.append hR.rotate h0 (by positivity) hQb) b hb w h1 hwb
      linarith
    obtain ⟨x, rfl⟩ : L₀ <+: L := by
      refine List.prefix_of_prefix_length_le (l₃ := L ++ Q ++ S) ?_ ?_ hL₀.le
      · rw [hZw, List.append_assoc]; exact List.prefix_append _ _
      · rw [List.append_assoc]; exact List.prefix_append _ _
    obtain ⟨z, rfl⟩ : S₀ <:+ S := by
      refine List.suffix_of_suffix_length_le (l₃ := L₀ ++ x ++ Q ++ S) ?_
        (List.suffix_append _ _) hS₀.le
      rw [hZw]; exact List.suffix_append _ _
    obtain rfl : x ++ Q ++ z = w := by
      have h1 : L₀ ++ (x ++ Q ++ z ++ S₀) = L₀ ++ (w ++ S₀) := by
        simpa only [List.append_assoc] using hZw
      exact List.append_cancel_right (List.append_cancel_left h1)
    have hx0 : 0 < x.length := by rw [List.length_append] at hL₀; omega
    have hL₀b := hL.infix (List.prefix_append L₀ x).isInfix
    have hS₀b := hS.infix (List.suffix_append z S₀).isInfix
    -- the lengths of the three parts of `w`
    have hpart : ∀ {κ : ℚ} {p Z : Word}, D.Bounded r κ Z → p <:+: Z → p <:+: x ++ Q ++ z →
        (p.length : ℚ) ≤ κ * b.length := by
      intro κ p Z hZ' h1 h2
      obtain ⟨k, hk⟩ := hwb.infix h2
      have := hZ' _ (hR.rotate b hb k) p h1 hk
      rwa [List.length_rotate] at this
    have hxlen := hpart hL (List.suffix_append L₀ x).isInfix
      ⟨[], Q ++ z, by simp only [List.nil_append, List.append_assoc]⟩
    have hzlen := hpart hS (List.prefix_append z S₀).isInfix (List.suffix_append (x ++ Q) z).isInfix
    have hQlen := hpart hQb (List.infix_refl Q) ⟨x, z, rfl⟩
    have hwq : ((x ++ Q ++ z).length : ℚ) = x.length + Q.length + z.length := by
      simp only [List.length_append]; push_cast; ring
    have hbq : (0 : ℚ) < b.length := by exact_mod_cast hb0
    -- the trace of a turn of `w`
    have hbound : ∀ v : Word,
        n * b.length ≤ (x ++ Q ++ z).length + v.length + 2 * τ * b.length →
          ((n : ℚ) - κ₀ - 6 * τ) * b.length ≤ x.length + v.length ∧
            ((n : ℚ) - κ₀ - 6 * τ) * b.length ≤ z.length + v.length := by
      intro v hv
      have hvq : (n : ℚ) * b.length ≤
          (x ++ Q ++ z).length + v.length + 2 * τ * b.length := by exact_mod_cast hv
      rw [hwq] at hvq
      constructor <;> linarith
    have hleft : ∀ {L' D₁ v : Word}, D.Thin (r - 1) D₁ → L₀ = L' ++ D₁ →
        ((n : ℚ) - κ₀ - 6 * τ) * b.length ≤ x.length + v.length →
        ∃ D₁ x u R, D.Thin (r - 1) D₁ ∧ L' ++ D₁ ++ x <+: A ∧ D.MaxOcc r (L' ++ D₁) u R ∧
          IsFracPowOf u b ∧ x <+: u ∧
            ((n : ℚ) - κ₀ - 6 * τ) * b.length ≤ x.length + v.length := by
      intro L' D₁ v h1 h2 h3
      exact ⟨D₁, x, x ++ Q ++ z, S₀, h1, h2 ▸ hQ.1, h2 ▸ hmax, hwb,
        ⟨Q ++ z, by simp only [List.append_assoc]⟩, h3⟩
    have hright : ∀ {S' v : Word}, ((n : ℚ) - κ₀ - 6 * τ) * b.length ≤ z.length + v.length →
        ((∃ E₂, D.Thin (r - 1) E₂ ∧ S₀ = E₂ ++ S') ∨
          ∃ y, y <:+ z ∧ y.length < b.length ∧ S' = y ++ S₀) →
        ∃ z L₂ u S₀, z ++ S₀ <:+ B ∧ D.MaxOcc r L₂ u S₀ ∧ IsFracPowOf u b ∧ z <:+ u ∧
          ((n : ℚ) - κ₀ - 6 * τ) * b.length ≤ z.length + v.length ∧
            ((∃ E₂, D.Thin (r - 1) E₂ ∧ S₀ = E₂ ++ S') ∨
              ∃ y, y <:+ z ∧ y.length < b.length ∧ S' = y ++ S₀) := by
      intro S' v h1 h2
      exact ⟨z, L₀, x ++ Q ++ z, S₀, hQ.2.1, hmax, hwb, List.suffix_append _ _, h1, h2⟩
    have hτw : τ * b.length ≤ (x ++ Q ++ z).length := by
      have : (τ : ℚ) * b.length ≤ (x ++ Q ++ z).length :=
        (mul_le_mul_of_nonneg_right (by linarith) hbq.le).trans hwlen.le
      exact_mod_cast this
    rw [hZw] at hZ ⊢
    have hstep : D.Equiv n r (L₀ ++ (x ++ Q ++ z) ++ S₀) (D.turn n r b L₀ (x ++ Q ++ z) S₀) :=
      equiv_of_turnStep (by omega) he (m := τ) ⟨b, hb, L₀, _, S₀, rfl, hmax, hwb,
        by exact_mod_cast hτw, rfl⟩
    have hturnmem : D.turn n r b L₀ (x ++ Q ++ z) S₀ ∈ D.Can (r - 1) := hm _
    have hinvb := hR.inv b hb
    have hblen : (FreeGroup.invRev b).length = b.length := FreeGroup.invRev_length
    obtain ⟨N, hN⟩ := hwb
    obtain ⟨k, b₁, b₂, hb12, hb₂, hw⟩ := exists_form_of_prefix_wpow hbp.2.1 hN
    have hb₁len : b₁.length < b.length := by
      have h1 := congrArg List.length hb12
      have h2 : 0 < b₂.length := List.length_pos_iff.mpr hb₂
      rw [List.length_append] at h1; omega
    have hklen : (x ++ Q ++ z).length = k * b.length + b₁.length := by
      rw [hw, List.length_append, wpow_length]
    rcases Nat.lt_or_ge ((x ++ Q ++ z).length + 2 * τ * b.length) (n * b.length) with hc | hc
    · -- a turn of type 2
      obtain ⟨L', R', D₁, D₂, D₃, E₁, E₂, E₃, v', tD, tE, hL', hR', hcomp, hturn, hlen', hpre⟩ :=
        H.turn_of_maxOcc' hr hb hmax ⟨N, hN⟩ hτw hc hZ
      have hDv : D₂ ++ v' <+: wpow (FreeGroup.invRev b) n := by
        rw [hcomp] at hpre
        exact (List.prefix_append _ _).trans hpre
      have hv'b : IsFracPowOf v' ((FreeGroup.invRev b).rotate D₂.length) :=
        isFracPowOf_rotate_of_prefix hDv
      rw [hturn] at hstep hturnmem
      have hL'L : L' <+: L₀ := ⟨D₁, hL'.symm⟩
      have hR'S : R' <:+ S₀ := ⟨E₂, hR'.symm⟩
      have hb12' := hbound v' hlen'.le
      have hseam : D.SeamForm n r κ₀ A B L' (D₃ ++ v' ++ E₃) R' :=
        ⟨(hL'L.trans (List.prefix_append _ _)).trans hQ.1,
          (hR'S.trans (List.suffix_append _ _)).trans hQ.2.1,
          Or.inr ⟨D₃, v', E₃, b, rfl, tD.thin_three, tE.thin_three,
            Or.inr ⟨_, hR.rotate _ hinvb _, hv'b, by rw [List.length_rotate, hblen]⟩,
            hb, hleft tD.thin_one hL' hb12'.1,
            fun _ => hright hb12'.2 (Or.inl ⟨E₂, tE.thin_two, hR'⟩)⟩⟩
      have hassoc : L' ++ D₃ ++ v' ++ E₃ ++ R' = L' ++ (D₃ ++ v' ++ E₃) ++ R' := by
        simp only [List.append_assoc]
      rcases Nat.lt_or_ge v'.length ((τ + 1) * b.length) with hs | hs
      · -- the remainder is short: go on
        rw [hassoc] at hstep hturnmem
        obtain ⟨L'', Q'', S'', h3, h4, h5⟩ := ih L' (D₃ ++ v' ++ E₃) R' (by
            have e1 := hL'L.length_le
            have e2 := hR'S.length_le
            simp only [List.length_append] at hlen ⊢; omega)
          (hL₀b.infix hL'L.isInfix) (hS₀b.infix hR'S.isInfix) hseam
          (bounded_middle hr hτn hsc hR tD.thin_three tE.thin_three hinvb ⟨_, hv'b⟩ (by
            rw [hblen]; exact hs.le.trans (Nat.mul_le_mul_right _ (by simp [τ])))) hturnmem
        exact ⟨L'', Q'', S'', h3, h4, equiv_trans hstep h5⟩
      · -- the remainder is long: done
        have hbv : b.length ≤ v'.length := by
          have : 1 * b.length ≤ (τ + 1) * b.length := Nat.mul_le_mul_right _ (by omega)
          omega
        have hZD : L' ++ D₁ ++ (x ++ Q ++ z) ++ S₀ ∈ D.Can (r - 1) := by rw [← hL']; exact hZ
        have hZE : L₀ ++ (x ++ Q ++ z) ++ E₂ ++ R' ∈ D.Can (r - 1) := by
          rw [List.append_assoc _ E₂ R', ← hR']; exact hZ
        have hkn : k < n := by
          by_contra hcc
          push Not at hcc
          have : n * b.length ≤ k * b.length := Nat.mul_le_mul_right _ hcc
          omega
        have hwE : IsFracPowOf (x ++ Q ++ z ++ (FreeGroup.invRev E₁ ++ FreeGroup.invRev v'))
            (b.rotate 0) := by
          refine ⟨n, FreeGroup.invRev D₂, ?_⟩
          have h1 := congrArg FreeGroup.invRev hcomp
          rw [hw, complement_of_lt n hbp.1 hb12 hkn, FreeGroup.invRev_invRev,
            FreeGroup.invRev_append, FreeGroup.invRev_append, ← List.append_assoc] at h1
          have h2 : n = k + (1 + (n - k - 1)) := by omega
          have h3 : wpow b n = wpow b k ++ (b₁ ++ (b₂ ++ wpow b (n - k - 1))) := by
            conv_lhs => rw [h2, wpow_add, wpow_add, show wpow b 1 = b by simp [wpow]]
            rw [← List.append_assoc b₁, ← hb12]
          rw [List.rotate_zero, h3, h1, hw]
          simp only [List.append_assoc]
        refine ⟨L', D₃ ++ v' ++ E₃, R', hseam, ⟨by rw [← hassoc]; exact hturnmem, ?_⟩,
          by rw [← hassoc]; exact hstep⟩
        have h1 := bounded_around (by omega) hτn hsc hR (X := L' ++ D₃) (Y := E₃ ++ R') hinvb hv'b
          (by rw [hblen]; exact hs) (κ := κ₀ + τ) (t := τ) (K := κ₀ + 4 * τ) (by linarith) hτ0
          ((hL₀b.infix hL'L.isInfix).append hR.rotate h0 hτ0 (hR.bounded (by omega) tD.2.2.1))
          (by
            have := (hR.bounded (by omega) tE.2.2.1).append hR.rotate hτ0 h0
              (hS₀b.infix hR'S.isInfix)
            rwa [add_comm] at this)
          (fun x' j hx' hxv => by
            rw [hblen]
            exact_mod_cast H.left_prolongation hr hb hN hτw hZD tD hDv hbv hx' hxv)
          (fun y j hy hvy => by
            rw [hblen]
            exact_mod_cast H.right_prolongation hr hb hwE hτw hZE tE hbv hy hvy)
          (by linarith) (by
            rw [hblen]
            have h2 : v'.length + (x ++ Q ++ z).length ≤ n * b.length := by
              have h3 := congrArg List.length hcomp
              rw [hw, complement_of_lt n hbp.1 hb12 hkn, FreeGroup.invRev_length] at h3
              simp only [List.length_append, wpow_length] at h3
              have h4 : n * b.length = k * b.length + b.length + (n - k - 1) * b.length := by
                rw [← Nat.succ_mul, ← add_mul]; congr 1; omega
              have h5 := congrArg List.length hb12
              rw [List.length_append] at h5
              omega
            have h2q : (v'.length : ℚ) + (x ++ Q ++ z).length ≤ n * b.length := by exact_mod_cast h2
            nlinarith)
        simpa only [List.append_assoc] using h1
    · -- a turn of large measure
      have hk2 : n ≤ k + 2 * τ := by
        by_contra hcc
        push Not at hcc
        have : (k + 2 * τ + 1) * b.length ≤ n * b.length := Nat.mul_le_mul_right _ hcc
        rw [add_mul, add_mul, one_mul] at this
        omega
      have hτv : τ = 15 := rfl
      have hZk : L₀ ++ (wpow b k ++ b₁) ++ S₀ ∈ D.Can (r - 1) := by rw [← hw]; exact hZ
      rcases Nat.lt_or_ge (n + τ) k with hk | hk
      · -- of type 1: done
        obtain ⟨hturn, hbd'⟩ := H.seam_long hn hr h0 (by linarith) hb hb12 hk (hw ▸ hmax) hZk hL₀b
          hS₀b (by rw [← hw, hwq]; linarith)
        rw [hw, hturn] at hstep hturnmem
        have hfr : IsFracPowOf (wpow b (k - n) ++ b₁) b := by
          refine ⟨k - n + 1, ?_⟩
          rw [wpow_add]
          refine (List.prefix_append_right_inj _).mpr ⟨b₂, ?_⟩
          rw [← hb12]; simp [wpow]
        have hb12' := hbound (wpow b (k - n) ++ b₁) (by omega)
        exact ⟨L₀, wpow b (k - n) ++ b₁, S₀,
          ⟨(List.prefix_append _ _).trans hQ.1, (List.suffix_append _ _).trans hQ.2.1,
            Or.inr ⟨[], wpow b (k - n) ++ b₁, [], b, by simp, thin_nil, thin_nil,
              Or.inr ⟨b, hb, hfr, rfl⟩, hb,
              hleft thin_nil (List.append_nil _).symm hb12'.1,
              fun _ => hright hb12'.2 (Or.inl ⟨[], thin_nil, (List.nil_append _).symm⟩)⟩⟩,
          ⟨hturnmem, hbd'⟩, by rw [hw]; exact hstep⟩
      · -- of types 2, 3 or 4: go on
        obtain ⟨L', P, v, E, S₁, hP, hE, hL', ⟨m', hv⟩, hvlen, hS₁, hS₁len, hturn, hinfo⟩ :=
          turn_general H.base hr H.ih hR.disjoint hR.primitive hR.inv hb hb12 (by omega) hk hZk
            (hmax.left_ne hR hb hN)
        have hzlong : (2 * τ + 1) * b.length ≤ z.length := by
          have h1 : (n : ℚ) * b.length ≤ (x ++ Q ++ z).length + 2 * τ * b.length := by
            exact_mod_cast hc
          have h2 := mul_le_mul_of_nonneg_right hhigh hbq.le
          have : ((2 : ℚ) * τ + 1) * b.length ≤ z.length := by rw [hwq] at h1; linarith
          exact_mod_cast this
        have hS₁S : S₁ <:+ z ++ S₀ := by
          refine List.suffix_of_suffix_length_le hS₁ ?_ (by rw [List.length_append]; omega)
          rw [← hw]; simp only [List.append_assoc]
          exact ⟨x ++ Q, by simp only [List.append_assoc]⟩
        obtain ⟨j, hvj⟩ : ∃ j, IsFracPowOf v ((FreeGroup.invRev b).rotate j) := by
          obtain ⟨j, N', h⟩ := exists_rotate_of_infix_wpow hv
          exact ⟨j, N', h⟩
        have hseam : D.SeamForm n r κ₀ A B L' (P ++ v ++ E) S₁ := by
          refine ⟨(hL'.trans (List.prefix_append _ _)).trans hQ.1, hS₁S.trans hQ.2.1, ?_⟩
          rcases hinfo with ⟨rfl, rfl⟩ | ⟨D₁, hD₁, hLD, hri⟩
          · exact Or.inl (by simpa using hE)
          · have hb12' := hbound v (by omega)
            refine Or.inr ⟨P, v, E, b, rfl, hP, hE,
              Or.inr ⟨_, hR.rotate _ hinvb _, hvj, by rw [List.length_rotate, hblen]⟩, hb,
              hleft hD₁ hLD hb12'.1, fun hv0 => hright hb12'.2 ?_⟩
            rcases hri hv0 with ⟨y, hy, hyS⟩ | ⟨θ, E', j', hθ, hE', hRe⟩
            · refine Or.inr ⟨y, ?_, lt_of_le_of_lt hy.length_le hb₁len, hyS⟩
              have h1 : 1 * b.length ≤ (2 * τ + 1) * b.length := Nat.mul_le_mul_right _ (by omega)
              refine List.suffix_of_suffix_length_le (l₃ := x ++ Q ++ z) ?_
                (List.suffix_append _ _) (by have := hy.length_le; omega)
              rw [hw]; exact hy.trans (List.suffix_append _ _)
            · -- the occurrence has no prolongation
              have hθ0 : θ = [] := by
                refine hmax.eq_nil_right hR hb (k := 0) ⟨E' ++ S₁, ?_⟩ ⟨k + j', ?_⟩
                · rw [hRe, List.append_assoc]
                · rw [List.rotate_zero, hw, wpow_add, List.append_assoc]
                  exact (List.prefix_append_right_inj _).mpr hθ
              exact Or.inl ⟨E', hE', by rw [hRe, hθ0, List.nil_append]⟩
        have hassoc : L' ++ P ++ v ++ E ++ S₁ = L' ++ (P ++ v ++ E) ++ S₁ := by
          simp only [List.append_assoc]
        rw [hw, hturn, hassoc] at hstep hturnmem
        obtain ⟨L'', Q'', S'', h3, h4, h5⟩ := ih L' (P ++ v ++ E) S₁ (by
            have e1 := hL'.length_le
            have e2 := hS₁S.length_le
            simp only [List.length_append] at hlen e2 ⊢; omega)
          (hL₀b.infix hL'.isInfix) (hS.infix hS₁S.isInfix)
          hseam
          (bounded_middle hr hτn hsc hR hP hE hinvb ⟨_, hvj⟩ (by
            rw [hblen]
            by_cases hv0 : v = []
            · rw [hv0]; simp
            · have h1 := hvlen hv0
              have h2 : n * b.length ≤ (k + 2 * τ) * b.length := Nat.mul_le_mul_right _ hk2
              rw [add_mul] at h2
              omega)) hturnmem
        exact ⟨L'', Q'', S'', h3, h4, equiv_trans (by rw [hw]; exact hstep) h5⟩

/- **A semicanonical form of a product**: for semicanonical words `A` and `B` there are a prefix
`L` of `A`, a suffix `S` of `B` and a middle part `Q` such that `L Q S` is semicanonical and equal
to `A B` modulo the relators of ranks at most `r`; the rest of `A` and `B` is described by the free
cancellation in `A B`. -/
theorem RootData.seam_product (H : D.RootData n r) (hn : 584 ≤ n) (hr : 2 ≤ r) {κ₀ : ℚ}
    (hlow : (n : ℚ) / 2 + 2 * τ + 1 ≤ κ₀) (hhigh : κ₀ + 8 * τ + 1 ≤ n) {A B : Word}
    (hA : A ∈ D.Scan r κ₀) (hB : B ∈ D.Scan r κ₀) :
    ∃ L Q S X M₁ M₂, A = L ++ M₁ ++ X ∧ B = FreeGroup.invRev X ++ M₂ ++ S ∧
      FreeGroup.reduce (A ++ B) = L ++ M₁ ++ M₂ ++ S ∧ D.SeamForm n r κ₀ A B L Q S ∧
      L ++ Q ++ S ∈ D.Scan r (κ₀ + 4 * τ) ∧ D.Equiv n r (A ++ B) (L ++ Q ++ S) := by
  have hr1 := H.ih (r - 1) (by omega) le_rfl
  have hR := H.roots r (by omega) le_rfl
  have hτ0 : (0 : ℚ) ≤ τ := by positivity
  obtain ⟨A', B', X, D₁, D₂, D₃, htri, hA', hB', hred, hcan⟩ := hr1.triangle A hA.1 B hB.1
  have hAA' : A' <:+: A := ⟨[], D₁ ++ X, by rw [hA']; simp⟩
  have hBB' : B' <:+: B := ⟨FreeGroup.invRev X ++ D₂, [], by rw [hB']; simp⟩
  obtain ⟨L, Q, S, h3, h4, h5⟩ := H.seam hn hr hlow hhigh (A := A') (B := B') _ A' D₃ B' le_rfl
    (hA.2.infix hAA') (hB.2.infix hBB')
    ⟨List.prefix_refl _, List.suffix_refl _, Or.inl htri.thin_three⟩
    ((hR.bounded (by omega) htri.2.2.1).mono (by linarith))
    (by rw [← hcan]; exact can_mem H.base (r - 1) H.ih _)
  have h3' := h3.mono (A' := A) (B' := B) ⟨D₁ ++ X, by rw [hA', List.append_assoc]⟩
    ⟨FreeGroup.invRev X ++ D₂, hB'.symm⟩
  obtain ⟨⟨x, rfl⟩, ⟨z, rfl⟩, -⟩ := h3
  refine ⟨L, Q, S, X, x ++ D₁, D₂ ++ z, by rw [hA']; simp only [List.append_assoc],
    by rw [hB']; simp only [List.append_assoc], by rw [hred]; simp only [List.append_assoc], h3',
    h4,
    equiv_trans ?_ h5⟩
  rw [← hcan]
  exact equiv_mono (Nat.sub_le r 1) (equiv_symm (equiv_can H.base H.ih hr1 _))

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
