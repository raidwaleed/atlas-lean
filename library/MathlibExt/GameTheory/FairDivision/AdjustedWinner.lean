/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot
import Mathlib.Tactic

/-!
# Adjusted winner for two parties

Two parties `A` and `B` divide finitely many divisible goods `γ`. Party `A` gives good `g` the
points `a g` and party `B` the points `b g`. A division `s : γ → ℝ` gives `A` the share `s g` of
good `g` and `B` the rest; `A`'s utility is `∑ g, a g * s g` and `B`'s is `∑ g, b g * (1 - s g)`.

* `ratio p q g`: the ratio `p g / q g` in `WithTop ℝ`, equal to `⊤` when `q g = 0`.
* `transfer p q l s`: the transfer phase, walking the list `l` of goods.
* `adjustedWinner a b lA lB`: the adjusted winner division, with `lA` and `lB` the orders in
  which `A`'s and `B`'s goods are handed over.
* `adjustedWinner_spec`: for nonnegative points summing to `100` for each party, and lists `lA`
  and `lB` that enumerate once each the goods with `b g ≤ a g` and the goods with `a g < b g`, in
  nondecreasing order of `ratio a b` and of `ratio b a`, the division has shares in `[0, 1]`, is
  equitable, gives each party at least `50` points, is Pareto efficient among all divisions, and
  splits at most one good.

## References

* S. J. Brams, A. D. Taylor, *Fair Division: From Cake-Cutting to Dispute Resolution*, Cambridge
  University Press (1996) (not read; unverified).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.AdjustedWinner

open Finset

variable {γ : Type*}

/-- **Ratio of two point values, `⊤` when the second is zero.** For point functions $p, q$ on
goods, the ratio of good $g$ is $p(g)/q(g)$ in `WithTop ℝ` when $q(g) \neq 0$, and $\top$ when
$q(g) = 0$ (whatever $p(g)$ is). Intermediate step of the adjusted winner guarantees
`adjustedWinner_spec`. -/
def ratio (p q : γ → ℝ) (g : γ) : WithTop ℝ :=
  if q g = 0 then ⊤ else ((p g / q g : ℝ) : WithTop ℝ)

/-- **The transfer phase of the adjusted winner procedure.** The giver values goods by $p$ and holds
the share $s(g)$ of each good $g$; the taker values them by $q$ and holds $1 - s(g)$. The goods of
the list $l$ are visited in order. At a good $g$, let $s'$ be $s$ with $s'(g) = 0$ (all of $g$ to
the taker) and $d = \sum_h p(h)s'(h) - \sum_h q(h)(1 - s'(h))$. If $d \ge 0$, the phase continues
with $s'$ on the rest of the list; otherwise it sets the giver's share of $g$ to $-d/(p(g) + q(g))$
in $s$ and stops. With the empty list it returns $s$. No condition is put on the list or on $s$: a
good listed twice is visited again if the phase gets that far, and the formula is used whatever
$s(g)$ is (with Lean's convention $x/0 = 0$). Intermediate step of the adjusted winner guarantees
`adjustedWinner_spec`. -/
def transfer [Fintype γ] [DecidableEq γ] (p q : γ → ℝ) : List γ → (γ → ℝ) → γ → ℝ
  | [], s => s
  | g :: l, s =>
    if 0 ≤ ∑ h, p h * Function.update s g 0 h - ∑ h, q h * (1 - Function.update s g 0 h) then
      transfer p q l (Function.update s g 0)
    else Function.update s g
      (-(∑ h, p h * Function.update s g 0 h - ∑ h, q h * (1 - Function.update s g 0 h)) /
        (p g + q g))

/-- **The adjusted winner division.** Party $A$ values goods by $a$, party $B$ by $b$. First each
good goes to the party giving it more points, ties to $A$: $s_0(g) = 1$ if $b(g) \le a(g)$ and $0$
otherwise. If both utilities under $s_0$ are equal, the result is $s_0$. If $A$'s is larger, the
result is `transfer a b lA s₀` ($A$ gives goods to $B$ along `lA`). If $B$'s is larger, it is
$1 - t$ where $t$ is `transfer b a lB (1 - s₀)` ($B$ gives goods to $A$ along `lB`). The lists are
arbitrary here; `adjustedWinner_spec` proves the guarantees for nonnegative points summing to `100`
for each party when `lA` lists exactly the goods with $b(g) \le a(g)$ and `lB` exactly those with
$a(g) < b(g)$, each good once, with `lA` in nondecreasing order of `ratio a b` and `lB` in
nondecreasing order of `ratio b a`. Intermediate step of the adjusted winner guarantees
`adjustedWinner_spec`. -/
def adjustedWinner [Fintype γ] [DecidableEq γ] (a b : γ → ℝ) (lA lB : List γ) : γ → ℝ :=
  if ∑ g, a g * (if b g ≤ a g then (1 : ℝ) else 0) =
      ∑ g, b g * (1 - if b g ≤ a g then (1 : ℝ) else 0) then
    fun g => if b g ≤ a g then 1 else 0
  else if ∑ g, b g * (1 - if b g ≤ a g then (1 : ℝ) else 0) <
      ∑ g, a g * (if b g ≤ a g then (1 : ℝ) else 0) then
    transfer a b lA (fun g => if b g ≤ a g then 1 else 0)
  else fun g => 1 - transfer b a lB (fun h => 1 - if b h ≤ a h then 1 else 0) g

/-! ### Private lemmas -/

private def gap [Fintype γ] (p q s : γ → ℝ) : ℝ := ∑ h, p h * s h - ∑ h, q h * (1 - s h)

private def IsPO [Fintype γ] (p q s : γ → ℝ) : Prop :=
  ¬ ∃ s' : γ → ℝ, (∀ g, s' g ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ g, p g * s g ≤ ∑ g, p g * s' g ∧
    ∑ g, q g * (1 - s g) ≤ ∑ g, q g * (1 - s' g) ∧
    (∑ g, p g * s g < ∑ g, p g * s' g ∨ ∑ g, q g * (1 - s g) < ∑ g, q g * (1 - s' g))

private lemma sum_mul_update [Fintype γ] [DecidableEq γ] (c s : γ → ℝ) (g : γ) (x : ℝ) :
    ∑ h, c h * Function.update s g x h = ∑ h, c h * s h + c g * (x - s g) := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single g]
  · simp; ring
  · intro h _ hne; simp [Function.update_of_ne hne]
  · simp

private lemma gap_eq [Fintype γ] (p q s : γ → ℝ) :
    gap p q s = ∑ h, (p h + q h) * s h - ∑ h, q h := by
  simp only [gap, mul_sub, mul_one, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib]
  ring

private lemma gap_update [Fintype γ] [DecidableEq γ] (p q s : γ → ℝ) (g : γ) (x : ℝ) :
    gap p q (Function.update s g x) = gap p q s + (x - s g) * (p g + q g) := by
  rw [gap_eq, gap_eq, sum_mul_update]; ring

private lemma transfer_cons [Fintype γ] [DecidableEq γ] (p q : γ → ℝ) (g : γ) (l : List γ)
    (s : γ → ℝ) :
    transfer p q (g :: l) s = if 0 ≤ gap p q (Function.update s g 0) then
      transfer p q l (Function.update s g 0)
    else Function.update s g (-gap p q (Function.update s g 0) / (p g + q g)) := rfl

private lemma ratio_le_of_fin {p q : γ → ℝ} {g h : γ} (hq : ∀ x, 0 ≤ q x) (hg : q g ≠ 0)
    (hr : ratio p q h ≤ ratio p q g) : p h * q g ≤ p g * q h := by
  unfold ratio at hr
  simp only [hg, ↓reduceIte] at hr
  by_cases hh : q h = 0
  · simp only [hh, ↓reduceIte] at hr; exact absurd hr (by simp)
  · simp only [hh, ↓reduceIte, WithTop.coe_le_coe] at hr
    rw [ div_le_div_iff₀ (lt_of_le_of_ne (hq h) (Ne.symm hh))
      (lt_of_le_of_ne (hq g) (Ne.symm hg))] at hr
    exact hr

private lemma ratio_ge_of_fin {p q : γ → ℝ} {g h : γ} (hq : ∀ x, 0 ≤ q x) (hg : q g ≠ 0)
    (hr : ratio p q g ≤ ratio p q h) : q h = 0 ∨ p g * q h ≤ p h * q g := by
  unfold ratio at hr
  simp only [hg, ↓reduceIte] at hr
  by_cases hh : q h = 0
  · exact Or.inl hh
  · right
    simp only [hh, ↓reduceIte, WithTop.coe_le_coe] at hr
    rw [div_le_div_iff₀ (lt_of_le_of_ne (hq g) (Ne.symm hg))
      (lt_of_le_of_ne (hq h) (Ne.symm hh))] at hr
    exact hr

private lemma ratio_top {p q : γ → ℝ} {g h : γ} (hg : q g = 0)
    (hr : ratio p q g ≤ ratio p q h) : q h = 0 := by
  unfold ratio at hr
  simp only [hg, ↓reduceIte, top_le_iff] at hr
  by_contra hh
  simp only [hh, ↓reduceIte] at hr
  exact WithTop.coe_ne_top hr

private lemma transfer_spec [Fintype γ] [DecidableEq γ] (p q : γ → ℝ) :
    ∀ (l : List γ) (s : γ → ℝ), l.Nodup →
    l.Pairwise (fun g h => ratio p q g ≤ ratio p q h) → (∀ h ∈ l, s h = 1) → 0 ≤ gap p q s →
    (∀ h ∉ l, transfer p q l s h = s h) ∧
    (((∀ h ∈ l, transfer p q l s h = 0) ∧ 0 ≤ gap p q (transfer p q l s)) ∨
     ∃ g ∈ l, transfer p q l s g ∈ Set.Icc (0 : ℝ) 1 ∧ gap p q (transfer p q l s) = 0 ∧
       ∀ h ∈ l, h ≠ g → (transfer p q l s h = 0 ∧ ratio p q h ≤ ratio p q g) ∨
         (transfer p q l s h = 1 ∧ ratio p q g ≤ ratio p q h))
  | [], s, _, _, _, hg => ⟨fun _ _ => rfl, Or.inl ⟨by simp, hg⟩⟩
  | g :: l, s, nd, srt, h1, hgap => by
    rw [List.nodup_cons] at nd
    rw [List.pairwise_cons] at srt
    have hsg : s g = 1 := h1 g (by simp)
    by_cases hd : 0 ≤ gap p q (Function.update s g 0)
    · rw [transfer_cons]; simp only [hd, ↓reduceIte]
      have h1' : ∀ h ∈ l, Function.update s g 0 h = 1 := fun h hh => by
        rw [Function.update_of_ne (by rintro rfl; exact nd.1 hh)]; exact h1 h (by simp [hh])
      obtain ⟨I1, I2⟩ := transfer_spec p q l _ nd.2 srt.2 h1' hd
      have hgv : transfer p q l (Function.update s g 0) g = 0 := by
        rw [I1 g nd.1]; simp
      refine ⟨fun h hh => ?_, ?_⟩
      · simp only [List.mem_cons, not_or] at hh
        rw [I1 h hh.2, Function.update_of_ne hh.1]
      rcases I2 with ⟨hz, hg⟩ | ⟨g', hg'l, hI, h0, hr⟩
      · refine Or.inl ⟨fun h hh => ?_, hg⟩
        rcases List.mem_cons.1 hh with rfl | hh
        · exact hgv
        · exact hz h hh
      · refine Or.inr ⟨g', List.mem_cons_of_mem _ hg'l, hI, h0, fun h hh hne => ?_⟩
        rcases List.mem_cons.1 hh with rfl | hh
        · exact Or.inl ⟨hgv, srt.1 g' hg'l⟩
        · exact hr h hh hne
    · rw [transfer_cons]; simp only [hd, ↓reduceIte]
      have hd' := gap_update p q s g 0
      rw [hsg] at hd'
      have hpos : 0 < p g + q g := by linarith [not_le.1 hd]
      have ht0 : 0 ≤ -gap p q (Function.update s g 0) / (p g + q g) :=
        div_nonneg (by linarith [not_le.1 hd]) hpos.le
      have ht1 : -gap p q (Function.update s g 0) / (p g + q g) ≤ 1 := by
        rw [div_le_one hpos]; linarith
      refine ⟨fun h hh => ?_, Or.inr ⟨g, by simp, ?_, ?_, fun h hh hne => ?_⟩⟩
      · simp only [List.mem_cons, not_or] at hh
        rw [Function.update_of_ne hh.1]
      · simp [ht0, ht1]
      · rw [gap_update, hsg]
        have : -gap p q (Function.update s g 0) / (p g + q g) * (p g + q g) =
            -gap p q (Function.update s g 0) := div_mul_cancel₀ _ hpos.ne'
        linarith
      · rcases List.mem_cons.1 hh with rfl | hh
        · exact absurd rfl hne
        · refine Or.inr ⟨?_, srt.1 h hh⟩
          rw [Function.update_of_ne hne]; exact h1 h (by simp [hh])

private lemma po_of_weights [Fintype γ] {p q s : γ → ℝ} (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q)
    (hc : ∀ h, (0 < Q * p h - P * q h → s h = 1) ∧ (Q * p h - P * q h < 0 → s h = 0)) :
    IsPO p q s := by
  rintro ⟨s', hs', h1, h2, h3⟩
  have key : ∑ h, (Q * p h - P * q h) * (s' h - s h) ≤ 0 := by
    refine Finset.sum_nonpos (fun h _ => ?_)
    rcases lt_trichotomy (Q * p h - P * q h) 0 with hn | hz | hp
    · rw [(hc h).2 hn]; exact mul_nonpos_of_nonpos_of_nonneg hn.le (by linarith [(hs' h).1])
    · rw [hz, zero_mul]
    · rw [(hc h).1 hp]; exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith [(hs' h).2])
  have eq : Q * (∑ h, p h * s' h - ∑ h, p h * s h) +
      P * (∑ h, q h * (1 - s' h) - ∑ h, q h * (1 - s h)) =
      ∑ h, (Q * p h - P * q h) * (s' h - s h) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun h _ => by ring)
  have e1 := mul_nonneg hQ.le (sub_nonneg.2 h1)
  have e2 := mul_nonneg hP.le (sub_nonneg.2 h2)
  rcases h3 with h3 | h3
  · have := mul_pos hQ (sub_pos.2 h3); linarith
  · have := mul_pos hP (sub_pos.2 h3); linarith

private lemma sum_le_of_icc [Fintype γ] {p s : γ → ℝ} (hp : ∀ h, 0 ≤ p h)
    (hs : ∀ h, s h ∈ Set.Icc (0 : ℝ) 1) :
    ∑ h, p h * s h ≤ ∑ h, p h ∧ ∑ h, p h * (1 - s h) ≤ ∑ h, p h :=
  ⟨Finset.sum_le_sum (fun h _ => mul_le_of_le_one_right (hp h) (hs h).2),
    Finset.sum_le_sum (fun h _ => mul_le_of_le_one_right (hp h) (by linarith [(hs h).1]))⟩

private lemma core [Fintype γ] [DecidableEq γ] (p q s0 : γ → ℝ) (l : List γ)
    (hp : ∀ h, 0 ≤ p h) (hq : ∀ h, 0 ≤ q h)
    (hp100 : ∑ h, p h = 100) (hq100 : ∑ h, q h = 100) (nd : l.Nodup)
    (srt : l.Pairwise (fun g h => ratio p q g ≤ ratio p q h))
    (hin : ∀ h ∈ l, s0 h = 1 ∧ q h ≤ p h) (hout : ∀ h ∉ l, s0 h = 0 ∧ p h ≤ q h)
    (hgap : 0 ≤ gap p q s0) :
    (∀ h, transfer p q l s0 h ∈ Set.Icc (0 : ℝ) 1) ∧ gap p q (transfer p q l s0) = 0 ∧
      IsPO p q (transfer p q l s0) ∧
      {h | 0 < transfer p q l s0 h ∧ transfer p q l s0 h < 1}.Subsingleton := by
  obtain ⟨F1, F2⟩ := transfer_spec p q l s0 nd srt (fun h hh => (hin h hh).1) hgap
  set s := transfer p q l s0 with hs
  rcases F2 with ⟨hz, hg⟩ | ⟨g, hgl, hgI, hgap0, hrest⟩
  · exfalso
    have h0 : ∀ h, s h = 0 := fun h => by
      by_cases hh : h ∈ l
      · exact hz h hh
      · rw [F1 h hh]; exact (hout h hh).1
    have : gap p q s = -100 := by
      simp only [gap, h0, mul_zero, sub_zero, mul_one, Finset.sum_const_zero, hq100]; ring
    linarith
  have vals : ∀ h, h ≠ g → s h = 0 ∨ s h = 1 := by
    intro h hne
    by_cases hl : h ∈ l
    · rcases hrest h hl hne with ⟨e, _⟩ | ⟨e, _⟩
      · exact Or.inl e
      · exact Or.inr e
    · rw [F1 h hl]; exact Or.inl (hout h hl).1
  have hI : ∀ h, s h ∈ Set.Icc (0 : ℝ) 1 := by
    intro h
    by_cases hhg : h = g
    · rw [hhg]; exact hgI
    · rcases vals h hhg with e | e <;> simp [e]
  refine ⟨hI, hgap0, ?_, ?_⟩
  · have hqg := (hin g hgl).2
    by_cases hq0 : q g = 0
    · have held : ∀ h, q h * s h = 0 := by
        intro h
        by_cases hhg : h = g
        · rw [hhg, hq0, zero_mul]
        by_cases hl : h ∈ l
        · rcases hrest h hl hhg with ⟨e, _⟩ | ⟨_, hr⟩
          · rw [e, mul_zero]
          · rw [ratio_top hq0 hr, zero_mul]
        · rw [F1 h hl, (hout h hl).1, mul_zero]
      have hT : ∑ h, q h * (1 - s h) = 100 := by
        simp only [mul_sub, mul_one, held, hq100, sub_zero]
      have hG : ∑ h, p h * s h = 100 := by
        have := hgap0; simp only [gap] at this; linarith
      rintro ⟨s', hs', h1, h2, h3⟩
      have b1 := (sum_le_of_icc hp hs').1
      have b2 := (sum_le_of_icc hq hs').2
      rcases h3 with h3 | h3 <;> linarith
    · have hqpos : 0 < q g := lt_of_le_of_ne (hq g) (Ne.symm hq0)
      have hppos : 0 < p g := lt_of_lt_of_le hqpos hqg
      have selfz : q g * p g - p g * q g = 0 := by ring
      refine po_of_weights (p g) (q g) hppos hqpos (fun h => ⟨fun hc => ?_, fun hc => ?_⟩)
      · by_cases hhg : h = g
        · rw [hhg, selfz] at hc; exact absurd hc (lt_irrefl 0)
        by_cases hl : h ∈ l
        · rcases hrest h hl hhg with ⟨_, hr⟩ | ⟨e, _⟩
          · have := ratio_le_of_fin hq hq0 hr; linarith
          · exact e
        · exfalso
          have := mul_le_mul_of_nonneg_left (hout h hl).2 hqpos.le
          have := mul_le_mul_of_nonneg_right hqg (hq h)
          linarith
      · by_cases hhg : h = g
        · rw [hhg, selfz] at hc; exact absurd hc (lt_irrefl 0)
        by_cases hl : h ∈ l
        · rcases hrest h hl hhg with ⟨e, _⟩ | ⟨_, hr⟩
          · exact e
          · exfalso
            rcases ratio_ge_of_fin hq hq0 hr with h0 | h0
            · rw [h0, mul_zero, sub_zero] at hc
              linarith [mul_nonneg hqpos.le (hp h)]
            · linarith
        · rw [F1 h hl]; exact (hout h hl).1
  · intro x hx y hy
    have hxg : x = g := by
      by_contra hne; rcases vals x hne with e | e <;> simp [e] at hx
    have hyg : y = g := by
      by_contra hne; rcases vals y hne with e | e <;> simp [e] at hy
    rw [hxg, hyg]

private lemma isPO_swap [Fintype γ] {a b t : γ → ℝ} (hpo : IsPO b a t) :
    IsPO a b (fun g => 1 - t g) := by
  rintro ⟨s', hs', h1, h2, h3⟩
  simp only [sub_sub_cancel] at h1 h2 h3
  apply hpo
  refine ⟨fun g => 1 - s' g, fun g => ⟨by linarith [(hs' g).2], by linarith [(hs' g).1]⟩,
    ?_, ?_, ?_⟩ <;> simp only [sub_sub_cancel]
  · exact h2
  · exact h1
  · exact h3.symm

private lemma finish [Fintype γ] {a b s : γ → ℝ} (ha100 : ∑ g, a g = 100) (hb100 : ∑ g, b g = 100)
    (hs : ∀ g, s g ∈ Set.Icc (0 : ℝ) 1) (heq : ∑ g, a g * s g = ∑ g, b g * (1 - s g))
    (hpo : IsPO a b s) (hsplit : {g | 0 < s g ∧ s g < 1}.Subsingleton) :
    (∀ g, s g ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ g, a g * s g = ∑ g, b g * (1 - s g) ∧
      50 ≤ ∑ g, a g * s g ∧ 50 ≤ ∑ g, b g * (1 - s g) ∧
      (¬ ∃ s' : γ → ℝ, (∀ g, s' g ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ g, a g * s g ≤ ∑ g, a g * s' g ∧
        ∑ g, b g * (1 - s g) ≤ ∑ g, b g * (1 - s' g) ∧
        (∑ g, a g * s g < ∑ g, a g * s' g ∨ ∑ g, b g * (1 - s g) < ∑ g, b g * (1 - s' g))) ∧
      {g | 0 < s g ∧ s g < 1}.Subsingleton := by
  have h50 : 50 ≤ ∑ g, a g * s g := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    apply hpo
    have eA : ∑ g, a g * (1 - s g) = 100 - ∑ g, a g * s g := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ha100]
    have eB : ∑ g, b g * (1 - (1 - s g)) = 100 - ∑ g, b g * (1 - s g) := by
      simp only [sub_sub_cancel, mul_sub, mul_one, Finset.sum_sub_distrib, hb100]
    refine ⟨fun g => 1 - s g, fun g => ⟨by linarith [(hs g).2], by linarith [(hs g).1]⟩,
      ?_, ?_, Or.inl ?_⟩ <;> simp only [eA, eB] <;> linarith
  exact ⟨hs, heq, h50, heq ▸ h50, hpo, hsplit⟩

/-! ### The guarantees -/

/-- **Adjusted winner guarantees for two parties.** Let parties $A$ and $B$ give the finitely many
divisible goods $g$ points $a(g), b(g) \ge 0$ with $\sum_g a(g) = \sum_g b(g) = 100$. Let `lA` list
each good with $b(g) \le a(g)$ ($A$'s goods after the first step, ties to $A$) exactly once and no
other good, in nondecreasing order of `ratio a b` ($a(g)/b(g)$, or $\top$ when $b(g) = 0$), and let
`lB` list each good with $a(g) < b(g)$ exactly once and no other good, in nondecreasing order of
`ratio b a`. Then the division $s$ = `adjustedWinner a b lA lB` gives shares $s(g) \in [0,1]$ and

1. is equitable: $\sum_g a(g)s(g) = \sum_g b(g)(1 - s(g))$;
2. gives each party at least $50$ points by its own valuation;
3. is Pareto efficient among all divisions: no $s' \in [0,1]^\gamma$ gives both parties at least
   as many points and one of them more;
4. splits at most one good: at most one $g$ has $0 < s(g) < 1$. -/
theorem adjustedWinner_spec [Fintype γ] [DecidableEq γ] (a b : γ → ℝ)
    (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g)
    (ha100 : ∑ g, a g = 100) (hb100 : ∑ g, b g = 100) (lA lB : List γ)
    (hA : ∀ g, g ∈ lA ↔ b g ≤ a g) (hB : ∀ g, g ∈ lB ↔ a g < b g)
    (hAnd : lA.Nodup) (hBnd : lB.Nodup)
    (hAs : lA.Pairwise (fun g h => ratio a b g ≤ ratio a b h))
    (hBs : lB.Pairwise (fun g h => ratio b a g ≤ ratio b a h)) :
    let s := adjustedWinner a b lA lB
    (∀ g, s g ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ g, a g * s g = ∑ g, b g * (1 - s g) ∧
      50 ≤ ∑ g, a g * s g ∧ 50 ≤ ∑ g, b g * (1 - s g) ∧
      (¬ ∃ s' : γ → ℝ, (∀ g, s' g ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ g, a g * s g ≤ ∑ g, a g * s' g ∧
        ∑ g, b g * (1 - s g) ≤ ∑ g, b g * (1 - s' g) ∧
        (∑ g, a g * s g < ∑ g, a g * s' g ∨ ∑ g, b g * (1 - s g) < ∑ g, b g * (1 - s' g))) ∧
      {g | 0 < s g ∧ s g < 1}.Subsingleton := by
  intro s
  dsimp only [s]
  unfold adjustedWinner
  split_ifs with h1 h2
  · refine finish ha100 hb100 (fun g => ?_) h1 ?_ ?_
    · by_cases h : b g ≤ a g <;> simp [h]
    · refine po_of_weights 1 1 one_pos one_pos (fun h => ⟨fun hc => ?_, fun hc => ?_⟩)
      · have : b h ≤ a h := by linarith
        simp [this]
      · have : ¬ b h ≤ a h := by intro e; linarith
        simp [this]
    · intro x hx
      by_cases h : b x ≤ a x <;> simp [h] at hx
  · have hin : ∀ h ∈ lA, (if b h ≤ a h then (1 : ℝ) else 0) = 1 ∧ b h ≤ a h := fun h hh => by
      have := (hA h).1 hh; exact ⟨by simp [this], this⟩
    have hout : ∀ h ∉ lA, (if b h ≤ a h then (1 : ℝ) else 0) = 0 ∧ a h ≤ b h := fun h hh => by
      have : a h < b h := not_le.1 (fun e => hh ((hA h).2 e))
      exact ⟨by simp [not_le.2 this], this.le⟩
    have hgap : 0 ≤ gap a b (fun g => if b g ≤ a g then 1 else 0) := by
      change 0 ≤ ∑ g, a g * (if b g ≤ a g then (1 : ℝ) else 0) -
        ∑ g, b g * (1 - if b g ≤ a g then (1 : ℝ) else 0)
      linarith
    obtain ⟨c1, c2, c3, c4⟩ := core a b _ lA ha hb ha100 hb100 hAnd hAs hin hout hgap
    refine finish ha100 hb100 c1 ?_ c3 c4
    simp only [gap] at c2; linarith
  · have hlt : ∑ g, a g * (if b g ≤ a g then (1 : ℝ) else 0) <
        ∑ g, b g * (1 - if b g ≤ a g then (1 : ℝ) else 0) :=
      lt_of_le_of_ne (not_lt.1 h2) h1
    have hin : ∀ h ∈ lB, (1 - if b h ≤ a h then (1 : ℝ) else 0) = 1 ∧ a h ≤ b h :=
      fun h hh => by
        have := (hB h).1 hh; exact ⟨by simp [not_le.2 this], this.le⟩
    have hout : ∀ h ∉ lB, (1 - if b h ≤ a h then (1 : ℝ) else 0) = 0 ∧ b h ≤ a h :=
      fun h hh => by
        have : b h ≤ a h := not_lt.1 (fun e => hh ((hB h).2 e))
        exact ⟨by simp [this], this⟩
    have hgap : 0 ≤ gap b a (fun g => 1 - if b g ≤ a g then 1 else 0) := by
      change 0 ≤ ∑ g, b g * (1 - if b g ≤ a g then (1 : ℝ) else 0) -
        ∑ g, a g * (1 - (1 - if b g ≤ a g then (1 : ℝ) else 0))
      simp only [sub_sub_cancel]
      linarith
    obtain ⟨c1, c2, c3, c4⟩ := core b a _ lB hb ha hb100 ha100 hBnd hBs hin hout hgap
    refine finish ha100 hb100 (fun g => ⟨by linarith [(c1 g).2], by linarith [(c1 g).1]⟩) ?_
      (isPO_swap c3) ?_
    · simp only [gap] at c2
      simp only [sub_sub_cancel]
      linarith
    · intro x hx y hy
      simp only [Set.mem_ofPred_eq] at hx hy
      exact c4 (show _ ∧ _ from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        (show _ ∧ _ from ⟨by linarith [hy.2], by linarith [hy.1]⟩)

end MathlibExt.GameTheory.FairDivision.AdjustedWinner
