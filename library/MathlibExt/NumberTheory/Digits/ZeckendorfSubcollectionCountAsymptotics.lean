/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.NumberTheory.Digits.ZeckendorfPeriodicBlocks
public import MathlibExt.NumberTheory.Digits.ZeckendorfSubcollection
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Set.Nat
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionFundamentalSequenceDivRpowTendsto

/-!
# Asymptotics of the count of a periodic Zeckendorf subcollection

Let $E \subsetneq \tilde E$ be the periodic Zeckendorf collections of two lists of natural numbers
of length at least $2$ with nonzero first entries, and let $z(x)$ be the number of natural numbers
below $x$ that a fundamental sequence of $\tilde E$ represents by elements of $E$. The theorem
`exists_isEquivalent_subcollectionCount` states that, as $x \to \infty$,
$z(x) \sim x^\gamma \Phi(\{\log_{\tilde\varphi} x\})$ for some $0 < \gamma < 1$, some
$\tilde\varphi > 1$ and some continuous $\Phi : \mathbb R \to \mathbb R$ that is differentiable
almost everywhere on $(0, 1)$. Its docstring names the source of the statement; the proof is
formalised here.
-/

namespace MetaMathlibExt

namespace ZeckendorfCountAsymptotics

open Filter Topology Finset

/-! ### Words read from the top digit -/

/-- The word `μ (n - 1), …, μ 0` can be read from state `s`: in state `s` the next digit is at most
`a s`, and the state moves to `s + 1` after the digit `a s` and to `0` after a smaller one. -/
private def Reads (a μ : ℕ → ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n + 1, s => μ n ≤ a s ∧ Reads a μ n (if μ n = a s then s + 1 else 0)

/-- The value of the word `μ (n - 1), …, μ 0` for the weights `W`. -/
private noncomputable def val (W : ℕ → ℝ) (μ : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (μ i : ℝ) * W i

/-- The number of words of length `n` that can be read from state `s`, by its recursion on the first
digit. -/
private def count (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, s => a s * count a n 0 + count a n (s + 1)

/-- Positive weights for which every word `μ (n - 1), …, μ 0` that can be read from state `0` has
value below the weight at `n`. -/
private def Good (a : ℕ → ℕ) (W : ℕ → ℝ) : Prop :=
  (∀ n, 0 < W n) ∧ ∀ n μ, Reads a μ n 0 → val W μ n < W n

variable {a μ ν : ℕ → ℕ} {W W₁ W₂ : ℕ → ℝ} {n s k : ℕ}

private theorem reads_congr (h : ∀ i < n, μ i = ν i) : Reads a μ n s ↔ Reads a ν n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [Reads, h n n.lt_succ_self, ih fun i hi => h i (hi.trans n.lt_succ_self)]

private theorem reads_zero (h : ∀ i < n, μ i = 0) : Reads a μ n s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    exact ⟨h n n.lt_succ_self ▸ Nat.zero_le _, ih fun i hi => h i (hi.trans n.lt_succ_self)⟩

/-- Leading zeros do not change whether a word can be read from state `0`. -/
private theorem reads_extend (ha : 0 < a 0) (h : ∀ i, n ≤ i → μ i = 0) :
    Reads a μ (n + k) 0 ↔ Reads a μ n 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, Reads, h (n + k) (Nat.le_add_right n k), ite_eq_right ha.ne]
    exact ⟨fun hr => ih.mp hr.2, fun hr => ⟨Nat.zero_le _, ih.mpr hr⟩⟩

/-- Appending `k` zeros at the low end keeps a word readable. -/
private theorem reads_shift (hμ : ∀ i, ν (i + k) = μ i) (h0 : ∀ i < k, ν i = 0)
    (h : Reads a μ n s) : Reads a ν (n + k) s := by
  induction n generalizing s with
  | zero => exact reads_zero (by simpa using h0)
  | succ n ih =>
    rw [Nat.succ_add_eq_add_succ, Nat.add_succ, Reads, hμ]
    exact ⟨h.1, ih h.2⟩

private theorem val_succ (W : ℕ → ℝ) (μ : ℕ → ℕ) (n : ℕ) :
    val W μ (n + 1) = val W μ n + μ n * W n :=
  sum_range_succ _ _

private theorem val_congr (h : ∀ i < n, μ i = ν i) : val W μ n = val W ν n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

private theorem val_nonneg (hW : ∀ n, 0 < W n) (μ : ℕ → ℕ) (n : ℕ) : 0 ≤ val W μ n :=
  sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hW i).le

/-- If the bounds `B n s` are consistent with reading one digit, then `B n s` bounds the values of
the words of length `n` read from state `s`. -/
private theorem val_lt {B : ℕ → ℕ → ℝ} (hW : ∀ n, 0 < W n) (hB : ∀ n s, 0 < B n s)
    (hstep : ∀ n s, a s * W n + B n (s + 1) ≤ B (n + 1) s) (hlast : ∀ n, B n 0 ≤ W n)
    (h : Reads a μ n s) : val W μ n < B n s := by
  induction n generalizing s with
  | zero => simpa [val] using hB 0 s
  | succ n ih =>
    obtain ⟨hle, hr⟩ := h
    rw [val_succ]
    refine lt_of_lt_of_le ?_ (hstep n s)
    split_ifs at hr with heq
    · rw [heq]
      linarith [ih hr]
    · have h1 : (μ n : ℝ) + 1 ≤ a s := by exact_mod_cast lt_of_le_of_ne hle heq
      nlinarith [ih hr, hlast n, hW n, hB n (s + 1)]

private theorem good_of_bounds {B : ℕ → ℕ → ℝ} (hW : ∀ n, 0 < W n) (hB : ∀ n s, 0 < B n s)
    (hstep : ∀ n s, a s * W n + B n (s + 1) ≤ B (n + 1) s) (hlast : ∀ n, B n 0 ≤ W n) :
    Good a W :=
  ⟨hW, fun n _ h => (val_lt hW hB hstep hlast h).trans_le (hlast n)⟩

/-- Two readable words of the same length either agree or are ordered in the same way by all good
weights. -/
private theorem compare_words (hμ : Reads a μ n s) (hν : Reads a ν n s) :
    (∀ i < n, μ i = ν i) ∨ (∀ W, Good a W → val W μ n < val W ν n) ∨
      ∀ W, Good a W → val W ν n < val W μ n := by
  -- a smaller digit at the top decides the order
  have key : ∀ {μ ν : ℕ → ℕ} {n s : ℕ}, Reads a μ (n + 1) s → Reads a ν (n + 1) s → μ n < ν n →
      ∀ W, Good a W → val W μ (n + 1) < val W ν (n + 1) := by
    intro μ ν n s hμ hν hlt W hW
    have hr := hμ.2
    rw [ite_eq_right (hlt.trans_le hν.1).ne] at hr
    have h1 : (μ n : ℝ) + 1 ≤ ν n := by exact_mod_cast hlt
    rw [val_succ, val_succ]
    nlinarith [hW.2 n μ hr, hW.1 n, val_nonneg hW.1 ν n]
  induction n generalizing s with
  | zero => exact Or.inl fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rcases lt_trichotomy (μ n) (ν n) with hlt | heq | hgt
    · exact Or.inr (Or.inl (key hμ hν hlt))
    · have hν' := hν.2
      rw [← heq] at hν'
      rcases ih hμ.2 hν' with h | h | h
      · exact Or.inl fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h i) fun e => e ▸ heq
      · exact Or.inr (Or.inl fun W hW => by
          rw [val_succ, val_succ, heq]; exact add_lt_add_left (h W hW) _)
      · exact Or.inr (Or.inr fun W hW => by
          rw [val_succ, val_succ, heq]; exact add_lt_add_left (h W hW) _)
    · exact Or.inr (Or.inr (key hν hμ hgt))

/-- Good weights order the readable words of one length in the same way. -/
private theorem val_lt_val (h₁ : Good a W₁) (h₂ : Good a W₂) (hμ : Reads a μ n s)
    (hν : Reads a ν n s) (h : val W₁ μ n < val W₁ ν n) : val W₂ μ n < val W₂ ν n := by
  rcases compare_words hμ hν with heq | hlt | hgt
  · exact absurd h (val_congr heq).not_lt
  · exact hlt _ h₂
  · exact absurd h (hgt _ h₁).not_gt

/-- Every `x` with `0 ≤ x < B n s` lies above the value of a word of length `n` read from state `s`
by less than some `B 0 t`. -/
private theorem exists_val_le {B : ℕ → ℕ → ℝ} (hW : ∀ n, 0 < W n)
    (hstep : ∀ n s, B (n + 1) s ≤ a s * W n + B n (s + 1)) (hlast : ∀ n, W n ≤ B n 0)
    {x : ℝ} (hx : 0 ≤ x) (hxB : x < B n s) :
    ∃ μ, Reads a μ n s ∧ val W μ n ≤ x ∧ ∃ t, x < val W μ n + B 0 t := by
  induction n generalizing s x with
  | zero => exact ⟨0, trivial, by simpa [val] using hx, s, by simpa [val] using hxB⟩
  | succ n ih =>
    -- put the digit `d` in front of a word that approximates the remainder
    have glue (d : ℕ) (hd : d ≤ a s) (hdx : d * W n ≤ x)
        (hlt : x - d * W n < B n (if d = a s then s + 1 else 0)) :
        ∃ μ, Reads a μ (n + 1) s ∧ val W μ (n + 1) ≤ x ∧ ∃ t, x < val W μ (n + 1) + B 0 t := by
      obtain ⟨μ, hμ, hle, t, ht⟩ := ih (sub_nonneg.mpr hdx) hlt
      let ν : ℕ → ℕ := fun i => if i < n then μ i else d
      have hν : ∀ i < n, ν i = μ i := fun i hi => ite_eq_left hi
      have hνn : ν n = d := ite_eq_right (lt_irrefl n)
      have hval : val W ν (n + 1) = val W μ n + d * W n := by rw [val_succ, val_congr hν, hνn]
      refine ⟨ν, ⟨hνn ▸ hd, ?_⟩, by linarith, t, by linarith⟩
      rw [hνn]
      exact (reads_congr hν).mpr hμ
    by_cases hbig : a s * W n ≤ x
    · exact glue (a s) le_rfl hbig (by rw [ite_eq_left rfl]; linarith [hstep n s])
    · push Not at hbig
      have hfl := Nat.floor_le (div_nonneg hx (hW n).le)
      have hfl' := Nat.lt_floor_add_one (x / W n)
      rw [le_div_iff₀ (hW n)] at hfl
      rw [div_lt_iff₀ (hW n)] at hfl'
      have hd : ⌊x / W n⌋₊ < a s := by
        rw [Nat.floor_lt (div_nonneg hx (hW n).le), div_lt_iff₀ (hW n)]
        exact hbig
      refine glue _ hd.le hfl ?_
      rw [ite_eq_right hd.ne]
      linarith [hlast n]

private theorem count_pos (a : ℕ → ℕ) (n s : ℕ) : 0 < count a n s := by
  induction n generalizing s with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.add_pos_right _ (ih _)

private theorem count_strictMono (ha : 0 < a 0) : StrictMono fun n => count a n 0 :=
  strictMono_nat_of_lt_succ fun n => by
    have h1 := count_pos a n 1
    have h2 := Nat.le_mul_of_pos_left (count a n 0) ha
    change _ < a 0 * count a n 0 + count a n (0 + 1)
    rw [zero_add]
    omega

private theorem good_count (a : ℕ → ℕ) : Good a fun n => count a n 0 :=
  good_of_bounds (B := fun n s => count a n s) (fun n => by exact_mod_cast count_pos a n 0)
    (fun n s => by exact_mod_cast count_pos a n s) (fun n s => by simp [count]) fun n => le_rfl

/-! ### Readable words and the periodic collection -/

/-- The periodic digit sequence of the list `L`. -/
private def dig (L : List ℕ) (s : ℕ) : ℕ := L.getD (s % L.length) 0

private theorem dig_zero_pos {L : List ℕ} (he : L.getD 0 0 ≠ 0) : 0 < dig L 0 := by
  simpa [dig] using Nat.pos_of_ne_zero he

private theorem theta_eq (L : List ℕ) (m i : ℕ) :
    periodicTheta L m i = if i < m then dig L (m - 1 - i) else 0 :=
  periodicTheta_apply L m i

private abbrev Block := (ℕ →₀ ℕ) × ℕ × ℕ

private abbrev Apart (b c : Block) : Prop := b.2.2 ≤ c.2.1 ∨ c.2.2 ≤ b.2.1

/-- At an index outside all blocks the sum of the blocks vanishes. -/
private theorem sum_blocks_eq_zero {L : List ℕ} {bs : List Block} {i : ℕ}
    (hb : ∀ b ∈ bs, IsLBlock L b.1 b.2.1 b.2.2) (hi : ∀ b ∈ bs, i ∉ Set.Ico b.2.1 b.2.2) :
    (bs.map Prod.fst).sum i = 0 := by
  induction bs with
  | nil => rfl
  | cons c bs ih =>
    rw [List.forall_mem_cons] at hb hi
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, hb.1.digit_zero hi.1, ih hb.2 hi.2]

/-- Inside one of the pairwise disjoint blocks the sum of the blocks is that block. -/
private theorem sum_blocks_apply {L : List ℕ} {bs : List Block} {b : Block} {i : ℕ}
    (hb : ∀ b ∈ bs, IsLBlock L b.1 b.2.1 b.2.2) (hp : bs.Pairwise Apart) (hmem : b ∈ bs)
    (hi : i ∈ Set.Ico b.2.1 b.2.2) : (bs.map Prod.fst).sum i = b.1 i := by
  induction bs with
  | nil => exact absurd hmem List.not_mem_nil
  | cons c bs ih =>
    rw [List.forall_mem_cons] at hb
    obtain ⟨hc, hp⟩ := List.pairwise_cons.mp hp
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply]
    have hi1 := hi.1
    have hi2 := hi.2
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [sum_blocks_eq_zero hb.2 fun d hd hid => ?_, add_zero]
      have := hc d hd
      have := hid.1
      have := hid.2
      omega
    · rw [ih hb.2 hp hmem, hb.1.digit_zero fun hic => ?_, zero_add]
      have := hc b hmem
      have := hic.1
      have := hic.2
      omega

/-- Every element of the periodic collection is a readable word. -/
private theorem reads_of_mem {L : List ℕ} (he : L.getD 0 0 ≠ 0) {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ periodicZeckendorfCollection L) (n : ℕ) (hn : ∀ i, n ≤ i → μ i = 0) :
    Reads (dig L) μ n 0 := by
  obtain ⟨bs, hb, hp, rfl⟩ := hμ
  let : Std.Symm Apart := ⟨fun _ _ h => h.symm⟩
  have ha := dig_zero_pos he
  -- the state at `n` is the number of digits above `n` in the block that crosses `n`, if any
  have key : ∀ n s, ((s = 0 ∧ ∀ b ∈ bs, b.2.2 ≤ n ∨ n ≤ b.2.1) ∨
      ∃ b ∈ bs, b.2.1 < n ∧ n < b.2.2 ∧ s = b.2.2 - n) →
      Reads (dig L) (bs.map Prod.fst).sum n s := by
    intro n
    induction n with
    | zero => exact fun _ _ => trivial
    | succ n ih =>
      intro s h
      have inside (b : Block) (hmem : b ∈ bs) (hlo : b.2.1 ≤ n) (hm : n < b.2.2)
          (hs : s = b.2.2 - (n + 1)) : Reads (dig L) (bs.map Prod.fst).sum (n + 1) s := by
        have hθ : periodicTheta L b.2.2 n = dig L s := by
          rw [theta_eq, ite_eq_left hm, hs, Nat.sub_sub, Nat.add_comm 1 n]
        rw [Reads, sum_blocks_apply hb hp hmem ⟨hlo, hm⟩]
        rcases hlo.lt_or_eq with hlt | heq
        · rw [(hb b hmem).digit_eq hlt, hθ, ite_eq_left rfl]
          exact ⟨le_rfl, ih _ (Or.inr ⟨b, hmem, hlt, hm, by omega⟩)⟩
        · rcases Nat.eq_zero_or_pos n with rfl | hn
          · exact ⟨hθ ▸ heq ▸ (hb b hmem).first_digit_le, trivial⟩
          · have hlt : b.1 n < dig L s := hθ ▸ heq ▸ (hb b hmem).first_digit_lt (heq ▸ hn)
            rw [ite_eq_right hlt.ne]
            refine ⟨hlt.le, ih 0 (Or.inl ⟨rfl, fun c hc => ?_⟩)⟩
            by_cases hbc : b = c
            · exact Or.inr (hbc ▸ heq.ge)
            · have := hp.forall hmem hc hbc
              have := (hb c hc).2.1
              omega
      rcases h with ⟨rfl, h⟩ | ⟨b, hmem, hlo, hm, hs⟩
      · by_cases hex : ∃ b ∈ bs, n ∈ Set.Ico b.2.1 b.2.2
        · obtain ⟨b, hmem, hlo, hm⟩ := hex
          have := h b hmem
          exact inside b hmem hlo hm (by omega)
        · push Not at hex
          rw [Reads, sum_blocks_eq_zero hb hex, ite_eq_right ha.ne]
          refine ⟨Nat.zero_le _, ih 0 (Or.inl ⟨rfl, fun c hc => ?_⟩)⟩
          have := h c hc
          have := hex c hc
          rw [Set.mem_Ico] at this
          omega
      · exact inside b hmem (Nat.le_of_lt_succ hlo) (Nat.lt_of_succ_lt hm) hs
  -- far above all blocks the state is `0`
  obtain ⟨m, hm⟩ : ∃ m, ∀ b ∈ bs, b.2.2 ≤ m :=
    ⟨(bs.map fun b => b.2.2).sum, fun b hmem =>
      List.le_sum_of_mem (List.mem_map_of_mem hmem)⟩
  have hr := key (n + m) 0 (Or.inl ⟨rfl, fun b hmem => Or.inl ((hm b hmem).trans (by omega))⟩)
  exact (reads_extend ha hn).mp hr

/-- Every readable word is in the periodic collection. -/
private theorem mem_of_reads {L : List ℕ} {μ : ℕ →₀ ℕ} {n : ℕ} (hn : ∀ i, n ≤ i → μ i = 0)
    (h : Reads (dig L) μ n 0) : μ ∈ periodicZeckendorfCollection L := by
  -- a word read from state `s` continues the maximal block that has `s` digits above it
  have key : ∀ n s, ∀ μ : ℕ →₀ ℕ, (∀ i, n ≤ i → μ i = periodicTheta L (n + s) i) →
      Reads (dig L) μ n s → ∃ bs : List Block,
        (∀ b ∈ bs, IsLBlock L b.1 b.2.1 b.2.2 ∧ b.2.2 ≤ n + s) ∧ bs.Pairwise Apart ∧
          μ = (bs.map Prod.fst).sum := by
    intro n
    induction n with
    | zero =>
      intro s μ hμ _
      have heq : μ = periodicTheta L s := Finsupp.ext fun i => by
        simpa using hμ i (Nat.zero_le i)
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact ⟨[], by simp, List.Pairwise.nil, heq.trans (by simp [periodicTheta])⟩
      · exact ⟨[(μ, 0, s)], by simpa using ⟨hs, hs, Or.inl ⟨rfl, heq⟩⟩,
          List.pairwise_singleton _ _, by simp⟩
    | succ n ih =>
      rintro s μ hμ ⟨hle, hr⟩
      have hθ : periodicTheta L (n + 1 + s) n = dig L s := by
        rw [theta_eq, ite_eq_left (by omega), show n + 1 + s - 1 - n = s by omega]
      split_ifs at hr with heq
      · rw [show n + 1 + s = n + (s + 1) by omega] at hμ hθ ⊢
        refine ih (s + 1) μ (fun i hi => ?_) hr
        rcases hi.eq_or_lt with rfl | hlt
        · rw [heq, hθ]
        · exact hμ i hlt
      · obtain ⟨bs, hbs, hp, hsum⟩ := ih 0 (μ.filter (· < n))
          (fun i hi => by simp [theta_eq, not_lt.mpr hi])
          ((reads_congr fun i hi => by simp [hi]).mpr hr)
        have hblock : IsLBlock L (μ.filter (n ≤ ·)) n (n + 1 + s) := by
          refine ⟨by omega, by omega, Or.inr ⟨?_, ?_, ?_⟩⟩
          · ext i
            by_cases hi : n < i
            · simp [hi, hi.le, hμ i hi]
            · simp [hi]
          · simpa [hθ] using lt_of_le_of_ne hle heq
          · ext i
            by_cases hi : i < n
            · simp [hi, not_le.mpr hi]
            · simp [hi]
        refine ⟨(μ.filter (n ≤ ·), n, n + 1 + s) :: bs, List.forall_mem_cons.mpr
          ⟨⟨hblock, le_rfl⟩, fun b hb => ⟨(hbs b hb).1, (hbs b hb).2.trans (by omega)⟩⟩,
          List.pairwise_cons.mpr ⟨fun b hb => Or.inr (hbs b hb).2, hp⟩, ?_⟩
        rw [List.map_cons, List.sum_cons, ← hsum]
        simpa only [not_lt, add_comm] using (μ.filter_add_filter_not (· < n)).symm
  obtain ⟨bs, hbs, hp, hsum⟩ := key n 0 μ (fun i hi => by
    rw [hn i hi, theta_eq, ite_eq_right (by omega)]) h
  exact ⟨bs, fun b hb => (hbs b hb).1, hp, hsum⟩

/-! ### Real weights and the fundamental sequences -/

/-- The value of a coefficient function for the real weights `W`. -/
private noncomputable def ev (W : ℕ → ℝ) (μ : ℕ →₀ ℕ) : ℝ := μ.sum fun i d => (d : ℝ) * W i

private theorem ev_eq_val {μ : ℕ →₀ ℕ} (hn : ∀ i, n ≤ i → μ i = 0) : ev W μ = val W μ n :=
  Finsupp.sum_of_support_subset μ (fun i hi => mem_range.mpr <| not_le.mp fun h =>
    Finsupp.mem_support_iff.mp hi (hn i h)) _ (by simp)

private theorem cast_eval (H : ℕ → ℕ) (μ : ℕ →₀ ℕ) :
    (zeckendorfEval H μ : ℝ) = ev (fun i => H i) μ := by
  simp [zeckendorfEval, ev, Finsupp.sum]

private theorem exists_bound (μ : ℕ →₀ ℕ) : ∃ n, ∀ i, n ≤ i → μ i = 0 := by
  obtain ⟨m, hm⟩ := μ.support.bddAbove
  exact ⟨m + 1, fun i hi => Finsupp.notMem_support_iff.mp fun h => by have := hm h; omega⟩

private theorem exists_bound_pair (μ ν : ℕ →₀ ℕ) :
    ∃ n, (∀ i, n ≤ i → μ i = 0) ∧ ∀ i, n ≤ i → ν i = 0 := by
  obtain ⟨m, hm⟩ := exists_bound μ
  obtain ⟨n, hn⟩ := exists_bound ν
  exact ⟨max m n, fun i hi => hm i (le_of_max_le_left hi), fun i hi => hn i (le_of_max_le_right hi)⟩

/-- A word of length `n` as a coefficient function. -/
private theorem exists_finsupp (μ : ℕ → ℕ) (n : ℕ) :
    ∃ ν : ℕ →₀ ℕ, (∀ i < n, ν i = μ i) ∧ ∀ i, n ≤ i → ν i = 0 :=
  ⟨Finsupp.onFinset (range n) (fun i => if i < n then μ i else 0) fun i hi =>
    mem_range.mpr (by_contra fun h => hi (ite_eq_right h)),
    fun i hi => by simp [hi], fun i hi => by simp [not_lt.mpr hi]⟩

private theorem exists_mem_of_reads {L : List ℕ} (h : Reads (dig L) μ n 0) :
    ∃ ν ∈ periodicZeckendorfCollection L, (∀ i, n ≤ i → ν i = 0) ∧ (∀ i < n, ν i = μ i) ∧
      ∀ W, ev W ν = val W μ n := by
  obtain ⟨ν, hν, hn⟩ := exists_finsupp μ n
  exact ⟨ν, mem_of_reads hn ((reads_congr hν).mpr h), hn, hν,
    fun W => (ev_eq_val hn).trans (val_congr hν)⟩

private theorem Good.of_subset {L L' : List ℕ} (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊆ periodicZeckendorfCollection L')
    (h : Good (dig L') W) : Good (dig L) W := by
  refine ⟨h.1, fun n μ hμ => ?_⟩
  obtain ⟨ν, hν, hn, hνμ, -⟩ := exists_mem_of_reads hμ
  exact h.2 n μ ((reads_congr hνμ).mp (reads_of_mem he' (hsub hν) n hn))

/-- Good weights order the periodic collection in the same way. -/
private theorem ev_lt_ev {L : List ℕ} (he : L.getD 0 0 ≠ 0) (h₁ : Good (dig L) W₁)
    (h₂ : Good (dig L) W₂) {μ ν : ℕ →₀ ℕ} (hμ : μ ∈ periodicZeckendorfCollection L)
    (hν : ν ∈ periodicZeckendorfCollection L) (h : ev W₁ μ < ev W₁ ν) : ev W₂ μ < ev W₂ ν := by
  obtain ⟨n, hm, hn⟩ := exists_bound_pair μ ν
  rw [ev_eq_val hm, ev_eq_val hn] at h ⊢
  exact val_lt_val h₁ h₂ (reads_of_mem he hμ n hm) (reads_of_mem he hν n hn) h

/-- Every natural number below the number of readable words is the value of one of them, when the
weights are these numbers of words. -/
private theorem exists_val_count_eq {x : ℕ} (hx : x < count a n s) :
    ∃ μ, Reads a μ n s ∧ val (fun i => count a i 0) μ n = x := by
  obtain ⟨μ, hμ, hle, t, hlt⟩ := exists_val_le (a := a) (B := fun n s => count a n s)
    (W := fun i => count a i 0) (fun n => by exact_mod_cast count_pos a n 0)
    (fun n s => by simp [count]) (fun n => le_rfl) (Nat.cast_nonneg x) (Nat.cast_lt.mpr hx)
  refine ⟨μ, hμ, ?_⟩
  have hv : val (fun i => count a i 0) μ n = (∑ i ∈ range n, μ i * count a i 0 : ℕ) := by
    simp [val]
  rw [hv] at hle hlt ⊢
  simp only [count, Nat.cast_one] at hlt
  norm_cast at hle hlt ⊢
  omega

private theorem bijOn_count {L : List ℕ} (he : L.getD 0 0 ≠ 0) :
    Set.BijOn (zeckendorfEval fun n => count (dig L) n 0) (periodicZeckendorfCollection L)
      Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, fun μ hμ ν hν h => ?_, fun x _ => ?_⟩
  · obtain ⟨n, hm, hn⟩ := exists_bound_pair μ ν
    have h' : ev (fun n => count (dig L) n 0) μ = ev (fun n => count (dig L) n 0) ν := by
      rw [← cast_eval (fun n => count (dig L) n 0), h, cast_eval]
    rw [ev_eq_val hm, ev_eq_val hn] at h'
    rcases compare_words (reads_of_mem he hμ n hm) (reads_of_mem he hν n hn) with heq | hlt | hgt
    · exact Finsupp.ext fun i =>
        (lt_or_ge i n).elim (heq i) fun hi => (hm i hi).trans (hn i hi).symm
    · exact absurd h' (hlt _ (good_count _)).ne
    · exact absurd h' (hgt _ (good_count _)).ne'
  · obtain ⟨μ, hμ, hval⟩ := exists_val_count_eq (a := dig L) (s := 0) (n := x + 1)
      ((Nat.lt_succ_self x).trans_le ((count_strictMono (dig_zero_pos he)).le_apply))
    obtain ⟨ν, hν, -, -, hev⟩ := exists_mem_of_reads hμ
    refine ⟨ν, hν, ?_⟩
    have := cast_eval (fun n => count (dig L) n 0) ν
    rw [hev, hval] at this
    exact_mod_cast this

private theorem single_mem {L : List ℕ} (he : L.getD 0 0 ≠ 0) (n : ℕ) :
    Finsupp.single n 1 ∈ periodicZeckendorfCollection L :=
  mem_of_reads (n := n + 1) (fun i hi => Finsupp.single_eq_of_ne (by omega))
    ⟨by rw [Finsupp.single_eq_same]; exact dig_zero_pos he,
      reads_zero fun i hi => Finsupp.single_eq_of_ne hi.ne⟩

private theorem eval_single (H : ℕ → ℕ) (n : ℕ) : zeckendorfEval H (Finsupp.single n 1) = H n := by
  simp [zeckendorfEval]

/-- The weights of a fundamental sequence count the readable words. -/
private theorem weight_eq_count {L : List ℕ} (he : L.getD 0 0 ≠ 0) {H : ℕ → ℕ}
    (hmono : StrictMono H)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ) (n : ℕ) :
    H n = count (dig L) n 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hval (μ : ℕ → ℕ) : val (fun i => H i) μ n = val (fun i => count (dig L) i 0) μ n :=
      sum_congr rfl fun i hi => by simp only [ih i (mem_range.mp hi)]
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨μ, hμ, heq⟩ := hbij.surjOn (Set.mem_univ (count (dig L) n 0))
      have hn (i : ℕ) (hi : n ≤ i) : μ i = 0 := by
        by_contra hne
        have h1 := Finsupp.single_le_sum μ (g := fun i d => d * H i) (fun _ _ => Nat.zero_le _) i
        simp only [Finsupp.sum_single_index, zero_mul] at h1
        have h2 := Nat.le_mul_of_pos_left (H i) (Nat.pos_of_ne_zero hne)
        have h3 := hmono.monotone hi
        change _ = _ at heq
        rw [zeckendorfEval] at heq
        omega
      have h := (good_count (dig L)).2 n μ (reads_of_mem he hμ n hn)
      rw [← hval, ← ev_eq_val hn, ← cast_eval, heq] at h
      exact lt_irrefl _ h
    · by_contra! hlt
      obtain ⟨μ, hμ, hv⟩ := exists_val_count_eq hlt
      obtain ⟨ν, hν, hn, -, hev⟩ := exists_mem_of_reads hμ
      have heq : zeckendorfEval H ν = zeckendorfEval H (Finsupp.single n 1) := by
        have h := cast_eval H ν
        rw [hev, hval, hv] at h
        rw [eval_single]
        exact_mod_cast h
      have h0 := hn n le_rfl
      rw [hbij.injOn hν (single_mem he n) heq, Finsupp.single_eq_same] at h0
      exact one_ne_zero h0

/-- For weights `H` that are good for `L`, the count of the periodic collection of `L` below the
value of one of its elements `μ` is the value of `μ` for the numbers of readable words. -/
private theorem subcollectionCount_eval {L : List ℕ} (he : L.getD 0 0 ≠ 0) {H : ℕ → ℕ}
    (hgood : Good (dig L) fun n => H n) {μ : ℕ →₀ ℕ} (hμ : μ ∈ periodicZeckendorfCollection L) :
    subcollectionCount (periodicZeckendorfCollection L) H (zeckendorfEval H μ) =
      zeckendorfEval (fun n => count (dig L) n 0) μ := by
  set G : ℕ → ℕ := fun n => count (dig L) n 0 with hG
  have hG' : Good (dig L) fun n => G n := good_count _
  have hiff {ν ξ : ℕ →₀ ℕ} (hν : ν ∈ periodicZeckendorfCollection L)
      (hξ : ξ ∈ periodicZeckendorfCollection L) :
      zeckendorfEval H ν < zeckendorfEval H ξ ↔ zeckendorfEval G ν < zeckendorfEval G ξ := by
    rw [← Nat.cast_lt (α := ℝ), ← Nat.cast_lt (α := ℝ), cast_eval, cast_eval, cast_eval, cast_eval]
    exact ⟨ev_lt_ev he hgood hG' hν hξ, ev_lt_ev he hG' hgood hν hξ⟩
  have hbij := bijOn_count he
  let S : Set (ℕ →₀ ℕ) := {ν ∈ periodicZeckendorfCollection L |
    zeckendorfEval G ν < zeckendorfEval G μ}
  have h1 : Set.BijOn (zeckendorfEval G) S (Set.Iio (zeckendorfEval G μ)) :=
    ⟨fun ν hν => hν.2, hbij.injOn.mono fun ν hν => hν.1, fun x hx => by
      obtain ⟨ν, hν, rfl⟩ := hbij.surjOn (Set.mem_univ x)
      exact ⟨ν, ⟨hν, hx⟩, rfl⟩⟩
  have h2 : Set.BijOn (zeckendorfEval H) S {n : ℕ | (n : ℝ) < (zeckendorfEval H μ : ℕ) ∧
      ∃ ν ∈ periodicZeckendorfCollection L, zeckendorfEval H ν = n} := by
    refine ⟨fun ν hν => ⟨Nat.cast_lt.mpr ((hiff hν.1 hμ).mpr hν.2), ν, hν.1, rfl⟩, ?_, ?_⟩
    · intro ν hν ξ hξ heq
      rcases lt_trichotomy (zeckendorfEval G ν) (zeckendorfEval G ξ) with h | h | h
      · exact absurd heq ((hiff hν.1 hξ.1).mpr h).ne
      · exact hbij.injOn hν.1 hξ.1 h
      · exact absurd heq ((hiff hξ.1 hν.1).mpr h).ne'
    · rintro x ⟨hx, ν, hν, rfl⟩
      exact ⟨ν, ⟨hν, (hiff hν hμ).mp (Nat.cast_lt.mp hx)⟩, rfl⟩
  rw [subcollectionCount, ← h2.ncard_eq, h1.ncard_eq, Set.ncard_Iio_nat]

/-! ### Appending zeros -/

/-- The coefficient function with `k` zeros appended at the low end. -/
private noncomputable def shift (k : ℕ) (μ : ℕ →₀ ℕ) : ℕ →₀ ℕ := μ.mapDomain (· + k)

private theorem ev_shift (W : ℕ → ℝ) (k : ℕ) (μ : ℕ →₀ ℕ) :
    ev W (shift k μ) = ev (fun i => W (i + k)) μ :=
  Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])

private theorem shift_mem {L : List ℕ} (he : L.getD 0 0 ≠ 0) {μ : ℕ →₀ ℕ}
    (hμ : μ ∈ periodicZeckendorfCollection L) (k : ℕ) :
    shift k μ ∈ periodicZeckendorfCollection L := by
  obtain ⟨n, hn⟩ := exists_bound μ
  have hk (i : ℕ) : shift k μ (i + k) = μ i :=
    Finsupp.mapDomain_apply_of_injective (add_left_injective k) μ i
  refine mem_of_reads (n := n + k) (fun i hi => ?_)
    (reads_shift hk (fun i hi => ?_) (reads_of_mem he hμ n hn))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ i by omega)
    rw [hk, hn j (by omega)]
  · exact Finsupp.mapDomain_of_notMem_range μ i (by rintro ⟨j, rfl⟩; simp at hi)

/-! ### Geometric weights -/

/-- The limit of `count a n s / count a n 0` when `count a n 0` is asymptotic to a multiple of
`φ ^ n` (`tendsto_count`), by its recursion on `s`. -/
private noncomputable def mass (a : ℕ → ℕ) (φ : ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => φ * mass a φ s - a s

private theorem tendsto_count {φ α : ℝ} (hφ : 0 < φ)
    (h : Tendsto (fun n => (count a n 0 : ℝ) / φ ^ n) atTop (𝓝 α)) (s : ℕ) :
    Tendsto (fun n => (count a n s : ℝ) / φ ^ n) atTop (𝓝 (α * mass a φ s)) := by
  induction s with
  | zero => simpa [mass] using h
  | succ s ih =>
    have h1 := (((tendsto_add_atTop_iff_nat 1).mpr ih).const_mul φ).sub (h.const_mul (a s : ℝ))
    rw [show φ * (α * mass a φ s) - a s * α = α * mass a φ (s + 1) by rw [mass]; ring] at h1
    refine h1.congr fun n => ?_
    have hn : (count a (n + 1) s : ℝ) = a s * count a n 0 + count a n (s + 1) := by
      rw [count]; push_cast; rfl
    rw [hn]
    field_simp
    ring

private theorem dig_add_length (L : List ℕ) (s : ℕ) : dig L (s + L.length) = dig L s := by
  simp [dig]

private theorem count_add_length (L : List ℕ) (n s : ℕ) :
    count (dig L) n (s + L.length) = count (dig L) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [count, count, dig_add_length, Nat.add_right_comm, ih]

/-- If the number of readable words of length `n` is asymptotic to `α φ ^ n`, then the powers of
`φ` are good weights, and their values on the periodic collection have bounded gaps. -/
private theorem geometric_weights {L : List ℕ} (he : L.getD 0 0 ≠ 0) {φ α : ℝ} (hφ : 1 < φ)
    (hα : α ≠ 0) (h : Tendsto (fun n => (count (dig L) n 0 : ℝ) / φ ^ n) atTop (𝓝 α)) :
    Good (dig L) (φ ^ ·) ∧ ∃ K, ∀ x, 0 ≤ x → ∃ μ ∈ periodicZeckendorfCollection L,
      ev (φ ^ ·) μ ≤ x ∧ x < ev (φ ^ ·) μ + K := by
  have hφ0 : 0 < φ := zero_lt_one.trans hφ
  have hlen : 0 < L.length := by
    by_contra h0
    simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)] at he
  have hper : Function.Periodic (mass (dig L) φ) L.length := fun s =>
    mul_left_cancel₀ hα <| tendsto_nhds_unique
      ((tendsto_count hφ0 h (s + L.length)).congr fun n => by rw [count_add_length])
      (tendsto_count hφ0 h s)
  -- backwards from a multiple of the period, where the mass is `1`
  have hback (s j : ℕ) (hj : 0 < mass (dig L) φ (s + j)) : 0 < mass (dig L) φ s := by
    induction j with
    | zero => exact hj
    | succ j ih =>
      refine ih (pos_of_mul_pos_right (a := φ) ?_ hφ0.le)
      have h1 : mass (dig L) φ (s + j + 1) = φ * mass (dig L) φ (s + j) - dig L (s + j) := rfl
      have h2 : (0 : ℝ) ≤ dig L (s + j) := Nat.cast_nonneg _
      rw [← add_assoc, h1] at hj
      linarith
  have hpos (s : ℕ) : 0 < mass (dig L) φ s := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right s hlen)
    have h1 := hper.nsmul s 0
    rw [zero_add, smul_eq_mul, hj] at h1
    exact hback s j (h1 ▸ one_pos)
  obtain ⟨K, hK⟩ := ((range L.length).image (mass (dig L) φ)).exists_le
  have hbound (s : ℕ) : mass (dig L) φ s ≤ K := by
    rw [← hper.map_mod_nat]
    exact hK _ (mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt s hlen)))
  have hstep (n s : ℕ) : dig L s * φ ^ n + mass (dig L) φ (s + 1) * φ ^ n =
      mass (dig L) φ s * φ ^ (n + 1) := by
    rw [mass]; ring
  refine ⟨good_of_bounds (B := fun n s => mass (dig L) φ s * φ ^ n) (fun n => pow_pos hφ0 n)
    (fun n s => mul_pos (hpos s) (pow_pos hφ0 n)) (fun n s => (hstep n s).le)
    fun n => (one_mul _).le, K, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hφ
  obtain ⟨μ, hμ, hle, t, hlt⟩ := exists_val_le (a := dig L) (n := n) (s := 0)
    (B := fun n s => mass (dig L) φ s * φ ^ n) (W := (φ ^ ·)) (fun n => pow_pos hφ0 n)
    (fun n s => (hstep n s).ge) (fun n => (one_mul _).ge) hx (by simpa [mass] using hn)
  obtain ⟨ν, hν, -, -, hev⟩ := exists_mem_of_reads hμ
  refine ⟨ν, hν, (hev _).trans_le hle, ?_⟩
  rw [hev]
  simp only [pow_zero, mul_one] at hlt
  exact hlt.trans_le (add_le_add_right (hbound t) _)

private theorem tendsto_ev_shift {φ α : ℝ} (hφ : 0 < φ)
    (h : Tendsto (fun n => W n / φ ^ n) atTop (𝓝 α)) (μ : ℕ →₀ ℕ) :
    Tendsto (fun k => ev W (shift k μ) / φ ^ k) atTop (𝓝 (α * ev (φ ^ ·) μ)) := by
  have h1 : Tendsto (fun k => ∑ i ∈ μ.support, (μ i : ℝ) * φ ^ i * (W (k + i) / φ ^ (k + i)))
      atTop (𝓝 (∑ i ∈ μ.support, (μ i : ℝ) * φ ^ i * α)) :=
    tendsto_finsetSum _ fun i _ => ((tendsto_add_atTop_iff_nat i).mpr h).const_mul _
  rw [show α * ev (φ ^ ·) μ = ∑ i ∈ μ.support, (μ i : ℝ) * φ ^ i * α by
    rw [ev, Finsupp.sum, mul_comm, sum_mul]]
  refine h1.congr fun k => ?_
  rw [ev_shift, ev, Finsupp.sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm k i, pow_add]
  field_simp

/-- Every `y > 0` lies strictly between the values in base `ψ` of two elements of the periodic
collection whose values in base `φ` differ by at most `2 K + 1`. -/
private theorem exists_bracket {L : List ℕ} (he : L.getD 0 0 ≠ 0) {φ ψ K : ℝ} (hφ : 1 < φ)
    (hφψ : φ ≤ ψ) (h₁ : Good (dig L) (φ ^ ·)) (h₂ : Good (dig L) (ψ ^ ·))
    (hK : ∀ x, 0 ≤ x → ∃ μ ∈ periodicZeckendorfCollection L,
      ev (φ ^ ·) μ ≤ x ∧ x < ev (φ ^ ·) μ + K) {y : ℝ} (hy : 0 < y) :
    ∃ μ ∈ periodicZeckendorfCollection L, ∃ ν ∈ periodicZeckendorfCollection L,
      ev (ψ ^ ·) μ < y ∧ y < ev (ψ ^ ·) ν ∧ ev (φ ^ ·) ν ≤ ev (φ ^ ·) μ + (2 * K + 1) := by
  have hle (μ : ℕ →₀ ℕ) : ev (φ ^ ·) μ ≤ ev (ψ ^ ·) μ := sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hφ.le) hφψ i) (Nat.cast_nonneg _)
  let T : Set ℝ := ev (φ ^ ·) '' {μ ∈ periodicZeckendorfCollection L | ev (ψ ^ ·) μ < y}
  have hbdd : BddAbove T := ⟨y, by rintro _ ⟨μ, hμ, rfl⟩; exact (hle μ).trans hμ.2.le⟩
  have h0 : (0 : ℝ) ∈ T := ⟨0, ⟨⟨[], by simp⟩, by simpa [ev] using hy⟩, by simp [ev]⟩
  have hT : 0 ≤ sSup T := le_csSup hbdd h0
  obtain ⟨_, ⟨μ, ⟨hμ, hμy⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (sub_one_lt (sSup T))
  have hK0 : 0 < K := by
    obtain ⟨ξ, -, h1, h2⟩ := hK 0 le_rfl
    linarith
  obtain ⟨ξ, hξ, h1, h2⟩ := hK (sSup T + K) (by linarith)
  obtain ⟨ν, hν, h3, h4⟩ := hK (sSup T + 2 * K) (by linarith)
  have hξy : y ≤ ev (ψ ^ ·) ξ := by
    by_contra! hlt'
    linarith [le_csSup hbdd ⟨ξ, ⟨hξ, hlt'⟩, rfl⟩]
  exact ⟨μ, hμ, ν, hν, hμy, hξy.trans_lt (ev_lt_ev he h₁ h₂ hξ hν (by linarith)), by linarith⟩

/-! ### Monotone functions squeezed near every point -/

/-- If every point has, for every `ε > 0`, a neighbourhood on which the monotone functions `f n`
eventually stay in one interval of length `ε`, then they converge pointwise to a continuous monotone
function, and uniformly on `[0, 1]`. -/
private theorem exists_limit {f : ℕ → ℝ → ℝ} (hf : ∀ n, Monotone (f n))
    (h : ∀ t ε : ℝ, 0 < ε → ∃ l : ℝ, ∃ U ∈ 𝓝 t, ∀ᶠ n in atTop, ∀ u ∈ U,
      l ≤ f n u ∧ f n u ≤ l + ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Monotone g ∧ (∀ t, Tendsto (f · t) atTop (𝓝 (g t))) ∧
      ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Set.Icc (0 : ℝ) 1, |f n u - g u| ≤ ε := by
  have hlim (t : ℝ) : ∃ y, Tendsto (f · t) atTop (𝓝 y) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    obtain ⟨l, U, hU, hn⟩ := h t (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hn
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn t (mem_of_mem_nhds hU)
    have h2 := hN N le_rfl t (mem_of_mem_nhds hU)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  choose g hg using hlim
  have hloc (t ε : ℝ) (hε : 0 < ε) : ∃ U ∈ 𝓝 t, (∀ u ∈ U, ∀ v ∈ U, |g u - g v| ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ u ∈ U, |f n u - g u| ≤ ε := by
    obtain ⟨l, U, hU, hn⟩ := h t ε hε
    have hgU (u : ℝ) (hu : u ∈ U) : l ≤ g u ∧ g u ≤ l + ε :=
      ⟨ge_of_tendsto (hg u) (hn.mono fun n h => (h u hu).1),
        le_of_tendsto (hg u) (hn.mono fun n h => (h u hu).2)⟩
    refine ⟨U, hU, fun u hu v hv => ?_, hn.mono fun n h u hu => ?_⟩
    · rw [abs_le]
      constructor <;> linarith [hgU u hu, hgU v hv]
    · rw [abs_le]
      constructor <;> linarith [hgU u hu, h u hu]
  refine ⟨g, continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff'.mpr fun ε hε => ?_,
    fun s t hst => le_of_tendsto_of_tendsto' (hg s) (hg t) fun n => hf n hst, hg,
    fun ε hε => ?_⟩
  · obtain ⟨U, hU, hUg, -⟩ := hloc t (ε / 2) (half_pos hε)
    filter_upwards [hU] with u hu
    exact (hUg u hu t (mem_of_mem_nhds hU)).trans_lt (half_lt_self hε)
  · refine isCompact_Icc.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ u ∈ s, |f n u - g u| ≤ ε)
      (by simp) (fun s t hst ht => ht.mono fun n h u hu => h u (hst hu))
      (fun s t hs ht => (hs.and ht).mono fun n h u hu => hu.elim (h.1 u) (h.2 u)) fun t _ => ?_
    obtain ⟨U, hU, -, hUf⟩ := hloc t ε hε
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hUf⟩

/-! ### The scaled count -/

private theorem subcollectionCount_mono (E : Set (ℕ →₀ ℕ)) (H : ℕ → ℕ) :
    Monotone (subcollectionCount E H) := fun _ y hxy =>
  Set.ncard_le_ncard (fun _ hn => ⟨hn.1.trans_le hxy, hn.2⟩)
    ((Set.finite_Iio ⌈y⌉₊).subset fun _ hn => Nat.lt_ceil.mpr hn.1)

/-- For every `ε > 0`, on some neighbourhood of `t` the count below `ψ ^ (n + u)`, divided by
`φ ^ n`, eventually stays in one interval of length `ε`. -/
private theorem eventually_mem_interval {L : List ℕ} (he : L.getD 0 0 ≠ 0) {H : ℕ → ℕ}
    (hgood : Good (dig L) fun n => H n) {φ ψ α β K : ℝ} (hφ : 1 < φ) (hφψ : φ ≤ ψ) (hα : 0 < α)
    (hβ : 0 < β) (h₁ : Good (dig L) (φ ^ ·)) (h₂ : Good (dig L) (ψ ^ ·))
    (hK : ∀ x, 0 ≤ x → ∃ μ ∈ periodicZeckendorfCollection L,
      ev (φ ^ ·) μ ≤ x ∧ x < ev (φ ^ ·) μ + K)
    (hG : Tendsto (fun n => (count (dig L) n 0 : ℝ) / φ ^ n) atTop (𝓝 α))
    (hH : Tendsto (fun n => (H n : ℝ) / ψ ^ n) atTop (𝓝 β)) (t ε : ℝ) (hε : 0 < ε) :
    ∃ l : ℝ, ∃ U ∈ 𝓝 t, ∀ᶠ n : ℕ in atTop, ∀ u ∈ U,
      l ≤ (subcollectionCount (periodicZeckendorfCollection L) H (ψ ^ ((n : ℝ) + u)) : ℝ) / φ ^ n ∧
      (subcollectionCount (periodicZeckendorfCollection L) H (ψ ^ ((n : ℝ) + u)) : ℝ) / φ ^ n ≤
        l + ε := by
  have hφ0 : 0 < φ := zero_lt_one.trans hφ
  have hψ0 : 0 < ψ := hφ0.trans_le hφψ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((α * (2 * K + 1) + 2) / ε) hφ
  rw [div_lt_iff₀ hε] at hm
  obtain ⟨μ, hμ, ν, hν, hμy, hyν, hgap⟩ := exists_bracket he hφ hφψ h₁ h₂ hK
    (y := ψ ^ (t + m) / β) (div_pos (Real.rpow_pos_of_pos hψ0 _) hβ)
  rw [lt_div_iff₀ hβ, mul_comm] at hμy
  rw [div_lt_iff₀ hβ, mul_comm] at hyν
  obtain ⟨p, hp, hp'⟩ := exists_between hμy
  obtain ⟨q, hq, hq'⟩ := exists_between hyν
  have hcont : Continuous fun u : ℝ => ψ ^ (u + m) :=
    (Real.continuous_const_rpow hψ0.ne').comp (continuous_id.add continuous_const)
  refine ⟨(α * ev (φ ^ ·) μ - 1) / φ ^ m, _,
    hcont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hp' hq), ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat m).eventually
      (((tendsto_ev_shift hψ0 hH μ).eventually_lt_const hp).and
        ((tendsto_ev_shift hψ0 hH ν).eventually_const_lt hq')),
    (tendsto_sub_atTop_nat m).eventually
      (((tendsto_ev_shift hφ0 hG μ).eventually_const_lt (sub_one_lt _)).and
        ((tendsto_ev_shift hφ0 hG ν).eventually_lt_const (lt_add_one _))),
    eventually_ge_atTop m] with n hn hn' hmn u hu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [Nat.add_sub_cancel] at hn hn'
  obtain ⟨h1, h2⟩ := hn
  obtain ⟨h3, h4⟩ := hn'
  have hψk : 0 < ψ ^ k := pow_pos hψ0 k
  have hφk : 0 < φ ^ k := pow_pos hφ0 k
  have hφm : 0 < φ ^ m := pow_pos hφ0 m
  have hpow : ψ ^ (((k + m : ℕ) : ℝ) + u) = ψ ^ (u + m) * ψ ^ k := by
    rw [← Real.rpow_natCast ψ k, ← Real.rpow_add hψ0]
    congr 1
    push_cast
    ring
  have hz (ξ : ℕ →₀ ℕ) (hξ : ξ ∈ periodicZeckendorfCollection L) :
      (subcollectionCount (periodicZeckendorfCollection L) H (ev (fun n => H n) (shift k ξ)) : ℝ) =
        ev (fun n => count (dig L) n 0) (shift k ξ) := by
    rw [← cast_eval, subcollectionCount_eval he hgood (shift_mem he hξ k), cast_eval]
  rw [div_lt_iff₀ hψk] at h1
  rw [lt_div_iff₀ hψk] at h2
  have h5 : ev (fun n => H n) (shift k μ) ≤ ψ ^ (((k + m : ℕ) : ℝ) + u) := by
    rw [hpow]
    exact h1.le.trans (mul_le_mul_of_nonneg_right hu.1.le hψk.le)
  have h6 : ψ ^ (((k + m : ℕ) : ℝ) + u) ≤ ev (fun n => H n) (shift k ν) := by
    rw [hpow]
    exact (mul_le_mul_of_nonneg_right hu.2.le hψk.le).trans h2.le
  have hz' := subcollectionCount_mono (periodicZeckendorfCollection L) H
  have h7 := Nat.cast_le (α := ℝ).mpr (hz' h5)
  have h8 := Nat.cast_le (α := ℝ).mpr (hz' h6)
  rw [hz μ hμ] at h7
  rw [hz ν hν] at h8
  rw [pow_add, ← div_div]
  refine ⟨div_le_div_of_nonneg_right
    (h3.le.trans (div_le_div_of_nonneg_right h7 hφk.le)) hφm.le, ?_⟩
  have h9 := (div_le_div_of_nonneg_right h8 hφk.le).trans h4.le
  rw [div_le_iff₀ hφm, add_mul, div_mul_cancel₀ _ hφm.ne']
  nlinarith

/-- If `h n = α φ ^ n + O(φ ^ (n r))` with `φ > 1` and `r < 1`, then `h n / φ ^ n → α`. -/
private theorem tendsto_div_pow {h : ℕ → ℝ} {φ α r : ℝ} (hφ : 1 < φ) (hr : r < 1)
    (hO : (fun n => h n - α * φ ^ n) =O[atTop] fun n : ℕ => φ ^ ((n : ℝ) * r)) :
    Tendsto (fun n => h n / φ ^ n) atTop (𝓝 α) := by
  have hφ0 : 0 < φ := zero_lt_one.trans hφ
  have h1 : (fun n : ℕ => φ ^ ((n : ℝ) * r)) =o[atTop] fun n : ℕ => φ ^ n := by
    refine (Asymptotics.isLittleO_iff_tendsto fun n hn => absurd hn (pow_pos hφ0 n).ne').mpr ?_
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hφ0.le (r - 1))
      (Real.rpow_lt_one_of_one_lt_of_neg hφ (by linarith))).congr fun n => ?_
    rw [← Real.rpow_mul_natCast hφ0.le, ← Real.rpow_natCast φ n, ← Real.rpow_sub hφ0]
    congr 1
    ring
  have h2 := (hO.trans_isLittleO h1).tendsto_div_nhds_zero.add_const α
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  have := (pow_pos hφ0 n).ne'
  field_simp
  ring

end ZeckendorfCountAsymptotics

open ZeckendorfCountAsymptotics Filter Topology in
/-- **Asymptotic form of the subcollection count.** Let $L$ and $\tilde L$ be lists of natural
numbers of length at least $2$ with nonzero first entries, and let $E$ and $\tilde E$ be the
periodic Zeckendorf collections they determine, with $E$ a proper subset of $\tilde E$. Let
$\tilde H$ be a strictly increasing sequence of positive integers such that
$\mu \mapsto \sum_k \mu_k \tilde H_k$ is a bijection from $\tilde E$ onto $\mathbb N$, and let
$z(x)$ be the number of natural numbers $n < x$ of the form $\sum_k \mu_k \tilde H_k$ with
$\mu \in E$. Then there are reals $\gamma$ and $\tilde\varphi$ with $0 < \gamma < 1$ and
$\tilde\varphi > 1$, and a continuous function $\Phi : \mathbb R \to \mathbb R$, such that
$z(x) \sim x^\gamma \Phi(\{\log_{\tilde\varphi} x\})$ as $x \to \infty$, where $\{t\}$ is the
fractional part of $t$, and $\Phi$ is differentiable at almost every point of $(0, 1)$.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Theorem 2 (`integers-2025-A25-thm-2`; arXiv:2308.12872v1, Section 1). -/
public theorem exists_isEquivalent_subcollectionCount (L L' : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) (hL' : 2 ≤ L'.length) (he' : L'.getD 0 0 ≠ 0)
    (hsub : periodicZeckendorfCollection L ⊂ periodicZeckendorfCollection L') {H' : ℕ → ℕ}
    (hmono : StrictMono H') (hpos : ∀ k, 0 < H' k)
    (hbij : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) :
    ∃ γ φ' : ℝ, 0 < γ ∧ γ < 1 ∧ 1 < φ' ∧ ∃ Φ : ℝ → ℝ, Continuous Φ ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun x : ℝ => (subcollectionCount (periodicZeckendorfCollection L) H' x : ℝ))
        (fun x : ℝ => x ^ γ * Φ (Int.fract (Real.logb φ' x))) ∧
      ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ Φ t := by
  obtain ⟨α, β, φ, ψ, r, hα, hβ, hφ, hφψ, -, hr, hO, hO', -⟩ :=
    fundamentalSequence_div_rpow_tendsto L L' hL he hL' he' hsub
      (count_strictMono (dig_zero_pos he)) (fun n => count_pos _ n 0) (bijOn_count he) hmono hpos
      hbij
  have hφ0 : 0 < φ := zero_lt_one.trans hφ
  have hψ : 1 < ψ := hφ.trans hφψ
  have hψ0 : 0 < ψ := zero_lt_one.trans hψ
  have hG := tendsto_div_pow hφ hr hO
  have hH := tendsto_div_pow hψ hr hO'
  have hcount := weight_eq_count he' hmono hbij
  have hgood : Good (dig L) fun n => H' n := by
    simp only [hcount]
    exact (good_count (dig L')).of_subset he' hsub.subset
  obtain ⟨h₁, K, hK⟩ := geometric_weights he hφ hα.ne' hG
  have h₂ : Good (dig L) (ψ ^ ·) := (geometric_weights he' hψ hβ.ne'
    (hH.congr fun n => by rw [hcount])).1.of_subset he' hsub.subset
  let z := subcollectionCount (periodicZeckendorfCollection L) H'
  let f : ℕ → ℝ → ℝ := fun n u => (z (ψ ^ ((n : ℝ) + u)) : ℝ) / φ ^ n
  have hz : Monotone z := subcollectionCount_mono _ _
  have hf (n : ℕ) : Monotone (f n) := fun u v huv =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hz
      (Real.rpow_le_rpow_of_exponent_le hψ.le (by linarith)))) (pow_pos hφ0 n).le
  obtain ⟨g, hgc, hgm, hgt, hgu⟩ := exists_limit hf
    (eventually_mem_interval he hgood hφ hφψ.le hα hβ h₁ h₂ hK hG hH)
  -- the limit is positive, since `H' k ≤ ψ ^ (k + m)` for a fixed `m` and all large `k`
  have hg0 : 0 < g 0 := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt β hψ
    refine (div_pos hα (pow_pos hφ0 m)).trans_le (le_of_tendsto_of_tendsto (hG.div_const (φ ^ m))
      ((tendsto_add_atTop_iff_nat m).mpr (hgt 0)) ?_)
    filter_upwards [hH.eventually_lt_const hm] with k hk
    rw [div_lt_iff₀ (pow_pos hψ0 k), ← pow_add, add_comm m k] at hk
    have h1 : z (H' k) = count (dig L) k 0 := by
      have h := subcollectionCount_eval he hgood (single_mem he k)
      rwa [eval_single, eval_single] at h
    change _ ≤ (z (ψ ^ (((k + m : ℕ) : ℝ) + 0)) : ℝ) / φ ^ (k + m)
    rw [div_div, ← pow_add, ← h1, add_zero, Real.rpow_natCast]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hz hk.le)) (pow_pos hφ0 _).le
  refine ⟨Real.logb ψ φ, ψ, Real.logb_pos hψ hφ, ?_, hψ, fun t => g t / φ ^ t, ?_, ?_, ?_⟩
  · rwa [Real.logb_lt_iff_lt_rpow hψ hφ0, Real.rpow_one]
  · exact hgc.div (Real.continuous_const_rpow hφ0.ne') fun t => (Real.rpow_pos_of_pos hφ0 t).ne'
  · refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
    filter_upwards [(tendsto_nat_floor_atTop.comp (Real.tendsto_logb_atTop hψ)).eventually
      (hgu (c * g 0) (mul_pos hc hg0)), eventually_ge_atTop 1] with x hx hx1
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    set s := Real.logb ψ x with hs
    have hs0 : 0 ≤ s := Real.logb_nonneg hψ hx1
    have hxs : ψ ^ s = x := Real.rpow_logb hψ0 hψ.ne' hx0
    have hsum : ((⌊s⌋₊ : ℕ) : ℝ) + Int.fract s = s := by
      rw [natCast_floor_eq_intCast_floor hs0, Int.floor_add_fract]
    have h1 := hx (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    simp only [Function.comp_apply, ← hs, f, hsum, hxs] at h1
    have h2 : x ^ Real.logb ψ φ * (g (Int.fract s) / φ ^ Int.fract s) =
        φ ^ ⌊s⌋₊ * g (Int.fract s) := by
      have h3 : x ^ Real.logb ψ φ = φ ^ ⌊s⌋₊ * φ ^ Int.fract s := by
        rw [← hxs, ← Real.rpow_mul hψ0.le, mul_comm s, Real.rpow_mul hψ0.le,
          Real.rpow_logb hψ0 hψ.ne' hφ0, ← Real.rpow_natCast φ, ← Real.rpow_add hφ0, hsum]
      have := (Real.rpow_pos_of_pos hφ0 (Int.fract s)).ne'
      rw [h3]
      field_simp
    have hφn : 0 < φ ^ ⌊s⌋₊ := pow_pos hφ0 _
    have hgs : g 0 ≤ g (Int.fract s) := hgm (Int.fract_nonneg s)
    rw [Pi.sub_apply, h2, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos hφn (hg0.trans_le hgs))]
    have h4 : (z x : ℝ) - φ ^ ⌊s⌋₊ * g (Int.fract s) =
        φ ^ ⌊s⌋₊ * ((z x : ℝ) / φ ^ ⌊s⌋₊ - g (Int.fract s)) := by
      field_simp
    change |(z x : ℝ) - _| ≤ _
    rw [h4, abs_mul, abs_of_pos hφn]
    calc φ ^ ⌊s⌋₊ * |(z x : ℝ) / φ ^ ⌊s⌋₊ - g (Int.fract s)| ≤ φ ^ ⌊s⌋₊ * (c * g 0) :=
          mul_le_mul_of_nonneg_left h1 hφn.le
      _ ≤ φ ^ ⌊s⌋₊ * (c * g (Int.fract s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs hc.le) hφn.le
      _ = c * (φ ^ ⌊s⌋₊ * g (Int.fract s)) := by ring
  · filter_upwards [hgm.ae_differentiableAt] with t ht _
    exact ht.div (Real.hasStrictDerivAt_const_rpow hφ0 t).hasDerivAt.differentiableAt
      (Real.rpow_pos_of_pos hφ0 t).ne'

end MetaMathlibExt
