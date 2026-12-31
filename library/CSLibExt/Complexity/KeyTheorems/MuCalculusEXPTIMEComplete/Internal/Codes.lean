/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Labels
import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Compression
import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Stages
import Mathlib.Algebra.BigOperators.Fin

/-!
# Satisfiability by a closed set of codes of labels

A label with small natural ranks is coded by one number, whose fields of `q` bits hold the live
nodes and the ranks (`ofCode`). A closed formula with `n` nodes is satisfiable if and only if a code
whose first node is live belongs to a closed set of codes below `2 ^ (q * (n * (n + 1)))`: every
code in the set is coherent, and every live diamond leads to a code in the set that respects the
boxes (`satisfiable_iff_exists_codes`). Here `q` is a polynomial in `n` (`width`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Modal Cslib.Modal.MuCalculus

/-! ### Fields of a number -/

-- Field `j` of the number `c`, where every field has `q` bits.
@[nolint docBlame]
def field (q c j : ℕ) : ℕ := c / 2 ^ (q * j) % 2 ^ q

/-! ### Codes of labels -/

-- The label of a formula with `n` nodes with the code `c`: for each node there is a field that says
-- whether it is live, followed by `n` fields for the ranks.
@[nolint docBlame]
def ofCode (n q c : ℕ) : Label ℕ where
  live x := x < n ∧ field q c (x * (n + 1)) ≠ 0
  rank x b := field q c (x * (n + 1) + (b + 1))

private theorem exists_code {n q : ℕ} (hq : 0 < q) {l : Label ℕ} (hl : ∀ x, l.live x → x < n)
    (hr : ∀ x b, l.rank x b < 2 ^ q) : ∃ c < 2 ^ (q * (n * (n + 1))),
      (∀ x, (ofCode n q c).live x ↔ l.live x) ∧
        ∀ x < n, ∀ b < n, (ofCode n q c).rank x b = l.rank x b := by
  classical
  let g (p : Fin n × Fin (n + 1)) : Fin (2 ^ q) :=
    Fin.cases ⟨if l.live p.1 then 1 else 0, by split_ifs <;> simp [Nat.one_lt_two_pow hq.ne']⟩
      (fun b => ⟨l.rank p.1 b, hr _ _⟩) p.2
  let c := finFunctionFinEquiv (g ∘ finProdFinEquiv.symm)
  have h (x : Fin n) (y : Fin (n + 1)) : field q c (x * (n + 1) + y) = g (x, y) := by
    have : finFunctionFinEquiv.symm c (finProdFinEquiv (x, y)) = g (x, y) := by simp [c]
    rw [← this, field, show 2 ^ (q * (x * (n + 1) + y)) = (2 ^ q) ^ (y + (n + 1) * x : ℕ) by
      rw [← pow_mul, Nat.mul_comm x.1, Nat.add_comm]]
    rfl
  refine ⟨c, c.isLt.trans_eq (pow_mul 2 q _).symm, fun x => ?_, fun x hx b hb => ?_⟩
  · by_cases hx : x < n
    · have h₀ : field q c (x * (n + 1)) = if l.live x then 1 else 0 := h ⟨x, hx⟩ 0
      by_cases hlx : l.live x <;> simp [ofCode, h₀, hx, hlx]
    · exact iff_of_false (fun h => hx h.1) fun h => hx (hl x h)
  · exact h ⟨x, hx⟩ (Fin.succ ⟨b, hb⟩)

/-! ### Closed sets of codes -/

-- A set `C` of labels is closed: every label is coherent, and every live diamond leads to a label
-- in `C` that respects the boxes.
@[nolint docBlame]
structure Closed (S : Nodes) (C : Set (Label ℕ)) : Prop where
  coherent : ∀ l ∈ C, Coherent S l
  dia : ∀ l ∈ C, ∀ x, l.live x → S.tag x = 8 → ∃ l' ∈ C, Step S x (x + 1) l l' ∧ Boxes S l l'

-- The number of bits of a field, for a formula with `n` nodes.
@[nolint docBlame]
def width (n : ℕ) : ℕ := n + (n * n + 1 + 2 * (n * n * (n * n))) + n * n + 1

theorem width_mono : Monotone width := fun m n h => by
  have h₁ := Nat.mul_le_mul h h
  have h₂ := Nat.mul_le_mul h₁ h₁
  simp only [width]
  omega

private theorem bound_lt (n : ℕ) :
    2 ^ n * ((n * n + 1) * 4 ^ (n * n * (n * n))) * (n * n) < 2 ^ width n := by
  have h₁ : n * n + 1 ≤ 2 ^ (n * n + 1) := Nat.lt_two_pow_self.le
  have h₂ : n * n ≤ 2 ^ (n * n) := Nat.lt_two_pow_self.le
  have h₃ : 4 ^ (n * n * (n * n)) = 2 ^ (2 * (n * n * (n * n))) := (pow_mul 2 2 _).symm
  rw [width, pow_succ, pow_add, pow_add, pow_add, h₃]
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ n)
    (Nat.mul_le_mul_right (2 ^ (2 * (n * n * (n * n)))) h₁)) h₂
  exact h₄.trans_lt (lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) (Nat.two_pow_pos _)) one_lt_two)

private theorem Step.map {S : Nodes} {A B : Type*} [LinearOrder A] [LinearOrder B] {x y : ℕ}
    {l l' : Label A} {m m' : Label B} (h : Step S x y l l') (hl : l'.live y → m'.live y)
    (hle : ∀ b ≤ x, b < y → l'.rank y b ≤ l.rank x b → m'.rank y b ≤ m.rank x b)
    (hlt : y ≤ x → l'.rank y y < l.rank x y → m'.rank y y < m.rank x y) : Step S x y m m' :=
  ⟨hl h.1, fun b hb ht => ⟨fun hy => hle b hb hy ((h.2 b hb ht).1 hy), by
    rintro rfl
    exact hlt hb ((h.2 b hb ht).2 rfl)⟩⟩

variable {S : Nodes} {n : ℕ} {φ : MuFormula ℕ} {β : ℕ → ℕ}

-- Satisfiability by a closed set of codes. A closed formula with the nodes `0, …, n - 1` is
-- satisfiable if and only if there is a set of codes of at most `width n * (n * (n + 1))` bits
-- whose labels form a closed set and that contains a code whose first node is live.
theorem satisfiable_iff_exists_codes (hφ : Occ S φ 0 n β) (hcl : φ.Closed) :
    (∃ (W : Type) (M : KripkeModel W ℕ) (w : W), sat M (fun _ _ => False) φ w) ↔
      ∃ C : Set ℕ, (∀ c ∈ C, c < 2 ^ (width n * (n * (n + 1)))) ∧
        Closed S (ofCode n (width n) '' C) ∧ ∃ c ∈ C, (ofCode n (width n) c).live 0 := by
  classical
  constructor
  · rintro ⟨W, M, w, hw⟩
    obtain ⟨lab, hc, hn, hb, hd, hr⟩ := exists_labels M hφ hcl
    have hd' (w : W) (x : ℕ) : ∃ v, (lab w).live x → S.tag x = 8 →
        M.rel w v ∧ Step S x (x + 1) (lab w) (lab v) := by
      by_cases h : (lab w).live x ∧ S.tag x = 8
      · obtain ⟨v, hv⟩ := hd w x h.1 h.2
        exact ⟨v, fun _ _ => hv⟩
      · exact ⟨w, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    choose next hnext using hd'
    obtain ⟨Q, pt, succ, ρ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_finite_ranks
      (fun w (x : Fin n) => (lab w).live x) (fun w (p : Fin n × Fin n) => (lab w).rank p.1 p.2) next
    -- The labels of the chosen points, with natural ranks.
    let L (q : Q) : Label ℕ := ⟨(lab (pt q)).live, fun x b =>
      if h : x < n ∧ b < n then ρ q (⟨x, h.1⟩, ⟨b, h.2⟩) else 0⟩
    have hrank (q : Q) (x b : ℕ) : (L q).rank x b < 2 ^ width n := by
      refine lt_of_le_of_lt ?_ (bound_lt n)
      simp only [L]
      split_ifs
      · simpa using h₃ q _
      · exact Nat.zero_le _
    have hcode (q : Q) := exists_code (n := n) (show 0 < width n from Nat.succ_pos _) (l := L q)
      (fun x => hn (pt q) x) (hrank q)
    choose code hcode using hcode
    have hL {q : Q} {x b : ℕ} (hx : x < n) (hb : b < n) :
        (ofCode n (width n) (code q)).rank x b = ρ q (⟨x, hx⟩, ⟨b, hb⟩) := by
      rw [(hcode q).2.2 x hx b hb]
      simp [L, hx, hb]
    have hlive (q : Q) (x : ℕ) : (ofCode n (width n) (code q)).live x ↔ (lab (pt q)).live x :=
      (hcode q).2.1 x
    have hstep {q : Q} {x y : ℕ} (hx : (lab (pt q)).live x)
        (h : Step S x y (lab (pt q)) (lab (pt q))) :
        Step S x y (ofCode n (width n) (code q)) (ofCode n (width n) (code q)) := by
      have hx := hn _ x hx
      have hy := hn _ y h.1
      refine h.map (hlive q y).mpr (fun b hb hby hle => ?_) fun hyx hlt => ?_
      · rw [hL hy (by omega), hL hx (by omega)]
        exact h₄ q (⟨x, hx⟩, ⟨b, by omega⟩) (⟨y, hy⟩, ⟨b, by omega⟩) hle
      · rw [hL hy hy, hL hx hy]
        exact h₅ q (⟨x, hx⟩, ⟨y, hy⟩) (⟨y, hy⟩, ⟨y, hy⟩) hlt
    have hmodal {q : Q} {k x : ℕ} (hx : (lab (pt q)).live x)
        (h : Step S x (x + 1) (lab (pt q)) (lab (next (pt q) k))) :
        Step S x (x + 1) (ofCode n (width n) (code q)) (ofCode n (width n) (code (succ q k))) := by
      have hx := hn _ x hx
      have hy := hn _ (x + 1) h.1
      refine h.map (fun h' => (hlive _ _).mpr ?_) (fun b hb hby hle => ?_) fun hyx => by omega
      · have := congrFun (h₂ q k) ⟨x + 1, hy⟩
        exact this.mpr h'
      · rw [hL hy (by omega), hL hx (by omega)]
        exact h₆ q k (⟨x, hx⟩, ⟨b, by omega⟩) (⟨x + 1, hy⟩, ⟨b, by omega⟩) hle
    refine ⟨Set.range code, ?_, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact (hcode q).1
    · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      have hq := hc (pt q)
      constructor
      · exact fun x y hx hy => hq.atom x y ((hlive q x).mp hx) ((hlive q y).mp hy)
      · exact fun x hx => hq.bot x ((hlive q x).mp hx)
      · exact fun x hx ht => hstep ((hlive q x).mp hx) (hq.var x ((hlive q x).mp hx) ht)
      · exact fun x hx ht => (hq.and x ((hlive q x).mp hx) ht).imp (hstep ((hlive q x).mp hx))
          (hstep ((hlive q x).mp hx))
      · exact fun x hx ht => (hq.or x ((hlive q x).mp hx) ht).imp (hstep ((hlive q x).mp hx))
          (hstep ((hlive q x).mp hx))
      · exact fun x hx ht => hstep ((hlive q x).mp hx) (hq.fix x ((hlive q x).mp hx) ht)
    · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ x hx ht
      have hx := (hlive q x).mp hx
      obtain ⟨h₁, h₂⟩ := hnext (pt q) x hx ht
      refine ⟨_, ⟨_, ⟨succ q x, rfl⟩, rfl⟩, hmodal hx h₂, fun y hy ht => ?_⟩
      have hy := (hlive q y).mp hy
      exact hmodal hy (hb _ _ h₁ y hy ht)
    · obtain ⟨q, hq⟩ := h₁ w
      have h0 := hr w hw
      refine ⟨_, ⟨q, rfl⟩, (hlive q 0).mpr ?_⟩
      exact (congrFun hq ⟨0, hn _ 0 h0⟩).mpr h0
  · rintro ⟨C, -, hC, c, hc, h0⟩
    let M : KripkeModel C ℕ := ⟨⟨⟨c, hc⟩⟩, fun c c' =>
      Boxes S (ofCode n (width n) c) (ofCode n (width n) c'), fun c a =>
        ∃ x, (ofCode n (width n) c).live x ∧ S.tag x = 0 ∧ S.arg x = a⟩
    have hco (c : C) : Coherent S (ofCode n (width n) c) := hC.coherent _ ⟨c, c.2, rfl⟩
    refine ⟨C, M, ⟨c, hc⟩, sat_of_labels (M := M) (lab := fun c : C => ofCode n (width n) c) hco
      (fun _ _ => id) (fun c x hx ht => ?_) (fun c x hx ht => ⟨x, hx, ht, rfl⟩)
      (fun c x hx ht => ?_) φ hφ hcl (by simp) h0 (by simp)⟩
    · obtain ⟨_, ⟨c', hc', rfl⟩, h₁, h₂⟩ := hC.dia _ ⟨c, c.2, rfl⟩ x hx ht
      exact ⟨⟨c', hc'⟩, h₂, h₁⟩
    · rintro ⟨y, hy, hty, h⟩
      exact (hco c).atom y x hy hx hty ht h

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
