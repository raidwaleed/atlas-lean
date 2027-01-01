/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.LTLPSPACEDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.TokenScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Spelling words over sets of atoms by paths of a Kripke structure

For a token list with `m` tokens, a Kripke structure with `2 * m + 1` worlds has paths which spell
infinite words over sets of atoms, one bit for each token between two visits of a marker. A
translation of formulas along this spelling reduces LTL validity to LTL model checking
(`exists_valid_to_modelCheck`).

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete

open Cslib.LTL Cslib.LTL.Word

set_option autoImplicit false

/-! ### The structure -/

-- World `0` is a marker; worlds `2 * i + 1` and `2 * i + 2` say that the atom with token number
-- `i` is false, respectively true. A path goes round the marker and one world for each token.
private def step (m w v : ℕ) : Bool :=
  decide ((v + 1) / 2 = (w + 1) / 2 + 1) || (decide ((w + 1) / 2 = m) && decide (v = 0))

private def spellEdges (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * m + 1)).flatMap fun w => (List.range (2 * m + 1)).flatMap fun v =>
    if step m w v then [(w, v)] else []

private def spellVals (m : ℕ) : List (List ℕ) :=
  (List.range (2 * m + 1)).map fun w => if w = 0 then [0] else if w % 2 = 0 then [1] else []

private theorem mem_spellEdges {m w v : ℕ} :
    (w, v) ∈ spellEdges m ↔ w < 2 * m + 1 ∧ v < 2 * m + 1 ∧
      ((v + 1) / 2 = (w + 1) / 2 + 1 ∨ ((w + 1) / 2 = m ∧ v = 0)) := by
  have hs : step m w v = true ↔ (v + 1) / 2 = (w + 1) / 2 + 1 ∨ ((w + 1) / 2 = m ∧ v = 0) := by
    simp [step]
  simp only [spellEdges, List.mem_flatMap, List.mem_range, ← hs]
  constructor
  · rintro ⟨w', hw, v', hv, h⟩
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hw, hv, by assumption⟩
    · simp at h
  · rintro ⟨hw, hv, h⟩
    exact ⟨w, hw, v, hv, by simp [h]⟩

private theorem mem_spellVals {m w a : ℕ} (hw : w < 2 * m + 1) :
    a ∈ (spellVals m).getD w [] ↔ (a = 0 ∧ w = 0) ∨ (a = 1 ∧ w ≠ 0 ∧ w % 2 = 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa [spellVals] using hw)]
  simp only [spellVals, List.getElem_map, List.getElem_range]
  split
  · simp [*]
  · split <;> simp [*]

/-! ### The translation of formulas -/

-- A position of the token `t` in the list.
private def row (l : List ℕ) (t : ℕ) : ℕ :=
  ((l.zipIdx.filter fun y => decide (y.1 = t)).headD (0, 0)).2

private theorem getElem?_row {l : List ℕ} {t : ℕ} (h : t ∈ l) : l[row l t]? = some t := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have hm : (l[i], i) ∈ l.zipIdx.filter fun y => decide (y.1 = l[i]) := by
    simp [List.mem_zipIdx_iff_getElem?, hi]
  unfold row
  generalize hf : (l.zipIdx.filter fun y => decide (y.1 = l[i])) = f at hm ⊢
  obtain _ | ⟨y, f⟩ := f
  · simp at hm
  · have hy : y ∈ l.zipIdx.filter fun y => decide (y.1 = l[i]) := by
      rw [hf]; exact List.mem_cons_self
    simp only [List.mem_filter, decide_eq_true_eq] at hy
    rw [← hy.2]
    exact List.mem_zipIdx_iff_getElem?.mp hy.1

private theorem row_lt {l : List ℕ} {t : ℕ} (h : t ∈ l) : row l t < l.length :=
  (List.getElem?_eq_some_iff.mp (getElem?_row h)).1

-- An atom is read behind the next marker; one step of the word is a whole round.
private def spell (l : List ℕ) : Formula ℕ → Formula ℕ
  | .atom a => .until (.not (.atom 0)) (.and (.atom 0) (.next^[row l (a * a) + 1] (.atom 1)))
  | .top => .top
  | .not φ => .not (spell l φ)
  | .and φ ψ => .and (spell l φ) (spell l ψ)
  | .next φ => .next^[l.length + 1] (spell l φ)
  | .until φ ψ => .until (spell l φ) (spell l ψ)

private def spellToken (l : List ℕ) (t : ℕ) : List ℕ :=
  if t ∈ [2, 6, 12, 30] then [t] else if t = 20 then 20 :: l.map fun _ => 20 else
    [30, 6, 0, 12, 0] ++ (((l.take (row l t + 1)).map fun _ => 20) ++ [1])

private theorem tokens_next (n : ℕ) (φ : Formula ℕ) :
    ((Formula.next)^[n] φ).tokens = List.replicate n 20 ++ φ.tokens := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Formula.tokens, ih]; rfl

private theorem tokens_spell {l : List ℕ} : ∀ {φ : Formula ℕ}, φ.tokens ⊆ l →
    (spell l φ).tokens = φ.tokens.flatMap (spellToken l) := by
  intro φ
  induction φ with
  | atom a =>
    intro h
    have hm : a * a ∈ l := h (by simp [Formula.tokens, pair_zero])
    have hlt := row_lt hm
    obtain ⟨h₂, h₆, h₁₂, h₂₀, h₃₀⟩ := mul_self_ne a
    have h₁ : (l.take (row l (a * a) + 1)).map (fun _ => 20) =
        List.replicate (row l (a * a) + 1) 20 := by
      rw [List.map_const', List.length_take, Nat.min_eq_left (by omega)]
    simp only [spell, Formula.tokens, tokens_next, pair_zero, List.flatMap_singleton, spellToken,
      List.mem_cons, h₂, h₆, h₁₂, h₂₀, h₃₀, List.not_mem_nil, or_self, ite_false, h₁]
    simp [Nat.pair]
  | top => intro _; rfl
  | not φ ih =>
    intro h
    simp only [Formula.tokens, List.cons_subset] at h
    simp only [spell, Formula.tokens, ih h.2, List.flatMap_cons]; rfl
  | next φ ih =>
    intro h
    simp only [Formula.tokens, List.cons_subset] at h
    have h₁ : spellToken l (Nat.pair 4 0) = List.replicate (l.length + 1) 20 := by
      simp [spellToken, Nat.pair, List.replicate_succ, List.map_const']
    simp only [spell, Formula.tokens, tokens_next, ih h.2, List.flatMap_cons, h₁]
  | and φ ψ ih₁ ih₂ =>
    intro h
    simp only [Formula.tokens, List.cons_append, List.cons_subset, List.append_subset] at h
    simp only [spell, Formula.tokens, ih₁ h.2.1, ih₂ h.2.2, List.flatMap_append, List.flatMap_cons,
      List.cons_append]
    rfl
  | «until» φ ψ ih₁ ih₂ =>
    intro h
    simp only [Formula.tokens, List.cons_append, List.cons_subset, List.append_subset] at h
    simp only [spell, Formula.tokens, ih₁ h.2.1, ih₂ h.2.2, List.flatMap_append, List.flatMap_cons,
      List.cons_append]
    rfl

/-! ### Paths spell words -/

private def val (m : ℕ) (w a : ℕ) : Prop := a ∈ (spellVals m).getD w []

private def IsPath (m : ℕ) (w : Cslib.ωSequence ℕ) : Prop :=
  w 0 = 0 ∧ ∀ p, (w p, w (p + 1)) ∈ spellEdges m

private theorem IsPath.lt {m : ℕ} {w : Cslib.ωSequence ℕ} (h : IsPath m w) (p : ℕ) :
    w p < 2 * m + 1 := (mem_spellEdges.mp (h.2 p)).1

private theorem IsPath.level {m : ℕ} {w : Cslib.ωSequence ℕ} (h : IsPath m w) :
    ∀ q r, r ≤ m → (w (q * (m + 1) + r) + 1) / 2 = r := by
  have row (N : ℕ) (hN : w N = 0) : ∀ r ≤ m, (w (N + r) + 1) / 2 = r := by
    intro r
    induction r with
    | zero => simp [hN]
    | succ r ih =>
      intro hr
      obtain ⟨-, -, h₁ | h₁⟩ := mem_spellEdges.mp (h.2 (N + r))
      · rw [ih (by omega)] at h₁; exact h₁
      · rw [ih (by omega)] at h₁; omega
  have marker : ∀ q, w (q * (m + 1)) = 0 := by
    intro q
    induction q with
    | zero => simpa using h.1
    | succ q ih =>
      have h₁ := row _ ih m le_rfl
      obtain ⟨-, hlt, h₂ | h₂⟩ := mem_spellEdges.mp (h.2 (q * (m + 1) + m))
      · omega
      · rw [Nat.succ_mul, ← Nat.add_assoc]; exact h₂.2
  exact fun q r hr => row _ (marker q) r hr

private theorem satisfiesAt_next_iterate {w : Cslib.ωSequence ℕ} {v : ℕ → ℕ → Prop}
    (φ : Formula ℕ) (n p : ℕ) :
    SatisfiesAt v w p ((Formula.next)^[n] φ) ↔ SatisfiesAt v w (p + n) φ := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', satisfiesAt_next, ih, Nat.add_right_comm, Nat.add_assoc]

private theorem satisfiesAt_until {Symbol : Type} {w : Cslib.ωSequence Symbol}
    {v : Symbol → ℕ → Prop} {φ ψ : Formula ℕ} {p : ℕ} :
    SatisfiesAt v w p (.until φ ψ) ↔
      ∃ k, SatisfiesAt v w (p + k) ψ ∧ ∀ j < k, SatisfiesAt v w (p + j) φ := by
  rw [SatisfiesAt, Satisfies.until_iff]
  simp only [satisfiesAt_drop]

private theorem block_mono {m p p' q q' : ℕ} (h₂ : q * (m + 1) ≤ p + m)
    (h₃ : p' ≤ q' * (m + 1)) (h : p ≤ p') : q ≤ q' := by
  by_contra hq
  have := Nat.mul_le_mul_right (m + 1) (show q' + 1 ≤ q by omega)
  rw [Nat.succ_mul] at this
  omega

private theorem exists_block (m p : ℕ) : ∃ q, p ≤ q * (m + 1) ∧ q * (m + 1) ≤ p + m := by
  refine ⟨(p + m) / (m + 1), ?_, Nat.div_mul_le_self _ _⟩
  have := Nat.lt_div_mul_add (a := p + m) (show 0 < m + 1 by omega)
  omega

-- A translated formula holds at a position of the path exactly when the formula holds at the letter
-- which is spelled behind the next marker.
private theorem satisfiesAt_spell {l : List ℕ} {w : Cslib.ωSequence ℕ}
    (hw : IsPath l.length w) {u : Cslib.ωSequence (Set ℕ)}
    (hu : ∀ a, a * a ∈ l → ∀ q,
      w (q * (l.length + 1) + (row l (a * a) + 1)) % 2 = 0 ↔ a ∈ u q) :
    ∀ {φ : Formula ℕ}, φ.tokens ⊆ l → ∀ p q, p ≤ q * (l.length + 1) →
      q * (l.length + 1) ≤ p + l.length →
      (SatisfiesAt (val l.length) w p (spell l φ) ↔ SatisfiesAt (fun s a => a ∈ s) u q φ) := by
  intro φ
  induction φ with
  | atom a =>
    intro h p q h₁ h₂
    have hm : a * a ∈ l := h (by simp [Formula.tokens, pair_zero])
    have hlt := row_lt hm
    have start (p' : ℕ) : SatisfiesAt (val l.length) w p' (.atom 0) ↔ w p' = 0 := by
      rw [satisfiesAt_atom, val, mem_spellVals (hw.lt p')]; simp
    have value (p' : ℕ) : SatisfiesAt (val l.length) w p' (.atom 1) ↔
        w p' ≠ 0 ∧ w p' % 2 = 0 := by
      rw [satisfiesAt_atom, val, mem_spellVals (hw.lt p')]; simp
    have hq : w (q * (l.length + 1)) = 0 := by
      have : (w (q * (l.length + 1)) + 1) / 2 = 0 := hw.level q 0 (Nat.zero_le _)
      omega
    have hr := hw.level q (row l (a * a) + 1) (by omega)
    rw [satisfiesAt_atom, ← hu a hm q, spell, satisfiesAt_until]
    have hbefore : ∀ j, p + j < q * (l.length + 1) → w (p + j) ≠ 0 := by
      intro j hj h0
      obtain _ | q := q
      · simp at hj
      · rw [Nat.succ_mul] at hj h₂
        have := hw.level q (p + j - q * (l.length + 1)) (by omega)
        rw [Nat.add_sub_cancel' (by omega), h0] at this
        omega
    constructor
    · rintro ⟨k, hk, hj⟩
      rw [SatisfiesAt, Satisfies.and_iff, satisfies_drop, satisfies_drop, start,
        satisfiesAt_next_iterate, value] at hk
      have hk' : p + k = q * (l.length + 1) := by
        rcases Nat.lt_trichotomy (p + k) (q * (l.length + 1)) with h' | h' | h'
        · exact absurd hk.1 (hbefore k h')
        · exact h'
        · refine absurd ((start _).mpr ?_) (hj (q * (l.length + 1) - p) (by omega))
          rwa [Nat.add_sub_cancel' h₁]
      rw [← hk']
      exact hk.2.2
    · intro hv
      refine ⟨q * (l.length + 1) - p, ?_, fun j hj => ?_⟩
      · rw [Nat.add_sub_cancel' h₁, SatisfiesAt, Satisfies.and_iff, satisfies_drop, satisfies_drop,
          start, satisfiesAt_next_iterate, value]
        exact ⟨hq, by omega, hv⟩
      · rw [SatisfiesAt, Satisfies.not_iff, satisfies_drop, start]
        exact hbefore j (by omega)
  | top => intro _ p q _ _; exact Iff.rfl
  | not φ ih =>
    intro h p q h₁ h₂
    simp only [Formula.tokens, List.cons_subset] at h
    exact not_congr (ih h.2 p q h₁ h₂)
  | and φ ψ ih₁ ih₂ =>
    intro h p q h₁ h₂
    simp only [Formula.tokens, List.cons_append, List.cons_subset, List.append_subset] at h
    exact and_congr (ih₁ h.2.1 p q h₁ h₂) (ih₂ h.2.2 p q h₁ h₂)
  | next φ ih =>
    intro h p q h₁ h₂
    simp only [Formula.tokens, List.cons_subset] at h
    rw [spell, satisfiesAt_next_iterate, satisfiesAt_next]
    exact ih h.2 _ _ (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
  | «until» φ ψ ih₁ ih₂ =>
    intro h p q h₁ h₂
    simp only [Formula.tokens, List.cons_append, List.cons_subset, List.append_subset] at h
    rw [spell, satisfiesAt_until, satisfiesAt_until]
    constructor
    · rintro ⟨k, hk, hj⟩
      obtain ⟨q₁, hq₁, hq₁'⟩ := exists_block l.length (p + k)
      have hq := block_mono h₂ hq₁ (Nat.le_add_right p k)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
      refine ⟨d, (ih₂ h.2.2 _ _ hq₁ hq₁').mp hk, fun j hjd => ?_⟩
      have hle : q * (l.length + 1) ≤ (q + j) * (l.length + 1) := Nat.mul_le_mul_right _ (by omega)
      have hlt : (q + j + 1) * (l.length + 1) ≤ (q + d) * (l.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hlt
      have := hj ((q + j) * (l.length + 1) - p) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at this
      exact (ih₁ h.2.1 _ _ le_rfl (Nat.le_add_right _ _)).mp this
    · rintro ⟨_ | d, hd, hj⟩
      · exact ⟨0, (ih₂ h.2.2 _ _ h₁ h₂).mpr hd, by simp⟩
      have hle : q * (l.length + 1) ≤ (q + d) * (l.length + 1) := Nat.mul_le_mul_right _ (by omega)
      have hs : (q + (d + 1)) * (l.length + 1) = (q + d) * (l.length + 1) + (l.length + 1) :=
        Nat.succ_mul _ _
      refine ⟨(q + d) * (l.length + 1) + 1 - p, ?_, fun j hjk => ?_⟩
      · rw [Nat.add_sub_cancel' (by omega)]
        exact (ih₂ h.2.2 _ _ (by omega) (by omega)).mpr hd
      · obtain ⟨q₁, hq₁, hq₁'⟩ := exists_block l.length (p + j)
        have hq := block_mono h₂ hq₁ (Nat.le_add_right p j)
        obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hq
        refine (ih₁ h.2.1 _ _ hq₁ hq₁').mpr (hj d' ?_)
        by_contra hd'
        have := Nat.mul_le_mul_right (l.length + 1) (show q + (d + 1) ≤ q + d' by omega)
        omega

-- The path which spells a word.
private noncomputable def path (l : List ℕ) (u : ℕ → Set ℕ) (p : ℕ) : ℕ :=
  open Classical in
  if p % (l.length + 1) = 0 then 0 else
    2 * (p % (l.length + 1)) - if (l.getD (p % (l.length + 1) - 1) 0).sqrt ∈
      u (p / (l.length + 1)) then 0 else 1

private theorem level_path (l : List ℕ) (u : ℕ → Set ℕ) (p : ℕ) :
    (path l u p + 1) / 2 = p % (l.length + 1) := by
  unfold path
  split
  · omega
  · split <;> omega

private theorem isPath_path (l : List ℕ) (u : ℕ → Set ℕ) : IsPath l.length ⟨path l u⟩ := by
  have hlt (p : ℕ) : path l u p < 2 * l.length + 1 := by
    have h₁ := level_path l u p
    have h₂ := Nat.mod_lt p (show 0 < l.length + 1 by omega)
    omega
  refine ⟨by simp [path], fun p => mem_spellEdges.mpr ⟨hlt _, hlt _, ?_⟩⟩
  change (path l u (p + 1) + 1) / 2 = (path l u p + 1) / 2 + 1 ∨
    ((path l u p + 1) / 2 = l.length ∧ path l u (p + 1) = 0)
  have h₂ := Nat.mod_lt p (show 0 < l.length + 1 by omega)
  rw [level_path, level_path]
  rcases Nat.lt_or_ge (p % (l.length + 1) + 1) (l.length + 1) with h | h
  · left
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
  · refine .inr ⟨by omega, ?_⟩
    have h₃ : (p + 1) % (l.length + 1) = 0 := by
      rw [← Nat.mod_add_mod, show p % (l.length + 1) + 1 = l.length + 1 by omega, Nat.mod_self]
    simp [path, h₃]

private theorem path_value {l : List ℕ} (u : ℕ → Set ℕ) {a : ℕ} (ha : a * a ∈ l) (q : ℕ) :
    path l u (q * (l.length + 1) + (row l (a * a) + 1)) % 2 = 0 ↔ a ∈ u q := by
  have hlt := row_lt ha
  have h₁ : (q * (l.length + 1) + (row l (a * a) + 1)) % (l.length + 1) = row l (a * a) + 1 := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  have h₂ : (q * (l.length + 1) + (row l (a * a) + 1)) / (l.length + 1) = q := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h₃ : (l.getD (row l (a * a)) 0).sqrt = a := by
    rw [List.getD_eq_getElem?_getD, getElem?_row ha, Option.getD_some, Nat.sqrt_eq]
  rw [path, h₁, h₂, Nat.add_sub_cancel, h₃, ite_eq_right (by omega)]
  split
  · simpa using by assumption
  · rename_i h
    simp only [h, iff_false]
    omega

-- Validity is model checking of the translated formula in the structure.
private theorem valid_iff_models (φ : Formula ℕ) :
    Valid (fun (s : Set ℕ) a => a ∈ s) φ ↔
      ModelChecking.Models (kripkeLTS (spellEdges φ.tokens.length)) {0}
        (fun w a => a ∈ (spellVals φ.tokens.length).getD w []) (spell φ.tokens φ) := by
  constructor
  · intro h w hw
    rw [ModelChecking.isRun_iff] at hw
    have hw' : IsPath φ.tokens.length w := ⟨hw.1, fun p => (hw.2 p).choose_spec⟩
    let u : Cslib.ωSequence (Set ℕ) := ⟨fun q =>
      {a | w (q * (φ.tokens.length + 1) + (row φ.tokens (a * a) + 1)) % 2 = 0}⟩
    exact (satisfiesAt_spell hw' (u := u) (fun _ _ _ => Iff.rfl) (List.Subset.refl _) 0 0
      (Nat.zero_le _) (by omega)).mpr (h u)
  · intro h u
    have hw := isPath_path φ.tokens u
    refine (satisfiesAt_spell hw (u := u) (fun a ha q => path_value _ ha q) (List.Subset.refl _) 0 0
      (Nat.zero_le _) (by omega)).mp (h _ ?_)
    exact (ModelChecking.isRun_iff _ _ _).mpr ⟨hw.1, fun p => ⟨(), hw.2 p⟩⟩

/-! ### The reduction -/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

private abbrev Inst := ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ

private def instanceOf (l : List ℕ) : Inst :=
  if isFormula l then (2 * l.length + 1, (spellEdges l.length, (spellVals l.length,
    (0, l.flatMap (spellToken l))))) else (0, ([], ([], (0, []))))

private theorem modelCheck_instanceOf (l : List ℕ) :
    ltlModelCheckDec (bitEncode (instanceOf l)) = ltlValidDec (bitEncode l) := by
  rw [ltlValidDec, ltlModelCheckDec, bitDecode_bitEncode, bitDecode_bitEncode]
  by_cases hl : isFormula l = true
  · obtain ⟨φ, rfl⟩ := (isFormula_iff l).mp hl
    have hi : instanceOf φ.tokens = (2 * φ.tokens.length + 1, (spellEdges φ.tokens.length,
        (spellVals φ.tokens.length, (0, (spell φ.tokens φ).tokens)))) := by
      rw [instanceOf, ite_eq_left hl, tokens_spell (List.Subset.refl _)]
    have hiff := valid_iff_models φ
    rw [hi]
    simp only [Formula.decodeList_tokens]
    by_cases hv : Valid (fun (s : Set ℕ) a => a ∈ s) φ
    · rw [ite_eq_left hv, ite_eq_left]
      refine ⟨by omega, fun e he => ?_, fun w hw => ?_, hiff.mp hv⟩
      · have := mem_spellEdges.mp (show (e.1, e.2) ∈ _ from he)
        exact ⟨this.1, this.2.1⟩
      · rcases Nat.lt_or_ge ((w + 1) / 2) φ.tokens.length with h' | h'
        · exact ⟨2 * ((w + 1) / 2) + 1, by omega, mem_spellEdges.mpr
            ⟨hw, by omega, .inl (by omega)⟩⟩
        · exact ⟨0, by omega, mem_spellEdges.mpr ⟨hw, by omega, .inr ⟨by omega, rfl⟩⟩⟩
    · rw [ite_eq_right hv, ite_eq_right fun h => hv (hiff.mpr h.2.2.2)]
  · rw [instanceOf, ite_eq_right hl]
    simp only [decodeList_eq_none hl]
    rfl

/-! ### Polynomial time -/

private theorem polyRow : PolyRaw fun p : List ℕ × ℕ => row p.1 p.2 := by
  have h : PolyRaw fun p : List ℕ × ℕ => p.1.zipIdx.filter fun y => decide (y.1 = p.2) :=
    PolyRaw.filter_comp (PolyRaw.fst.comp .zipIdx)
      ((PolyRaw.snd.comp .fst).decide_eq (PolyRaw.fst.comp .snd))
  exact (h.headD_comp (0, 0)).comp .snd

private theorem polySpellToken : PolyRaw fun p : List ℕ × ℕ => spellToken p.1 p.2 := by
  have h₁ : PolyRaw fun p : List ℕ × ℕ => p.1 := .fst
  have h₂ : PolyRaw fun p : List ℕ × ℕ => p.2 := .snd
  have twenties {f : List ℕ × ℕ → List ℕ} (hf : PolyRaw f) :
      PolyRaw fun p => (f p).map fun _ => 20 := PolyRaw.listMap (f := fun _ _ => 20) hf (.const _)
  exact ((h₂.decide_mem (.const [2, 6, 12, 30])).ite h₂.singleton ((h₂.decide_eq (.const 20)).ite
    ((PolyRaw.const 20).cons (twenties h₁)) ((PolyRaw.const [30, 6, 0, 12, 0]).append
      ((twenties (h₁.take_comp (polyRow.comp .succ))).append (.const [1]))))).congr fun p => by
        simp [spellToken]

private theorem polyRange : PolyRaw fun l : List ℕ => List.range (2 * l.length + 1) :=
  PolyRaw.range (((PolyRaw.const 2).natMul .length).comp .succ) (2 * Polynomial.X + 1) fun l => by
    have := PolyRaw.length_le_encode_list l
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    omega

private theorem polySpellEdges : PolyRaw fun l : List ℕ => spellEdges l.length := by
  refine PolyRaw.listFlatMap (h := fun l : List ℕ => List.range (2 * l.length + 1))
    (f := fun l w => (List.range (2 * l.length + 1)).flatMap fun v =>
      if step l.length w v then [(w, v)] else []) polyRange ?_
  refine PolyRaw.listFlatMap (h := fun p : List ℕ × ℕ => List.range (2 * p.1.length + 1))
    (f := fun p v => if step p.1.length p.2 v then [(p.2, v)] else [])
    (PolyRaw.fst.comp polyRange) ?_
  have hm : PolyRaw fun q : (List ℕ × ℕ) × ℕ => q.1.1.length := (PolyRaw.fst.comp .fst).comp .length
  have hw : PolyRaw fun q : (List ℕ × ℕ) × ℕ => q.1.2 := PolyRaw.fst.comp .snd
  have hv : PolyRaw fun q : (List ℕ × ℕ) × ℕ => q.2 := .snd
  have half {f : (List ℕ × ℕ) × ℕ → ℕ} (hf : PolyRaw f) : PolyRaw fun q => (f q + 1) / 2 :=
    (hf.comp .succ).natDiv (.const 2)
  exact (((half hv).decide_eq ((half hw).comp .succ)).or_comp
    (((half hw).decide_eq hm).and_comp (hv.decide_eq (.const 0)))).ite (hw.pair hv).singleton .nil

private theorem polySpellVals : PolyRaw fun l : List ℕ => spellVals l.length := by
  have hw : PolyRaw fun p : List ℕ × ℕ => p.2 := .snd
  have h₂ : PolyRaw fun p : List ℕ × ℕ => p.2 % 2 :=
    (hw.pair (.const 2)).comp BinaryNatArith.natMod_raw
  exact PolyRaw.listMap (h := fun l : List ℕ => List.range (2 * l.length + 1))
    (f := fun _ w => if w = 0 then [0] else if w % 2 = 0 then [1] else []) polyRange
      (((hw.decide_eq (.const 0)).ite (.const [0])
        ((h₂.decide_eq (.const 0)).ite (.const [1]) .nil)).congr fun p => by simp)

private theorem polyInstanceOf : PolyRaw instanceOf :=
  polyIsFormula.ite ((((PolyRaw.const 2).natMul .length).comp .succ).pair (polySpellEdges.pair
    (polySpellVals.pair ((PolyRaw.const 0).pair (PolyRaw.listFlatMap (h := fun l : List ℕ => l)
      (f := spellToken) .id polySpellToken))))) (.const _)

/-- **LTL validity reduces to LTL model checking.** There is a raw polynomial-time map $R$ from
bitstrings to bitstrings such that, for every bitstring $x$, LTL validity as a decision problem has
the same answer on $x$ as LTL model checking as a decision problem on $R(x)$.

Source: derived here. -/
public theorem exists_valid_to_modelCheck : ∃ R : List Bool → List Bool, PolyRaw R ∧
    ∀ x, ltlValidDec x = ltlModelCheckDec (R x) := by
  let g (l : List ℕ) : List Bool := bitEncode (instanceOf l)
  have hg : PolyRaw g := polyInstanceOf.comp ⟨bitEncode, PHCollapse.polyEncode, fun _ => rfl⟩
  refine ⟨fun x => (bitDecode (α := List ℕ) x).elim (g []) g,
    .of_bits (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) hg _), fun x => ?_⟩
  change _ = ltlModelCheckDec ((bitDecode (α := List ℕ) x).elim (g []) g)
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    rw [Option.elim_none, modelCheck_instanceOf, show ltlValidDec x = false by
      rw [ltlValidDec, h]]
    exact (by simp [ltlValidDec, bitDecode_bitEncode, Formula.decodeList, Formula.parseFuel] :
      ltlValidDec (bitEncode ([] : List ℕ)) = false).symm
  | some l =>
    rw [Option.elim_some, modelCheck_instanceOf, ltlValidDec, ltlValidDec, h, bitDecode_bitEncode]

end MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
