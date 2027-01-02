/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Codes
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.QMA.Hardness.PolyTime
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Elimination of codes

Starting from all codes of coherent labels, codes with a live diamond that leads to no remaining
code are removed until there is no such code. A closed formula is satisfiable if and only if a code
whose first node is live remains (`survives_iff`), and with enough padding this is decided in
polynomial time (`polyRaw_survives`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Modal Cslib.Modal.MuCalculus

/-! ### Greatest fixed points by repeated filtering -/

private theorem mem_iterate_filter_iff {α : Type*} {g : List α → α → Bool}
    (hg : ∀ L L' a, (∀ b ∈ L, b ∈ L') → g L a = true → g L' a = true) {L₀ : List α} {N : ℕ}
    (hN : L₀.length ≤ N) {a : α} : a ∈ (fun L => L.filter (g L))^[N] L₀ ↔
      ∃ C : Set α, a ∈ C ∧ (∀ b ∈ C, b ∈ L₀) ∧ ∀ L, (∀ b ∈ C, b ∈ L) → ∀ b ∈ C, g L b = true := by
  set F : List α → List α := fun L => L.filter (g L) with hF
  constructor
  · intro ha
    have hsub : ∀ k, ∀ b ∈ F^[k] L₀, b ∈ L₀ := by
      intro k
      induction k with
      | zero => exact fun _ => id
      | succ k ih =>
        intro b hb
        rw [Function.iterate_succ_apply'] at hb
        exact ih b (List.mem_filter.mp hb).1
    have hfix : ∀ k, F (F^[k] L₀) = F^[k] L₀ ∨ (F^[k] L₀).length + k ≤ L₀.length := by
      intro k
      induction k with
      | zero => exact .inr le_rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with ih | ih
        · exact .inl (by rw [ih, ih])
        · by_cases h : F (F^[k] L₀) = F^[k] L₀
          · exact .inl (by rw [h, h])
          · have := List.length_filter_lt_length_iff_exists (p := g (F^[k] L₀)) (l := F^[k] L₀)
            have h' : (F (F^[k] L₀)).length < (F^[k] L₀).length := by
              refine this.mpr ?_
              by_contra hc
              refine h (List.filter_eq_self.mpr fun b hb => ?_)
              by_contra hb'
              exact hc ⟨b, hb, by simpa using hb'⟩
            exact .inr (by omega)
    have hfix' : F (F^[N] L₀) = F^[N] L₀ := by
      rcases hfix N with h | h
      · exact h
      · have : F^[N] L₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [this]
        rfl
    refine ⟨{b | b ∈ F^[N] L₀}, ha, hsub N, fun L hL b hb => hg _ _ _ hL ?_⟩
    have hb : b ∈ F^[N] L₀ := hb
    rw [← hfix'] at hb
    exact (List.mem_filter.mp hb).2
  · rintro ⟨C, ha, hC, h⟩
    have : ∀ k, ∀ b ∈ C, b ∈ F^[k] L₀ := by
      intro k
      induction k with
      | zero => exact hC
      | succ k ih =>
        intro b hb
        rw [Function.iterate_succ_apply']
        exact List.mem_filter.mpr ⟨ih b hb, h _ ih b hb⟩
    exact this N a ha

/-! ### The tests -/

-- The nodes that are listed, with their kinds and arguments, in a table.
@[expose, nolint docBlame]
def nodesOf (tab : List (ℕ × ℕ)) : Nodes where
  tag x := (tab.getD x (4, 0)).1
  arg x := (tab.getD x (4, 0)).2

section Tests

variable (tab : List (ℕ × ℕ)) (q : ℕ)

/-- For `x < tab.length`, the test whether `x` is live in the label with the code `c`. -/
private def liveB (c x : ℕ) : Bool := !decide (field q c (x * (tab.length + 1)) = 0)

/-- The test whether `p` holds at all nodes of kind `k` that are live in the label with the code
`c`. -/
private def allLive (c k : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range tab.length).all fun x =>
    !(liveB tab q c x && decide ((tab.getD x (4, 0)).1 = k)) || p x

/-- The test of a step between two codes. -/
private def stepB (x y c c' : ℕ) : Bool :=
  (decide (y < tab.length) && liveB tab q c' y) && (List.range tab.length).all fun b =>
    !(decide (b ≤ x) && decide ((tab.getD b (4, 0)).1 = 9)) ||
      ((!decide (b < y) || decide (field q c' (y * (tab.length + 1) + (b + 1)) ≤
        field q c (x * (tab.length + 1) + (b + 1)))) &&
      (!decide (b = y) || decide (field q c' (y * (tab.length + 1) + (b + 1)) <
        field q c (x * (tab.length + 1) + (b + 1)))))

/-- The test whether the label with the code `c` is coherent. -/
private def coherentB (c : ℕ) : Bool :=
  allLive tab q c 0 (fun x => allLive tab q c 1 fun y =>
    !decide ((tab.getD x (4, 0)).2 = (tab.getD y (4, 0)).2)) &&
  (allLive tab q c 3 (fun _ => false) &&
  (allLive tab q c 2 (fun x => stepB tab q x (tab.getD x (4, 0)).2 c c) &&
  (allLive tab q c 5 (fun x =>
    stepB tab q x (x + 1) c c && stepB tab q x (tab.getD x (4, 0)).2 c c) &&
  (allLive tab q c 6 (fun x =>
    stepB tab q x (x + 1) c c || stepB tab q x (tab.getD x (4, 0)).2 c c) &&
  (allLive tab q c 9 (fun x => stepB tab q x (x + 1) c c) &&
    allLive tab q c 10 (fun x => stepB tab q x (x + 1) c c))))))

/-- The test whether the label with the code `c'` respects the boxes of the one with the code
`c`. -/
private def boxesB (c c' : ℕ) : Bool := allLive tab q c 7 fun x => stepB tab q x (x + 1) c c'

/-- The test whether every live diamond of the label with the code `c` leads to a code in the
list. -/
private def diamondsB (L : List ℕ) (c : ℕ) : Bool :=
  allLive tab q c 8 fun x => L.any fun c' => stepB tab q x (x + 1) c c' && boxesB tab q c c'

variable {tab q}

private theorem liveB_iff {c x : ℕ} (hx : x < tab.length) :
    liveB tab q c x = true ↔ (ofCode tab.length q c).live x := by
  simp [liveB, ofCode, hx]

private theorem allLive_iff {c k : ℕ} {p : ℕ → Bool} : allLive tab q c k p = true ↔
    ∀ x, (ofCode tab.length q c).live x → (nodesOf tab).tag x = k → p x = true := by
  simp only [allLive, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · intro h x hx ht
    refine (h x hx.1).resolve_left fun h' => ?_
    rcases h' with h' | h'
    · rw [(liveB_iff hx.1).mpr hx] at h'
      cases h'
    · exact h' ht
  · intro h x hx
    by_cases hl : liveB tab q c x = true
    · by_cases ht : (tab.getD x (4, 0)).1 = k
      · exact .inr (h x ((liveB_iff hx).mp hl) ht)
      · exact .inl (.inr ht)
    · exact .inl (.inl (Bool.eq_false_iff.mpr hl))

private theorem stepB_iff {x y c c' : ℕ} (hx : x < tab.length) : stepB tab q x y c c' = true ↔
    Step (nodesOf tab) x y (ofCode tab.length q c) (ofCode tab.length q c') := by
  by_cases hy : y < tab.length
  · simp only [stepB, Bool.and_eq_true, liveB_iff hy, decide_eq_true_eq, hy, true_and,
      List.all_eq_true, List.mem_range, Step]
    refine and_congr_right fun _ => ⟨fun h b hb ht => ?_, fun h b hb => ?_⟩
    · have := h b (by omega)
      simp only [show (tab.getD b (4, 0)).1 = 9 from ht, hb, decide_true, Bool.and_self,
        Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or] at this
      exact this
    · by_cases hb' : b ≤ x ∧ (tab.getD b (4, 0)).1 = 9
      · have := h b hb'.1 hb'.2
        simp only [hb'.1, hb'.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq, ← imp_iff_not_or]
        exact this
      · have : (decide (b ≤ x) && decide ((tab.getD b (4, 0)).1 = 9)) = false := by
          simpa [Bool.and_eq_false_iff, not_and_or] using hb'
        rw [this, Bool.not_false, Bool.true_or]
  · simp [stepB, Step, ofCode, hy]

private theorem coherentB_iff {c : ℕ} : coherentB tab q c = true ↔
    Coherent (nodesOf tab) (ofCode tab.length q c) := by
  simp only [coherentB, Bool.and_eq_true, allLive_iff, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h₀, h₃, h₂, h₅, h₆, h₉, h₁₀⟩
    exact ⟨fun x y hx hy h h' => h₀ x hx h y hy h', fun x hx h => Bool.false_ne_true (h₃ x hx h),
      fun x hx h => (stepB_iff hx.1).mp (h₂ x hx h),
      fun x hx h => (h₅ x hx h).imp (stepB_iff hx.1).mp (stepB_iff hx.1).mp,
      fun x hx h => (h₆ x hx h).imp (stepB_iff hx.1).mp (stepB_iff hx.1).mp,
      fun x hx h => (stepB_iff hx.1).mp (h.elim (h₉ x hx) (h₁₀ x hx))⟩
  · intro h
    exact ⟨fun x hx h₁ y hy h₂ => h.atom x y hx hy h₁ h₂, fun x hx h₁ => absurd h₁ (h.bot x hx),
      fun x hx h₁ => (stepB_iff hx.1).mpr (h.var x hx h₁),
      fun x hx h₁ => (h.and x hx h₁).imp (stepB_iff hx.1).mpr (stepB_iff hx.1).mpr,
      fun x hx h₁ => (h.or x hx h₁).imp (stepB_iff hx.1).mpr (stepB_iff hx.1).mpr,
      fun x hx h₁ => (stepB_iff hx.1).mpr (h.fix x hx (.inl h₁)),
      fun x hx h₁ => (stepB_iff hx.1).mpr (h.fix x hx (.inr h₁))⟩

private theorem boxesB_iff {c c' : ℕ} : boxesB tab q c c' = true ↔
    Boxes (nodesOf tab) (ofCode tab.length q c) (ofCode tab.length q c') :=
  allLive_iff.trans (forall₃_congr fun _ hx _ => stepB_iff hx.1)

private theorem diamondsB_iff {L : List ℕ} {c : ℕ} : diamondsB tab q L c = true ↔
    ∀ x, (ofCode tab.length q c).live x → (nodesOf tab).tag x = 8 → ∃ c' ∈ L,
      Step (nodesOf tab) x (x + 1) (ofCode tab.length q c) (ofCode tab.length q c') ∧
        Boxes (nodesOf tab) (ofCode tab.length q c) (ofCode tab.length q c') :=
  allLive_iff.trans (forall₃_congr fun _ hx _ => by
    simp only [List.any_eq_true, Bool.and_eq_true, stepB_iff hx.1, boxesB_iff])

end Tests

/-! ### Elimination -/

/-- The codes of coherent labels, if there are at most as many codes as the length of `pad`. -/
private def coherentCodes (tab : List (ℕ × ℕ)) (q : ℕ) (pad : List Bool) : List ℕ :=
  ((List.range pad.length).take (2 ^ (q * (tab.length * (tab.length + 1))))).filter
    (coherentB tab q)

/-- The codes that remain when the codes with a live diamond that leads to no remaining code are
removed again and again, as many times as `pad` is long. -/
private def survivors (tab : List (ℕ × ℕ)) (q : ℕ) (pad : List Bool) : List ℕ :=
  (fun L => L.filter (diamondsB tab q L))^[pad.length] (coherentCodes tab q pad)

-- Whether a code whose first node is live remains.
@[nolint docBlame]
def survives (tab : List (ℕ × ℕ)) (pad : List Bool) : Bool :=
  (survivors tab (width tab.length) pad).any fun c => liveB tab (width tab.length) c 0

-- Elimination decides satisfiability. Let a table describe the nodes of a closed formula, and let
-- `pad` be at least as long as the number of codes. Then a code whose first node is live remains if
-- and only if the formula is satisfiable.
theorem survives_iff {tab : List (ℕ × ℕ)} {pad : List Bool} {φ : MuFormula ℕ} {β : ℕ → ℕ}
    (hφ : Occ (nodesOf tab) φ 0 tab.length β) (hcl : φ.Closed)
    (hpad : 2 ^ (width tab.length * (tab.length * (tab.length + 1))) ≤ pad.length) :
    survives tab pad = true ↔
      ∃ (W : Type) (M : KripkeModel W ℕ) (w : W), sat M (fun _ _ => False) φ w := by
  classical
  have hmem {c : ℕ} : c ∈ coherentCodes tab (width tab.length) pad ↔
      c < 2 ^ (width tab.length * (tab.length * (tab.length + 1))) ∧
        Coherent (nodesOf tab) (ofCode tab.length (width tab.length) c) := by
    rw [coherentCodes, List.take_range, Nat.min_eq_left hpad, List.mem_filter, List.mem_range,
      coherentB_iff]
  have hlen : (coherentCodes tab (width tab.length) pad).length ≤ pad.length :=
    (List.length_filter_le _ _).trans ((List.length_take_le _ _).trans (by simpa using hpad))
  have hmono (L L' : List ℕ) (c : ℕ) (h : ∀ b ∈ L, b ∈ L')
      (hc : diamondsB tab (width tab.length) L c = true) :
      diamondsB tab (width tab.length) L' c = true := by
    rw [diamondsB_iff] at hc ⊢
    exact fun x hx ht => (hc x hx ht).imp fun c' h' => ⟨h c' h'.1, h'.2⟩
  rw [satisfiable_iff_exists_codes hφ hcl, survives, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h0⟩
    obtain ⟨C, hcC, hC, h⟩ := (mem_iterate_filter_iff hmono hlen).mp hc
    have hC (b : ℕ) (hb : b ∈ C) := hmem.mp (hC b hb)
    refine ⟨C, fun b hb => (hC b hb).1, ⟨?_, ?_⟩, c, hcC, (liveB_iff hφ.lt).mp h0⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact (hC b hb).2
    · rintro _ ⟨b, hb, rfl⟩ x hx ht
      have hL : ∀ b ∈ C, b ∈ (List.range
          (2 ^ (width tab.length * (tab.length * (tab.length + 1))))).filter (· ∈ C) :=
        fun b hb => List.mem_filter.mpr ⟨List.mem_range.mpr (hC b hb).1, by simpa using hb⟩
      obtain ⟨c', hc', h'⟩ := diamondsB_iff.mp (h _ hL b hb) x hx ht
      exact ⟨_, ⟨c', by simpa using (List.mem_filter.mp hc').2, rfl⟩, h'⟩
  · rintro ⟨C, hlt, hC, c, hc, h0⟩
    refine ⟨c, (mem_iterate_filter_iff hmono hlen).mpr ⟨C, hc, fun b hb =>
      hmem.mpr ⟨hlt b hb, hC.coherent _ ⟨b, hb, rfl⟩⟩, fun L hL b hb => diamondsB_iff.mpr
        fun x hx ht => ?_⟩, (liveB_iff hφ.lt).mpr h0⟩
    obtain ⟨_, ⟨c', hc', rfl⟩, h⟩ := hC.dia _ ⟨b, hb, rfl⟩ x hx ht
    exact ⟨c', hL c' hc', h⟩

/-! ### Polynomial time -/

section PolyTime

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

variable {α : Type} [BitstringEncoding α]

/-- The power of two whose exponent is the smaller one of a number and the length of another number
is computed in polynomial time. -/
private theorem polyRaw_two_pow_min {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => 2 ^ (if g a < (bitEncode (f a)).length then g a else
      (bitEncode (f a)).length) := by
  have hs : PolyRaw fun a => (bitEncode (f a)).length := hf.comp .encLen
  obtain ⟨r, hr⟩ := PolyRaw.length_bound hf
  refine Cslib.Complexity.Classes.QMA.Hardness.polyRaw_two_pow (.ite_comp (.lt hg hs) hg hs) r
    fun a => ?_
  split_ifs with h
  · exact h.le.trans (hr a)
  · exact hr a

private theorem lt_two_pow_length (c : ℕ) : c < 2 ^ (bitEncode c).length := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  exact Nat.lt_size_self c

private theorem polyRaw_div_two_pow {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a / 2 ^ g a := by
  refine (PolyRaw.natDiv hf (polyRaw_two_pow_min hf hg)).congr fun a => ?_
  split_ifs with h
  · rfl
  · have h' := lt_two_pow_length (f a)
    rw [Nat.div_eq_of_lt h',
      Nat.div_eq_of_lt (h'.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp h)))]

private theorem polyRaw_mod_two_pow {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % 2 ^ g a := by
  refine (BinaryNatGcd.mod2 hf (polyRaw_two_pow_min hf hg)).congr fun a => ?_
  split_ifs with h
  · rfl
  · have h' := lt_two_pow_length (f a)
    rw [Nat.mod_eq_of_lt h',
      Nat.mod_eq_of_lt (h'.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp h)))]

private theorem polyRaw_field {q c j : α → ℕ} (hq : PolyRaw q) (hc : PolyRaw c) (hj : PolyRaw j) :
    PolyRaw fun a => field (q a) (c a) (j a) :=
  polyRaw_mod_two_pow (polyRaw_div_two_pow hc (.natMul hq hj)) hq

attribute [local fun_prop] PolyRaw.le polyRaw_field

private theorem polyRaw_liveB {tab : α → List (ℕ × ℕ)} {q c x : α → ℕ} (ht : PolyRaw tab)
    (hq : PolyRaw q) (hc : PolyRaw c) (hx : PolyRaw x) :
    PolyRaw fun a => liveB (tab a) (q a) (c a) (x a) := by
  unfold liveB
  fun_prop

private theorem polyRaw_allLive {tab : α → List (ℕ × ℕ)} {q c k : α → ℕ} {p : α → ℕ → Bool}
    (ht : PolyRaw tab) (hq : PolyRaw q) (hc : PolyRaw c) (hk : PolyRaw k)
    (hp : PolyRaw fun r : α × ℕ => p r.1 r.2) :
    PolyRaw fun a => allLive (tab a) (q a) (c a) (k a) (p a) := by
  have h : PolyRaw fun r : α × ℕ => liveB (tab r.1) (q r.1) (c r.1) r.2 :=
    polyRaw_liveB (by fun_prop) (by fun_prop) (by fun_prop) .snd
  unfold allLive
  fun_prop

attribute [local fun_prop] polyRaw_liveB polyRaw_allLive

private theorem polyRaw_stepB {tab : α → List (ℕ × ℕ)} {q x y c c' : α → ℕ} (ht : PolyRaw tab)
    (hq : PolyRaw q) (hx : PolyRaw x) (hy : PolyRaw y) (hc : PolyRaw c) (hc' : PolyRaw c') :
    PolyRaw fun a => stepB (tab a) (q a) (x a) (y a) (c a) (c' a) := by
  unfold stepB
  fun_prop

attribute [local fun_prop] polyRaw_stepB

private theorem polyRaw_coherentB {tab : α → List (ℕ × ℕ)} {q c : α → ℕ} (ht : PolyRaw tab)
    (hq : PolyRaw q) (hc : PolyRaw c) : PolyRaw fun a => coherentB (tab a) (q a) (c a) := by
  unfold coherentB
  fun_prop

private theorem polyRaw_boxesB {tab : α → List (ℕ × ℕ)} {q c c' : α → ℕ} (ht : PolyRaw tab)
    (hq : PolyRaw q) (hc : PolyRaw c) (hc' : PolyRaw c') :
    PolyRaw fun a => boxesB (tab a) (q a) (c a) (c' a) := by
  unfold boxesB
  fun_prop

attribute [local fun_prop] polyRaw_coherentB polyRaw_boxesB

private theorem polyRaw_diamondsB {tab : α → List (ℕ × ℕ)} {q c : α → ℕ} {L : α → List ℕ}
    (ht : PolyRaw tab) (hq : PolyRaw q) (hL : PolyRaw L) (hc : PolyRaw c) :
    PolyRaw fun a => diamondsB (tab a) (q a) (L a) (c a) := by
  unfold diamondsB
  fun_prop

attribute [local fun_prop] polyRaw_diamondsB

-- The number of bits of a field is a polynomial in the number of nodes.
theorem exists_width_eval : ∃ p : Polynomial ℕ, ∀ n, p.eval n = width n :=
  ⟨.X + (.X * .X + 1 + 2 * (.X * .X * (.X * .X))) + .X * .X + 1, fun n => by simp [width]⟩

private theorem polyRaw_width {n : α → ℕ} (hn : PolyRaw n) : PolyRaw fun a => width (n a) := by
  obtain ⟨p, hp⟩ := exists_width_eval
  exact (PolyRaw.polyEval p hn).congr fun a => hp _

attribute [local fun_prop] polyRaw_width

private theorem polyRaw_coherentCodes : PolyRaw fun p : List (ℕ × ℕ) × List Bool =>
    coherentCodes p.1 (width p.1.length) p.2 := by
  obtain ⟨w, hw⟩ := exists_width_eval
  have h : PolyRaw fun p : List (ℕ × ℕ) × List Bool =>
      2 ^ (width p.1.length * (p.1.length * (p.1.length + 1))) := by
    refine Cslib.Complexity.Classes.QMA.Hardness.polyRaw_two_pow (by fun_prop)
      (w * (.X * (.X + 1))) fun p => ?_
    have h₁ : p.1.length ≤ (bitEncode p).length :=
      (PolyRaw.length_le_encode_list p.1).trans (PolyRaw.length_encode_fst_le p)
    have h₂ := MetaMathlibExt.TM2Composition.eval_mono (w * (.X * (.X + 1))) h₁
    simpa [hw] using h₂
  unfold coherentCodes
  exact .filter_comp (.take_comp (by fun_prop) h) (by fun_prop)

-- Elimination runs in polynomial time in the table and the padding.
theorem polyRaw_survives :
    PolyRaw fun p : List (ℕ × ℕ) × List Bool => survives p.1 p.2 := by
  obtain ⟨r, hr⟩ := PolyRaw.length_bound polyRaw_coherentCodes
  have h : PolyRaw fun p : List (ℕ × ℕ) × List Bool =>
      survivors p.1 (width p.1.length) p.2 := by
    refine PolyRaw.iterate_ctx (c := fun p => coherentCodes p.1 (width p.1.length) p.2)
      (l := fun p : List (ℕ × ℕ) × List Bool => p.2)
      (g := fun p L => L.filter (diamondsB p.1 (width p.1.length) L)) polyRaw_coherentCodes .snd
      (.filter_comp .snd (by fun_prop)) r fun p t ht => ?_
    refine (Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist ?_).trans (hr p)
    clear ht
    induction t with
    | zero => exact List.Sublist.refl _
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact List.filter_sublist.trans ih
  unfold survives
  fun_prop

end PolyTime

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
