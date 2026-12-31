/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2

/-!
# Signed inversion sequences avoiding four length-2 signed patterns

Both avoidance classes in Theorem 3 (C23) are encoded by one distinguished word or a pair
of positions, giving `n ^ 2 + 1` words of length `n`. Equality of these counts proves
Wilf-equivalence, and coefficient comparison proves the generating-function identity.

Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C23).
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

private abbrev Entry := ℕ × Bool
private abbrev Code (n : ℕ) := Unit ⊕ (Fin n × Fin n)
private def patterns (s : Bool) : Finset SignedPattern2 :=
  if s then {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
    ⟨.lt, false, false⟩}
  else {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
    ⟨.eq, false, false⟩}
private def rule (s : Bool) (x y : Entry) : Prop :=
  if s then
    (x.2 = true ∧ y.2 = true → x.1 ≠ y.1) ∧
    (x.2 = true ∧ y.2 = false → x.1 ≤ y.1) ∧
    (x.2 = false → y.1 ≤ x.1)
  else
    (x.2 = true ∧ y.2 = true → x.1 = y.1) ∧
    (x.2 = true ∧ y.2 = false → y.1 ≤ x.1) ∧
    (x.2 = false ∧ y.2 = false → x.1 ≠ y.1)
private def valid (s : Bool) {n : ℕ} (e : Fin n → Entry) : Prop :=
  (∀ i, (e i).1 ≤ i.val) ∧ ∀ i j, i < j → rule s (e i) (e j)
private theorem valid_iff (s : Bool) {n : ℕ} (e : Fin n → Entry) :
    valid s e ↔ (∀ i, (e i).1 ≤ i.val) ∧
      ∀ p ∈ patterns s, ¬ SignedInvSeqContains e p := by
  rw [signedInvSeqAvoids_iff_pairs]
  refine and_congr_right fun _ => forall₃_congr fun i j _ => ?_
  cases s <;> cases hi : (e i).2 <;> cases hj : (e j).2 <;>
    simp [rule, patterns, hi, hj, Nat.compare_eq_lt, Nat.compare_eq_gt]; omega
private def word (s : Bool) {n : ℕ} : Code n → Fin n → Entry
  | .inl _ => fun i => (i.val, s)
  | .inr (a, b) => fun i =>
      if s then
        if a.val ≤ b.val then
          if i.val < a.val then (i.val, true)
          else if a.val < b.val ∧ i.val = b.val then (a.val, true) else (a.val, false)
        else
          if i.val ≤ b.val then (i.val, true)
          else if i.val < a.val then (b.val + 1, false) else (b.val, false)
      else
        if i.val < a.val then (i.val, false)
        else if a.val < b.val ∧ i.val = b.val then (a.val, false) else (min a.val b.val, true)
private theorem word_valid (s : Bool) {n : ℕ} (c : Code n) : valid s (word s c) := by
  cases c with
  | inl u =>
      constructor
      · intro i; simp [word]
      · intro i j hij
        have hv : i.val < j.val := hij
        cases s <;> simp [word, rule] <;> omega
  | inr p =>
      obtain ⟨a, b⟩ := p
      constructor
      · intro i
        cases s <;> simp only [word, Bool.false_eq_true, ↓reduceIte]
        · split_ifs <;> simp <;> omega
        · split_ifs <;> simp <;> omega
      · intro i j hij
        have hij' : i.val < j.val := hij
        cases s <;> simp only [word, Bool.false_eq_true, ↓reduceIte]
        · split_ifs <;> simp_all [rule] <;> omega
        · split_ifs <;> simp_all [rule] <;> omega
private theorem b_at {n : ℕ} (a b : Fin n) :
    word false (.inr (a, b)) a = (min a.val b.val, true) := by
  simp only [word, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp_all; omega
/-- For `a.val < b.val`, the word of the code `(a, b)` has entry `(a.val, s)` at position `b`. -/
private theorem word_at_b (s : Bool) {n : ℕ} {a b : Fin n} (h : a.val < b.val) :
    word s (.inr (a, b)) b = (a.val, s) := by
  cases s <;> simp [word, h, h.le] <;> omega
/-- For a sign `s`, a code `c : Code n`, a magnitude `v ≤ n` and a tag `t`, if every entry of
`word s c` satisfies `rule s` with `(v, t)`, then `word s c` followed by `(v, t)` is the word of a
code of length `n + 1`. -/
private theorem extend (s : Bool) {n : ℕ} (c : Code n) (v : ℕ) (t : Bool) (hv : v ≤ n)
    (hr : ∀ i, rule s (word s c i) (v, t)) :
    ∃ d : Code (n + 1), word s d = Fin.snoc (word s c) (v, t) := by
  have snoc (d : Code (n + 1)) (hd : ∀ i : Fin n, word s d i.castSucc = word s c i)
      (hl : word s d (Fin.last n) = (v, t)) :
      ∃ d : Code (n + 1), word s d = Fin.snoc (word s c) (v, t) :=
    ⟨d, funext (Fin.forall_iff_castSucc.mpr ⟨by simpa using hl, by simpa using hd⟩)⟩
  by_cases ht : t = s
  · -- The rule at position `v`, and at `a` and `b` for the code `(a, b)`, leaves only `v = n` for
    -- `.inl ()` and `v = a = b` for `(a, b)`.
    have hw (h : v < n) := hr ⟨v, h⟩
    rcases c with _ | ⟨a, b⟩
    · obtain rfl : v = n := by grind [rule, word]
      exact snoc (.inl ()) (fun _ => rfl) (by simp [word, ht])
    · obtain ⟨rfl, rfl⟩ : v = a.val ∧ a = b := by
        have ha := hr a
        have hb := hr b
        cases s <;> grind [rule, word]
      refine snoc (.inr (a.castSucc, Fin.last n)) (fun i => ?_) ?_ <;> grind [word]
  · -- The code `(a, b)` is kept if `v = min a b`; in every other case the new code is `(n, v)`.
    have hw (h : v + 1 < n) := hr ⟨v + 1, h⟩
    rcases c with _ | ⟨a, b⟩
    · have hn : s = true → n ≤ v + 1 := by grind [rule, word]
      refine snoc (.inr (Fin.last n, ⟨v, by omega⟩)) (fun i => ?_) ?_ <;> grind [word]
    · obtain rfl | ⟨rfl, hva, rfl⟩ : v = min a.val b.val ∨ s = true ∧ v + 1 = a.val ∧ a = b := by
        have ha := hr a
        have hb := hr b
        cases s <;> grind [rule, word]
      · exact snoc (.inr (a.castSucc, b.castSucc)) (fun _ => rfl) (by grind [word])
      · refine snoc (.inr (Fin.last n, ⟨v, by omega⟩)) (fun i => ?_) ?_ <;> grind [word]
private theorem representation (s : Bool) (n : ℕ) (e : Fin n → Entry) (he : valid s e) :
    ∃ c : Code n, word s c = e := by
  induction n with
  | zero => exact ⟨.inl (), funext fun i => i.elim0⟩
  | succ n ih =>
      have hp : valid s (Fin.init e) :=
        ⟨fun i => he.1 i.castSucc, fun i j hij =>
          he.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
      obtain ⟨c, hc⟩ := ih (Fin.init e) hp
      let x := e (Fin.last n)
      have hb : x.1 ≤ n := he.1 (Fin.last n)
      have hr : ∀ i, rule s (word s c i) x := by
        intro i
        rw [hc]
        exact he.2 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
      obtain ⟨d, hd⟩ := extend s c x.1 x.2 hb hr
      exact ⟨d, hd.trans (by rw [hc]; exact Fin.snoc_init_self e)⟩
private def pivot {n : ℕ} (a b : Fin n) : Fin n :=
  ⟨if a.val ≤ b.val then a.val else b.val + 1, by split_ifs <;> omega⟩
private theorem c_at {n : ℕ} (a b : Fin n) :
    (word true (.inr (a, b)) (pivot a b)).2 = false := by
  simp only [word, pivot, ↓reduceIte]
  split_ifs <;> simp_all; omega
private theorem c_before {n : ℕ} (a b i : Fin n) (hi : i.val < (pivot a b).val) :
    (word true (.inr (a, b)) i).2 = true := by
  simp only [word, pivot, ↓reduceIte] at hi ⊢
  split_ifs at hi ⊢ <;> simp_all
private theorem c_final {n : ℕ} (a b i : Fin n)
    (ha : a.val ≤ i.val) (hb : b.val ≤ i.val) :
    (word true (.inr (a, b)) i).1 = min a.val b.val := by
  simp only [word, ↓reduceIte]
  split_ifs <;> simp_all <;> omega
/-- For `a b : Fin n`, the first position in the word of `(a, b)` with sign different from `s`
is `pivot a b` if `s` is `true` and `a` if `s` is `false`. -/
private theorem word_pivot (s : Bool) {n : ℕ} (a b : Fin n) :
    IsLeast {i | (word s (.inr (a, b)) i).2 ≠ s} (if s then pivot a b else a) := by
  constructor
  · cases s <;> simp [b_at, c_at]
  · intro i hi
    apply le_of_not_gt
    intro h
    apply hi
    cases s
    · have hia : i.val < a.val := h
      simp [word, hia]
    · exact c_before a b i h

/-- For `a b b' : Fin n` with `a ≤ b`, equal words for `(a, b)` and `(a, b')` with sign `s`
imply `b' ≤ b`: otherwise only the second word would have sign `s` at `b'`. -/
private theorem word_second_le {s : Bool} {n : ℕ} {a b b' : Fin n} (hab : a.val ≤ b.val)
    (h : word s (.inr (a, b)) = word s (.inr (a, b'))) : b'.val ≤ b.val := by
  by_contra! hlt
  have ha := lt_of_le_of_lt hab hlt
  have ht := congrArg Prod.snd (congrFun h b')
  rw [word_at_b s ha] at ht
  cases s <;> simp [word, hab, ha.not_gt, hlt.ne'] at ht

/-- For `a a' b : Fin n` with `b < a`, equal words for `(a, b)` and `(a', b)` with sign `true`
imply `a' ≤ a`: the magnitude at `a` cannot still be `b.val + 1`. -/
private theorem c_first_le {n : ℕ} {a a' b : Fin n} (hba : b.val < a.val)
    (h : word true (.inr (a, b)) = word true (.inr (a', b))) : a'.val ≤ a.val := by
  by_contra! hlt
  have ht := congrArg Prod.fst (congrFun h a)
  simp [word, hba.not_ge, (hba.trans hlt).not_ge, hlt] at ht

/-- For each sign `s` and length `n`, the word determines its code. -/
private theorem word_injective (s : Bool) (n : ℕ) : Function.Injective (word s : Code n → _) := by
  have hne (a b : Fin n) : word s (.inr (a, b)) ≠ word s (.inl ()) := by
    intro h
    apply (word_pivot s a b).1
    rw [h]
    rfl
  rintro (_ | ⟨a, b⟩) (_ | ⟨a', b'⟩) h
  · rfl
  · exact (hne _ _ h.symm).elim
  · exact (hne _ _ h).elim
  have hp := word_pivot s a b
  rw [h] at hp
  have he := hp.unique (word_pivot s a' b')
  have hm : min a.val b.val = min a'.val b'.val := by
    cases s
    · have haa : a = a' := he
      subst a'
      simpa only [b_at] using congrArg Prod.fst (congrFun h a)
    · let i : Fin n := ⟨n - 1, by omega⟩
      have hi (j : Fin n) : j.val ≤ i.val := by dsimp [i]; omega
      rw [← c_final a b i (hi a) (hi b), ← c_final a' b' i (hi a') (hi b'), h]
  -- The first disagreement is at the minimum exactly when `a ≤ b`.
  have hab : a.val ≤ b.val ↔ a'.val ≤ b'.val := by
    have hv := congrArg Fin.val he
    cases s <;> simp [pivot] at hv
    · omega
    · split_ifs at hv <;> omega
  by_cases hl : a.val ≤ b.val
  · have hl' := hab.mp hl
    have haa : a = a' := Fin.ext (by omega)
    subst a'
    rw [Fin.ext (le_antisymm (word_second_le hl' h.symm) (word_second_le hl h))]
  · have hl' := mt hab.mpr hl
    have hbb : b = b' := Fin.ext (by omega)
    subst b'
    have haa : a = a' := by
      cases s
      · exact he
      · exact Fin.ext (le_antisymm (c_first_le (lt_of_not_ge hl') h.symm)
          (c_first_le (lt_of_not_ge hl) h))
    rw [haa]
private theorem count_formula (s : Bool) (n : ℕ) :
    signedInvAvoidCount (patterns s) n = n ^ 2 + 1 := by
  let f : Code n → {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val) ∧
      ∀ p ∈ patterns s, ¬ SignedInvSeqContains e p} :=
    fun c => ⟨word s c, (valid_iff s _).mp (word_valid s c)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      exact word_injective s n (congrArg Subtype.val h)
    · intro e
      obtain ⟨c, hc⟩ := representation s n e.val ((valid_iff s _).mpr e.property)
      exact ⟨c, Subtype.ext hc⟩
  rw [signedInvAvoidCount_eq_card, ← Nat.card_congr (Equiv.ofBijective f hf)]
  simp [Code, pow_two, Nat.add_comm]
private theorem generating_function :
    (1 - X) ^ 3 * signedInvAvoidGF (patterns false) = 1 - X + 2 * X ^ 2 := by
  let F := signedInvAvoidGF (patterns false)
  change (1 - X) ^ 3 * F = 1 - X + 2 * X ^ 2
  have expand : (1 - X) ^ 3 * F =
      F - (X * F + X * F + X * F) +
        (X * (X * F) + X * (X * F) + X * (X * F)) - X * (X * (X * F)) := by
    ring
  rw [expand]
  ext n
  rcases n with _ | _ | _ | n
  · norm_num [F, signedInvAvoidGF, coeff_X, coeff_zero_X_mul, coeff_signedInvAvoidGF, count_formula]
  · norm_num [F, coeff_X, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_signedInvAvoidGF, count_formula]
  · norm_num [F, coeff_X, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_signedInvAvoidGF, count_formula]
  · simp only [map_add, map_sub, coeff_succ_X_mul, F,
      coeff_signedInvAvoidGF, count_formula]
    norm_num [coeff_X]
    ring

/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar1, \bar01, 00\}$.** For a set $B$
of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B = \{\bar1\bar0, \bar0\bar1, \bar01, 00\}$ and $C = \{\bar10, \bar0\bar0, 0\bar1, 01\}$. Then
$|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and $(1 - x)^3 F_B(x) = 1 - x + 2x^2$, that is,
$F_B(x) = (1 - x + 2x^2)/(1 - x)^3$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C23) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_00 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.lt, false, false⟩} ∧
    ((1 - X) ^ 3) * signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.eq, false, false⟩} =
      1 - X + 2 * X ^ 2
    := by
  constructor
  · funext n
    change signedInvAvoidCount (patterns false) n = signedInvAvoidCount (patterns true) n
    rw [count_formula, count_formula]
  · exact generating_function

end

end MetaMathlibExt
