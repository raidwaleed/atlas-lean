/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.Satisfiability
public import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.TokenScan

/-!
# Truth annotations of token lists

Every position of the token list of an LTL formula is the start of one subformula. An annotation
gives a truth value to each position at each time. If it satisfies the equation of the token at
each position and time (`required`), and no until formula is postponed forever, then it gives the
truth values of the subformulas along the word (`annotation_iff`); conversely, these truth values
are such an annotation (`truthAt_eq_required`, `truthAt_fair`).

This is the truth-annotation tableau of `CSLibExt.Logics.LTL.Tableau`, with one bit for each
position of the token list in place of a nested tuple. As there, the construction follows the
truth-annotation form of the LTL tableau argument of Vardi and Wolper, LICS 1986.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete

open Cslib.LTL Cslib.LTL.Word

set_option autoImplicit false

/-! ### Subformulas at positions -/

/-- **Position of a second argument.** For a list $l$ of natural numbers and a position $i$, this is
the position $i + 1 + r$, where $r$ is the number of tokens of the first formula of the part of $l$
that starts at position $i + 1$. When the token at position $i$ of the token list of an LTL formula
is a conjunction or an until, this is the position at which its second argument starts. -/
@[expose] public def second (l : List ℕ) (i : ℕ) : ℕ := i + 1 + firstLength (l.drop (i + 1))

/-- **The truth value required at a position.** Let $l$ be a list of natural numbers, let $A$ give a
truth value to each token, and let $b$ and $b'$ give a truth value to each position, at one time and
at the next. For a position $i$ let $j$ be the position of its second argument in $l$. The value
required at position $i$ with token $t$ is

* true for $t = 2$ (truth);
* $\neg b(i + 1)$ for $t = 6$ (negation);
* $b(i + 1) \wedge b(j)$ for $t = 12$ (conjunction);
* $b'(i + 1)$ for $t = 20$ (next);
* $b(j) \vee (b(i + 1) \wedge b'(i))$ for $t = 30$ (until);
* $A(t)$ for every other $t$. -/
@[expose] public def required (l : List ℕ) (A : ℕ → Bool) (b b' : ℕ → Bool) (t i : ℕ) : Bool :=
  if t = 2 then true else if t = 6 then !b (i + 1) else if t = 12 then b (i + 1) && b (second l i)
  else if t = 20 then b' (i + 1) else if t = 30 then b (second l i) || (b (i + 1) && b' i) else A t

private theorem getElem?_of_drop {l l' : List ℕ} {i t : ℕ} (h : l.drop i = t :: l') :
    l[i]? = some t ∧ l.drop (i + 1) = l' := by
  constructor
  · have := congrArg (·[0]?) h
    simpa using this
  · rw [← List.tail_drop, h, List.tail_cons]

private theorem drop_second {l rest : List ℕ} {i : ℕ} {φ ψ : Formula ℕ}
    (h : l.drop (i + 1) = φ.tokens ++ (ψ.tokens ++ rest)) :
    l.drop (second l i) = ψ.tokens ++ rest := by
  rw [second, h, firstLength_tokens, ← List.drop_drop, h, List.drop_left]

private theorem required_atom (l : List ℕ) (A b b' : ℕ → Bool) (a i : ℕ) :
    required l A b b' (a * a) i = A (a * a) := by
  obtain ⟨h₂, h₆, h₁₂, h₂₀, h₃₀⟩ := mul_self_ne a
  simp [required, *]

private theorem until_iff {A B U : ℕ → Prop} (step : ∀ n, U n ↔ B n ∨ (A n ∧ U (n + 1)))
    (fair : ∀ N, ∃ n ≥ N, ¬ U n ∨ B n) (n : ℕ) :
    U n ↔ ∃ k, B (n + k) ∧ ∀ j < k, A (n + j) := by
  constructor
  · intro h
    obtain ⟨m, hm, hU⟩ := fair n
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d generalizing n with
    | zero => exact ⟨0, hU.resolve_left (not_not_intro h), by simp⟩
    | succ d ih =>
      rcases (step n).mp h with hB | ⟨hA, h'⟩
      · exact ⟨0, hB, by simp⟩
      · obtain ⟨k, hk, hj⟩ := ih (n + 1) h' (by rwa [Nat.add_right_comm, Nat.add_assoc])
        refine ⟨k + 1, by rwa [← Nat.add_assoc, Nat.add_right_comm], fun j hjk => ?_⟩
        rcases j with _ | j
        · exact hA
        · have := hj j (by omega)
          rwa [Nat.add_right_comm] at this
  · rintro ⟨k, hB, hA⟩
    induction k generalizing n with
    | zero => exact (step n).mpr (.inl hB)
    | succ k ih =>
      refine (step n).mpr (.inr ⟨hA 0 (by omega), ih (n + 1) ?_ fun j hj => ?_⟩)
      · rwa [Nat.add_right_comm]
      · have := hA (j + 1) (by omega)
        rwa [← Nat.add_assoc, Nat.add_right_comm] at this

variable {Symbol : Type} {v : Symbol → ℕ → Prop} {w : Cslib.ωSequence Symbol} {l : List ℕ}

/-- **Annotations with the required values are truth values.** Let $w$ be an infinite word, let $v$
say which atoms in $\mathbb{N}$ hold on each letter, and let $l$ be a list of natural numbers. Let
$A_n$ give a truth value to each token and $V_n$ to each position, for every time $n$, such that

* for every atom $a$, $A_n(a^2)$ is true if and only if $a$ holds on the letter $w_n$;
* for every position $i$ of $l$, with token $t$, $V_n(i)$ is the value required at position $i$ with
  token $t$ by $A_n$, by $V_n$ at the same time and by $V_{n+1}$ at the next time;
* for every position $i$ of $l$ with token $30$ (until), there are arbitrarily large $n$ for which
  $V_n(i)$ is false or $V_n(j)$ is true, where $j$ is the position of the second argument of $i$.

If the tokens of an LTL formula $\varphi$ stand in $l$ from position $i$ on, then for every $n$,
$V_n(i)$ is true if and only if $\varphi$ holds at time $n$ of $w$.

Source: derived here, after the tableau argument of Vardi and Wolper, LICS 1986. -/
public theorem annotation_iff {A V : ℕ → ℕ → Bool} (hA : ∀ n a, A n (a * a) = true ↔ v (w n) a)
    (hV : ∀ n i t, l[i]? = some t → V n i = required l (A n) (V n) (V (n + 1)) t i)
    (hF : ∀ i, l[i]? = some 30 → ∀ N, ∃ n ≥ N, V n i = false ∨ V n (second l i) = true) :
    ∀ (φ : Formula ℕ) (i : ℕ) (rest : List ℕ), l.drop i = φ.tokens ++ rest →
      ∀ n, V n i = true ↔ SatisfiesAt v w n φ := by
  intro φ
  induction φ with
  | atom a =>
    intro i rest h n
    rw [Formula.tokens, pair_zero, List.singleton_append] at h
    rw [hV n i _ (getElem?_of_drop h).1, required_atom, hA, satisfiesAt_atom]
  | top =>
    intro i rest h n
    rw [hV n i 2 (getElem?_of_drop h).1]
    exact iff_of_true rfl trivial
  | not φ ih =>
    intro i rest h n
    obtain ⟨h₁, h₂⟩ := getElem?_of_drop (t := 6) h
    rw [hV n i 6 h₁]
    change (!V n (i + 1)) = true ↔ ¬ SatisfiesAt v w n φ
    rw [← ih _ _ h₂ n]
    simp
  | next φ ih =>
    intro i rest h n
    obtain ⟨h₁, h₂⟩ := getElem?_of_drop (t := 20) h
    rw [hV n i 20 h₁, satisfiesAt_next, ← ih _ _ h₂ (n + 1)]
    rfl
  | and φ ψ ih₁ ih₂ =>
    intro i rest h n
    rw [Formula.tokens, List.cons_append, List.cons_append, List.append_assoc] at h
    obtain ⟨h₁, h₂⟩ := getElem?_of_drop (t := 12) h
    rw [hV n i 12 h₁]
    change (V n (i + 1) && V n (second l i)) = true ↔ SatisfiesAt v w n φ ∧ SatisfiesAt v w n ψ
    rw [Bool.and_eq_true, ih₁ _ _ h₂ n, ih₂ _ _ (drop_second h₂) n]
  | «until» φ ψ ih₁ ih₂ =>
    intro i rest h n
    rw [Formula.tokens, List.cons_append, List.cons_append, List.append_assoc] at h
    obtain ⟨h₁, h₂⟩ := getElem?_of_drop (t := 30) h
    rw [until_iff (U := fun n => V n i = true) (B := fun n => V n (second l i) = true)
      (A := fun n => V n (i + 1) = true) (fun n => ?_) (fun N => ?_) n]
    · simp only [ih₁ _ _ h₂, ih₂ _ _ (drop_second h₂)]
      rw [SatisfiesAt, Satisfies.until_iff]
      simp only [satisfiesAt_drop]
    · rw [hV n i 30 h₁]
      change (V n (second l i) || (V n (i + 1) && V (n + 1) i)) = true ↔ _
      rw [Bool.or_eq_true, Bool.and_eq_true]
    · simpa only [Bool.not_eq_true] using hF i h₁ N

/-! ### The annotation of a word -/

private theorem exists_subformula (φ : Formula ℕ) : ∀ i < φ.tokens.length,
    ∃ (ψ : Formula ℕ) (rest : List ℕ), φ.tokens.drop i = ψ.tokens ++ rest := by
  have two (φ ψ : Formula ℕ) (h₁ : ∀ i < φ.tokens.length,
      ∃ (χ : Formula ℕ) (rest : List ℕ), φ.tokens.drop i = χ.tokens ++ rest)
      (h₂ : ∀ i < ψ.tokens.length,
        ∃ (χ : Formula ℕ) (rest : List ℕ), ψ.tokens.drop i = χ.tokens ++ rest) :
      ∀ i < (φ.tokens ++ ψ.tokens).length, ∃ (χ : Formula ℕ) (rest : List ℕ),
        (φ.tokens ++ ψ.tokens).drop i = χ.tokens ++ rest := by
    intro i hi
    rcases Nat.lt_or_ge i φ.tokens.length with h | h
    · obtain ⟨χ, rest, he⟩ := h₁ i h
      exact ⟨χ, rest ++ ψ.tokens, by
        rw [List.drop_append_of_le_length h.le, he, List.append_assoc]⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [List.length_append] at hi
      obtain ⟨χ, rest, he⟩ := h₂ j (by omega)
      exact ⟨χ, rest, by rw [← List.drop_drop, List.drop_left, he]⟩
  induction φ with
  | atom a => exact fun i hi => ⟨.atom a, [], by
      obtain rfl : i = 0 := by simpa [Formula.tokens] using hi
      simp⟩
  | top => exact fun i hi => ⟨.top, [], by
      obtain rfl : i = 0 := by simpa [Formula.tokens] using hi
      simp⟩
  | not φ ih =>
    rintro (_ | i) hi
    · exact ⟨.not φ, [], by simp⟩
    · exact ih i (by simpa [Formula.tokens] using hi)
  | next φ ih =>
    rintro (_ | i) hi
    · exact ⟨.next φ, [], by simp⟩
    · exact ih i (by simpa [Formula.tokens] using hi)
  | and φ ψ ih₁ ih₂ =>
    rintro (_ | i) hi
    · exact ⟨.and φ ψ, [], by simp⟩
    · exact two φ ψ ih₁ ih₂ i (by simpa [Formula.tokens] using hi)
  | «until» φ ψ ih₁ ih₂ =>
    rintro (_ | i) hi
    · exact ⟨.until φ ψ, [], by simp⟩
    · exact two φ ψ ih₁ ih₂ i (by simpa [Formula.tokens] using hi)

private theorem tokens_append_inj {φ ψ : Formula ℕ} {r s : List ℕ}
    (h : φ.tokens ++ r = ψ.tokens ++ s) : φ = ψ := by
  have h₁ := Formula.parseFuel_tokens φ r (φ.tokens.length + ψ.tokens.length) (by omega)
  have h₂ := Formula.parseFuel_tokens ψ s (φ.tokens.length + ψ.tokens.length) (by omega)
  rw [h, h₂] at h₁
  simpa using (Prod.mk.inj (Option.some.inj h₁)).1.symm

open Classical in
/-- **Truth value of the subformula at a position.** Let $w$ be an infinite word, let $v$ say which
atoms in $\mathbb{N}$ hold on each letter, and let $l$ be a list of natural numbers. The value at
time $n$ and position $i$ is true if and only if there is an LTL formula whose tokens stand in $l$
from position $i$ on and which holds at time $n$ of $w$. -/
public noncomputable def truthAt (v : Symbol → ℕ → Prop) (w : Cslib.ωSequence Symbol) (l : List ℕ)
    (n i : ℕ) : Bool :=
  decide (∃ (φ : Formula ℕ) (rest : List ℕ), l.drop i = φ.tokens ++ rest ∧ SatisfiesAt v w n φ)

private theorem truthAt_iff {i : ℕ} {φ : Formula ℕ} {rest : List ℕ}
    (h : l.drop i = φ.tokens ++ rest) (n : ℕ) :
    truthAt v w l n i = true ↔ SatisfiesAt v w n φ := by
  classical
  rw [truthAt, decide_eq_true_eq]
  constructor
  · rintro ⟨ψ, s, h', hs⟩
    rwa [tokens_append_inj (h.symm.trans h')]
  · exact fun hs => ⟨φ, rest, h, hs⟩

/-- **No truth beyond the end of a token list.** For every infinite word, every choice of the atoms
which hold on each letter, every list $l$ of natural numbers, every position $i$ with $i \ge |l|$
and every time $n$, the truth value of the subformula at position $i$ at time $n$ is false. -/
public theorem truthAt_of_length_le {i : ℕ} (h : l.length ≤ i) (n : ℕ) :
    truthAt v w l n i = false := by
  classical
  rw [truthAt, decide_eq_false_iff_not]
  rintro ⟨φ, rest, h', -⟩
  rw [List.drop_eq_nil_of_le h] at h'
  cases φ <;> simp [Formula.tokens] at h'

/-- **The truth value at the root.** Let $w$ be an infinite word, let $v$ say which atoms in
$\mathbb{N}$ hold on each letter, and let $\varphi$ be an LTL formula. The truth value at time $0$
of the subformula at position $0$ of the token list of $\varphi$ is true if and only if $w$
satisfies $\varphi$ under $v$. -/
public theorem truthAt_zero (φ : Formula ℕ) :
    truthAt v w φ.tokens 0 0 = true ↔ Satisfies v w φ :=
  (truthAt_iff (rest := []) (by simp) 0).trans satisfiesAt_zero

/-- **Truth values of subformulas are the required ones.** Let $w$ be an infinite word, let $v$ say
which atoms in $\mathbb{N}$ hold on each letter, and let $l$ be the token list of an LTL formula.
For every time $n$ let $A_n$ give a truth value to each token such that, for every atom $a$,
$A_n(a^2)$ is true if and only if $a$ holds on the letter $w_n$. Then for every $n$ and every
position $i$ of $l$, with token $t$, the truth value of the subformula at position $i$ at time $n$
is the value required at position $i$ with token $t$ by $A_n$ and by the truth values of the
subformulas at the times $n$ and $n + 1$. -/
public theorem truthAt_eq_required {φ : Formula ℕ} {A : ℕ → ℕ → Bool}
    (hA : ∀ n a, A n (a * a) = true ↔ v (w n) a) (n i t : ℕ) (hi : φ.tokens[i]? = some t) :
    truthAt v w φ.tokens n i = required φ.tokens (A n) (truthAt v w φ.tokens n)
      (truthAt v w φ.tokens (n + 1)) t i := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨ψ, rest, h⟩ := exists_subformula φ i hlt
  rw [Bool.eq_iff_iff, truthAt_iff h]
  cases ψ with
  | atom a =>
    rw [Formula.tokens, pair_zero, List.singleton_append] at h
    obtain rfl := Option.some.inj (hi.symm.trans (getElem?_of_drop h).1)
    rw [required_atom, hA, satisfiesAt_atom]
  | top =>
    obtain rfl := Option.some.inj (hi.symm.trans (getElem?_of_drop (t := 2) h).1)
    exact iff_of_true trivial rfl
  | not ψ =>
    obtain ⟨h₁, h₂⟩ := getElem?_of_drop (t := 6) h
    obtain rfl := Option.some.inj (hi.symm.trans h₁)
    change ¬ SatisfiesAt v w n ψ ↔ (!truthAt v w φ.tokens n (i + 1)) = true
    rw [← truthAt_iff h₂]
    simp
  | next ψ =>
    obtain ⟨h₁, h₂⟩ := getElem?_of_drop (t := 20) h
    obtain rfl := Option.some.inj (hi.symm.trans h₁)
    rw [satisfiesAt_next, ← truthAt_iff h₂]
    rfl
  | and ψ χ =>
    rw [Formula.tokens, List.cons_append, List.cons_append, List.append_assoc] at h
    obtain ⟨h₁, h₂⟩ := getElem?_of_drop (t := 12) h
    obtain rfl := Option.some.inj (hi.symm.trans h₁)
    change SatisfiesAt v w n ψ ∧ SatisfiesAt v w n χ ↔ (truthAt v w φ.tokens n (i + 1) &&
      truthAt v w φ.tokens n (second φ.tokens i)) = true
    rw [Bool.and_eq_true, truthAt_iff h₂, truthAt_iff (drop_second h₂)]
  | «until» ψ χ =>
    have h' := h
    rw [Formula.tokens, List.cons_append, List.cons_append, List.append_assoc] at h
    obtain ⟨h₁, h₂⟩ := getElem?_of_drop (t := 30) h
    obtain rfl := Option.some.inj (hi.symm.trans h₁)
    change _ ↔ (truthAt v w φ.tokens n (second φ.tokens i) || (truthAt v w φ.tokens n (i + 1) &&
      truthAt v w φ.tokens (n + 1) i)) = true
    rw [Bool.or_eq_true, Bool.and_eq_true, truthAt_iff h₂, truthAt_iff (drop_second h₂),
      truthAt_iff h', SatisfiesAt, Satisfies.until_expansion, ← satisfiesAt_next]
    rfl

/-- **No until formula is postponed forever.** Let $w$ be an infinite word, let $v$ say which
atoms in $\mathbb{N}$ hold on each letter, let $l$ be the token list of an LTL formula, and let $i$
be a position of $l$ with token $30$ (until). For every $N \in \mathbb{N}$ there is a time
$n \ge N$ at which the truth value of the subformula at position $i$ is false or that of the
subformula at the position of its second argument is true. -/
public theorem truthAt_fair {φ : Formula ℕ} {i : ℕ} (hi : φ.tokens[i]? = some 30) (N : ℕ) :
    ∃ n ≥ N, truthAt v w φ.tokens n i = false ∨
      truthAt v w φ.tokens n (second φ.tokens i) = true := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨ψ, rest, h⟩ := exists_subformula φ i hlt
  by_cases hN : truthAt v w φ.tokens N i = false
  · exact ⟨N, le_rfl, .inl hN⟩
  rw [Bool.not_eq_false, truthAt_iff h] at hN
  cases ψ with
  | «until» ψ χ =>
    rw [Formula.tokens, List.cons_append, List.cons_append, List.append_assoc] at h
    obtain ⟨-, h₂⟩ := getElem?_of_drop (t := 30) h
    obtain ⟨k, hk, -⟩ := Satisfies.until_iff.mp hN
    exact ⟨N + k, Nat.le_add_right _ _, .inr ((truthAt_iff (drop_second h₂) _).mpr
      (satisfiesAt_drop.mp hk))⟩
  | atom a =>
    rw [Formula.tokens, pair_zero, List.singleton_append] at h
    exact absurd (Option.some.inj ((getElem?_of_drop h).1.symm.trans hi)) (mul_self_ne a).2.2.2.2
  | top => cases Option.some.inj ((getElem?_of_drop (t := 2) h).1.symm.trans hi)
  | not ψ => cases Option.some.inj ((getElem?_of_drop (t := 6) h).1.symm.trans hi)
  | next ψ => cases Option.some.inj ((getElem?_of_drop (t := 20) h).1.symm.trans hi)
  | and ψ χ => cases Option.some.inj ((getElem?_of_drop (t := 12) h).1.symm.trans hi)

end MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
