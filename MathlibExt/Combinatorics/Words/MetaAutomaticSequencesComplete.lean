/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.CobhamUniformMorphism
public import MathlibExt.Combinatorics.Words.MetaAutomaticOne
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwo
public import MathlibExt.Combinatorics.Words.RegularSequence
public import MathlibExt.Combinatorics.Words.RightSpecialFactors
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import MathlibExt.Combinatorics.Words.Automatic
import MathlibExt.Combinatorics.Words.BalancedNestedXor
import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO
import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticTwoComplexityFormula
import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDFAO
import MathlibExt.Combinatorics.Words.RegularSequenceRepresentation

/-!
# Remaining theorems on meta-automatic sequences

This module completes the formalization of Campbell and Cloitre's *Meta-Automatic Sequences*
(Journal of Integer Sequences 29 (2026), Article 26.4.1):

* `metaAutomaticOne_small`: first sixteen terms of `ℳ₁`.
* `isKAutomaticSequence_of_digit_recurrence`: Allouche–Shallit criterion (Theorem 2).
* `metaAutomaticOne_morphism_coding`: `ℳ₁` as a coding of a `4`-uniform morphism (Corollary 16).
* `metaAutomaticTwo_affine`: pair recurrence, `4`-automaticity, and `4`-state DFAO for `ℳ₂`
  (Theorem 20).
* `rightSpecial_count_regular`: right-special factor counts of `k`-automatic binary words are
  `k`-regular, and `k`-automatic when bounded (Lemma 28).
* `metaAutomaticTwo_complexity_two_pow`: factor complexity of `ℳ₂` at powers of two
  (Proposition 36).
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Initial terms and morphism coding of `ℳ₁` -/

/-- **First sixteen terms of $\mathcal{M}_1$.** Writing the values of the meta-automatic sequence
$\mathcal{M}_1$ as $0$ and $1$, the terms $\mathcal{M}_1(0), \dots, \mathcal{M}_1(15)$ are
$0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Section 3. -/
public theorem metaAutomaticOne_small : (List.range 16).map metaAutomaticOne =
    [false, true, true, false, true, false, true, false, true, false, true, false, false,
      true, false, true] := by
  simp [List.range_succ, metaAutomaticOne]

/-- **$\mathcal{M}_1$ as a coding of a uniform morphism fixed point.** Let $\sigma$ be the
$4$-uniform morphism on $\{0, 1, 2, 3\}$ with $\sigma(0) = 0112$, $\sigma(1) = 1230$,
$\sigma(2) = 2301$ and $\sigma(3) = 3023$, and write $\sigma(c)_r$ for the letter of $\sigma(c)$
at position $r$, counted from $0$. There is a sequence $w : \mathbb{N} \to \mathbb{N}$ with
$w(0) = 0$ and $w(4n + r) = \sigma(w(n))_r$ for all $n \in \mathbb{N}$ and $r < 4$, such that,
reading the values of the meta-automatic sequence $\mathcal{M}_1$ as $0$ and $1$,
$\mathcal{M}_1(n) = w(n) \bmod 2$ for every $n \in \mathbb{N}$. In other words, $\mathcal{M}_1$
is the image of the fixed point of $\sigma$ starting with $0$ under the coding $0, 2 \mapsto 0$,
$1, 3 \mapsto 1$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Corollary 16 (`jis-2026-26.4.1-cor-16`). -/
public theorem metaAutomaticOne_morphism_coding :
    ∃ w : ℕ → ℕ, w 0 = 0 ∧
      (∀ n r, r < 4 → w (4 * n + r) =
        ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD (w n) []).getD r 0) ∧
      ∀ n, metaAutomaticOne n = decide (w n % 2 = 1) := by
  let step (q d : ℕ) : ℕ :=
    ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD q []).getD d 0
  let w (n : ℕ) : ℕ := (Nat.digits 4 n).reverse.foldl step 0
  refine ⟨w, by simp [w, Nat.digits_zero], ?_, metaAutomaticOne_dfao.2⟩
  intro n r hr
  by_cases h0 : 4 * n + r = 0
  · have hn : n = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hn hr0
    simp [w, step, Nat.digits_zero]
  · have hdig : Nat.digits 4 (4 * n + r) = r :: Nat.digits 4 n := by
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 4) h0]
      have hmod : (4 * n + r) % 4 = r := by omega
      have hdiv : (4 * n + r) / 4 = n := by omega
      rw [hmod, hdiv]
    simp only [w, hdig, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl

/-! ### Pair recurrence and DFAO of `ℳ₂` -/

private def m2Table (q d : ℕ) : ℕ :=
  ([[0, 1, 3, 2], [2, 3, 1, 0], [3, 2, 0, 1], [1, 0, 2, 3]].getD q []).getD d 0

private def m2Trans (q d : Fin 4) : Fin 4 :=
  ⟨m2Table q.val d.val, by fin_cases q <;> fin_cases d <;> decide⟩

private theorem m2Trans_foldl (ds : List ℕ) (hds : ∀ d ∈ ds, d < 4) (q : Fin 4) :
    (ds.foldl (fun s d => m2Trans s (Fin.ofNat 4 d)) q).val =
      ds.foldl m2Table q.val := by
  induction ds generalizing q with
  | nil => rfl
  | cons d ds ih =>
    have hd : d < 4 := hds d (List.mem_cons_self ..)
    have hrest : ∀ x ∈ ds, x < 4 := fun x hx => hds x (List.mem_cons_of_mem d hx)
    simp only [List.foldl_cons]
    rw [ih hrest]
    congr 1
    simp [m2Trans, Fin.ofNat, Nat.mod_eq_of_lt hd]

/-- **Pair recurrence and $4$-automaticity of $\mathcal{M}_2$.** Read the meta-automatic
sequence $\mathcal{M}_2$ as taking values in $\{0, 1\}$, write $\oplus$ for addition modulo $2$,
and let $s(n) = (\mathcal{M}_2(n), \mathcal{M}_2(2n + \mathcal{M}_2(n)))$. For every $n \ge 0$,
writing $s(n) = (x, y)$, we have $s(4n) = (y, x \oplus y)$, $s(4n+1) = (y \oplus 1, x \oplus y)$,
$s(4n+2) = (y \oplus 1, x \oplus y \oplus 1)$ and $s(4n+3) = (y, x \oplus y \oplus 1)$.
Moreover, $\mathcal{M}_2$ is $4$-automatic, and it is computed by a four-state automaton: there
are maps $\delta : \{0, 1, 2, 3\} \times \{0, 1, 2, 3\} \to \{0, 1, 2, 3\}$ and
$\tau : \{0, 1, 2, 3\} \to \{0, 1\}$ such that for every $n$, $\mathcal{M}_2(n) = \tau(q)$, where
$q$ is the state reached from the state $0$ by reading the base-$4$ digits of $n$ with $\delta$,
most significant digit first (for $n = 0$ no digit is read, so $q = 0$).

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 20 (`jis-2026-26.4.1-thm-20`). -/
public theorem metaAutomaticTwo_affine (s : ℕ → Bool × Bool)
    (hs : ∀ m, s m = (metaAutomaticTwo m,
      metaAutomaticTwo (2 * m + (metaAutomaticTwo m).toNat))) :
    (∀ n, s (4 * n) = ((s n).2, xor (s n).1 (s n).2) ∧
      s (4 * n + 1) = (!(s n).2, xor (s n).1 (s n).2) ∧
      s (4 * n + 2) = (!(s n).2, !xor (s n).1 (s n).2) ∧
      s (4 * n + 3) = ((s n).2, !xor (s n).1 (s n).2)) ∧
    IsKAutomaticSequence 4 metaAutomaticTwo ∧
    ∃ δ : Fin 4 → Fin 4 → Fin 4, ∃ τ : Fin 4 → Bool, ∀ n,
      metaAutomaticTwo n =
        τ ((Nat.digits 4 n).reverse.foldl (fun q d => δ q (Fin.ofNat 4 d)) 0) := by
  have hodd : ∀ m, metaAutomaticTwo (2 * m + 1) = !metaAutomaticTwo (2 * m) := fun m => by
    have hb := metaAutomaticTwo_balanced m
    cases h : metaAutomaticTwo (2 * m) <;> cases h' : metaAutomaticTwo (2 * m + 1) <;>
      simp [h, h'] at hb ⊢
  have h4 : ∀ n,
      metaAutomaticTwo (4 * n) = (s n).2 ∧
      metaAutomaticTwo (4 * n + 1) = !(s n).2 ∧
      metaAutomaticTwo (4 * n + 2) = !(s n).2 ∧
      metaAutomaticTwo (4 * n + 3) = (s n).2 := by
    intro n
    rw [hs n]
    dsimp only
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [metaAutomaticTwo]
    · obtain ⟨h0, h1, h2, h3⟩ := metaAutomaticTwo_rec n
      have h0' := h0 hn
      have h1' := h1 hn
      have h2' : metaAutomaticTwo (4 * n + 2) =
          !metaAutomaticTwo (2 * n + (metaAutomaticTwo n).toNat) := by
        rw [h2]
        cases hx : metaAutomaticTwo n
        · simp [hodd n]
        · simp [hodd n]
      exact ⟨h0', h1'.trans (congrArg Bool.not h0'), h2',
        h3.trans (by rw [h2', Bool.not_not])⟩
  have hrec : ∀ n, s (4 * n) = ((s n).2, xor (s n).1 (s n).2) ∧
      s (4 * n + 1) = (!(s n).2, xor (s n).1 (s n).2) ∧
      s (4 * n + 2) = (!(s n).2, !xor (s n).1 (s n).2) ∧
      s (4 * n + 3) = ((s n).2, !xor (s n).1 (s n).2) := by
    intro n
    obtain ⟨f0, f1, f2, f3⟩ := h4 n
    obtain ⟨g0, g1, g2, g3⟩ := h4 (2 * n)
    obtain ⟨k0, k1, k2, k3⟩ := h4 (2 * n + 1)
    obtain ⟨heven, hodd'⟩ := metaAutomaticTwo_recover n
    have hsn1 : (s n).1 = metaAutomaticTwo n := by rw [hs n]
    have hsn2 : (s n).2 = metaAutomaticTwo (2 * n + (metaAutomaticTwo n).toNat) := by rw [hs n]
    have hs2n : (s (2 * n)).2 = (s n).1 := by
      have hr := (metaAutomaticTwo_recover (2 * n)).1
      rw [hs (2 * n)]
      dsimp only
      have he4 : metaAutomaticTwo (2 * (2 * n)) = (s n).2 := by
        simpa [show 2 * (2 * n) = 4 * n by omega] using f0
      rw [he4] at hr
      have h2n : metaAutomaticTwo (2 * n) = xor (s n).1 (s n).2 := by
        rw [heven, ← hsn2, ← hsn1]
      rw [h2n] at hr ⊢
      generalize hz : metaAutomaticTwo (2 * (2 * n) + (xor (s n).1 (s n).2).toNat) = z at hr ⊢
      generalize hx : (s n).1 = x at hr ⊢
      generalize hy : (s n).2 = y at hr ⊢
      cases x <;> cases y <;> cases z <;> simp at hr ⊢
    have hs2n1 : (s (2 * n + 1)).2 = (s n).1 := by
      have hr := (metaAutomaticTwo_recover (2 * n + 1)).1
      rw [hs (2 * n + 1)]
      dsimp only
      have he4 : metaAutomaticTwo (2 * (2 * n + 1)) = !(s n).2 := by
        simpa [show 2 * (2 * n + 1) = 4 * n + 2 by omega] using f2
      rw [he4] at hr
      have h2n1 : metaAutomaticTwo (2 * n + 1) = !xor (s n).1 (s n).2 := by
        rw [hodd', ← hsn2, ← hsn1]
      rw [h2n1] at hr ⊢
      generalize hz :
        metaAutomaticTwo (2 * (2 * n + 1) + (!xor (s n).1 (s n).2).toNat) = z at hr ⊢
      generalize hx : (s n).1 = x at hr ⊢
      generalize hy : (s n).2 = y at hr ⊢
      cases x <;> cases y <;> cases z <;> simp at hr ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs (4 * n), f0]
      refine Prod.ext rfl ?_
      cases hy : (s n).2
      · simpa [show 2 * (4 * n) + 0 = 4 * (2 * n) by omega, hs2n] using g0
      · simpa [show 2 * (4 * n) + 1 = 4 * (2 * n) + 1 by omega, hs2n] using g1
    · rw [hs (4 * n + 1), f1]
      refine Prod.ext rfl ?_
      cases hy : (s n).2
      · simpa [show 2 * (4 * n + 1) + 1 = 4 * (2 * n) + 3 by omega, hs2n] using g3
      · simpa [show 2 * (4 * n + 1) + 0 = 4 * (2 * n) + 2 by omega, hs2n] using g2
    · rw [hs (4 * n + 2), f2]
      refine Prod.ext rfl ?_
      cases hy : (s n).2
      · simpa [show 2 * (4 * n + 2) + 1 = 4 * (2 * n + 1) + 1 by omega, hs2n1] using k1
      · simpa [show 2 * (4 * n + 2) + 0 = 4 * (2 * n + 1) by omega, hs2n1] using k0
    · rw [hs (4 * n + 3), f3]
      refine Prod.ext rfl ?_
      cases hy : (s n).2
      · simpa [show 2 * (4 * n + 3) + 0 = 4 * (2 * n + 1) + 2 by omega, hs2n1] using k2
      · simpa [show 2 * (4 * n + 3) + 1 = 4 * (2 * n + 1) + 3 by omega, hs2n1] using k3
  have hauto : IsKAutomaticSequence 4 metaAutomaticTwo := by
    obtain ⟨w, hw0, hwstep, hwout⟩ := metaAutomaticTwo_morphism_coding
    have hwlt : ∀ n, w n < 4 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · omega
        · have hdiv := ih (n / 4) (Nat.div_lt_self hn (by decide))
          have hmod : n % 4 < 4 := Nat.mod_lt n (by decide)
          have hst := hwstep (n / 4) (n % 4) hmod
          rw [Nat.div_add_mod] at hst
          rw [hst]
          interval_cases w (n / 4) <;> interval_cases n % 4 <;> decide
    let u : ℕ → Fin 4 := fun n => ⟨w n, hwlt n⟩
    apply (cobham_automatic_iff_uniform_morphic metaAutomaticTwo (by decide : 2 ≤ 4)).2
    refine ⟨by decide, 4, by decide, fun q => List.ofFn (m2Trans q), fun _ => List.length_ofFn,
      0, [1, 3, 2], by decide, by decide, u, Fin.ext hw0, ?_,
      fun q => decide (q.val % 2 = 1), hwout⟩
    intro n j hj
    have hj' : j < (List.ofFn (m2Trans (u n))).length := by
      simpa only [List.length_ofFn] using hj
    rw [List.getD_eq_getElem _ _ hj', List.getElem_ofFn]
    exact Fin.ext (hwstep n j hj).symm
  refine ⟨hrec, hauto, m2Trans, fun q => decide (q.val % 2 = 1), fun n => ?_⟩
  rw [metaAutomaticTwo_dfao n]
  have hds : ∀ d ∈ (Nat.digits 4 n).reverse, d < 4 := fun d hd =>
    Nat.digits_lt_base (by decide : 1 < 4) (List.mem_reverse.mp hd)
  have hfold := m2Trans_foldl _ hds 0
  change decide ((Nat.digits 4 n).reverse.foldl m2Table 0 % 2 = 1) =
    decide (((Nat.digits 4 n).reverse.foldl (fun q d => m2Trans q (Fin.ofNat 4 d)) 0).val % 2 = 1)
  rw [hfold]
  rfl

/-! ### Factor complexity of `ℳ₂` at powers of two -/

/-- **Factor complexity of $\mathcal{M}_2$ at powers of two.** Let $p(n)$ be the factor
complexity of the meta-automatic sequence $\mathcal{M}_2$, and let $k \ge 3$. If $3 \mid k$, then
$p(2^k) = 5 \cdot 2^{k-1} - 2$; if $3 \nmid k$, then $p(2^k) = 3 \cdot 2^k - 2$. Moreover,
$p(2^{k+3}) = 8\, p(2^k) + 14$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 36 (`jis-2026-26.4.1-prop-36`). -/
public theorem metaAutomaticTwo_complexity_two_pow (k : ℕ) (hk : 3 ≤ k) :
    (3 ∣ k → wordFactorComplexity metaAutomaticTwo (2 ^ k) = 5 * 2 ^ (k - 1) - 2) ∧
      (¬ 3 ∣ k → wordFactorComplexity metaAutomaticTwo (2 ^ k) = 3 * 2 ^ k - 2) ∧
      wordFactorComplexity metaAutomaticTwo (2 ^ (k + 3)) =
        8 * wordFactorComplexity metaAutomaticTwo (2 ^ k) + 14 := by
  have hval : ∀ m : ℕ, 3 ≤ m →
      (3 ∣ m → wordFactorComplexity metaAutomaticTwo (2 ^ m) = 5 * 2 ^ (m - 1) - 2) ∧
      (¬ 3 ∣ m → wordFactorComplexity metaAutomaticTwo (2 ^ m) = 3 * 2 ^ m - 2) := by
    intro m hm
    have h2le : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by decide : 1 < 2) m
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    have hpow_ge : 2 ≤ 2 ^ (m - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hform := metaAutomaticTwo_complexity_formula.2 (2 ^ m) h2le
    rw [hlog] at hform
    constructor
    · intro hdvd
      have hmod : m % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have h := (hform.1 hmod).1 (Nat.le_succ _)
      zify [show 2 ≤ 5 * 2 ^ (m - 1) by omega]
      rw [h, hpow]
      push_cast
      ring
    · intro hndvd
      have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
      have h : (wordFactorComplexity metaAutomaticTwo (2 ^ m) : ℤ) =
          2 * (2 ^ m : ℕ) + ((2 ^ m : ℤ) - 2) := by
        rcases hmod with hm1 | hm2
        · exact (hform.2.1 hm1).1 (Nat.le_succ _)
        · exact hform.2.2 hm2
      zify [show 2 ≤ 3 * 2 ^ m by omega]
      rw [h]
      push_cast
      ring
  obtain ⟨h1, h2⟩ := hval k hk
  obtain ⟨h1', h2'⟩ := hval (k + 3) (by omega)
  refine ⟨h1, h2, ?_⟩
  by_cases hdvd : 3 ∣ k
  · have hdvd' : 3 ∣ k + 3 := dvd_add hdvd (dvd_refl 3)
    rw [h1 hdvd, h1' hdvd']
    have hpow : 2 ^ (k + 3 - 1) = 8 * 2 ^ (k - 1) := by
      rw [show k + 3 - 1 = (k - 1) + 3 by omega, pow_add]
      ring
    have hge : 2 ≤ 5 * 2 ^ (k - 1) := by
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [hpow]
    omega
  · have hndvd' : ¬ 3 ∣ k + 3 := fun h => hdvd (by
      have := Nat.dvd_sub h (dvd_refl 3)
      simpa using this)
    rw [h2 hdvd, h2' hndvd']
    have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by
      rw [pow_add]
      ring
    have hge : 2 ≤ 3 * 2 ^ k := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    rw [hpow]
    omega

/-! ### Allouche–Shallit criterion for automatic sequences -/

/-- **Allouche–Shallit criterion for automatic sequences.** Let $A$ be a finite set,
$U : \mathbb{N} \to A$ a sequence and $q \ge 2$ a natural number. Let $t, a, b, n_0$ be natural
numbers, let $P$ be the set of pairs $(i, j')$ of natural numbers with $i \le t$, $j' < q^i$ and
$(i, j') \ne (0, 0)$, and for each natural number $j$ let $f_j$ map families of elements of $A$
indexed by the disjoint union of $\{0, 1, \dots, a + b\}$ and $P$ to $A$. Suppose that for all
$n \ge n_0$ and $j < q^{t+1}$, $U(q^{t+1} n + j)$ is the value of $f_j$ at the family sending
$k \in \{0, \dots, a + b\}$ to $U(n + k - a)$ and $(i, j') \in P$ to $U(q^i n + j')$, where
$n + k - a$ is read as $0$ when it is negative. Then $U$ is $q$-automatic.

The arguments $U(n - a), \dots, U(n + b)$ are truncated only when $n < a$, which is harmless
since only large $n$ matter; the paper notes that the order of the arguments plays no role.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 2, quoting Allouche and Shallit
(2012), Theorem 2.2 (`jis-2026-26.4.1-thm-2`). -/
public theorem isKAutomaticSequence_of_digit_recurrence {A : Type} [Fintype A]
    (U : ℕ → A) (q : ℕ) (hq : 2 ≤ q) (t a b n₀ : ℕ)
    (f : ℕ → ((Fin (a + b + 1) ⊕
      {p : ℕ × ℕ // p.1 ≤ t ∧ p.2 < q ^ p.1 ∧ p ≠ (0, 0)}) → A) → A)
    (hf : ∀ n, n₀ ≤ n → ∀ j, j < q ^ (t + 1) →
      U (q ^ (t + 1) * n + j) =
        f j (Sum.elim (fun i => U (n + i - a)) (fun p => U (q ^ p.1.1 * n + p.1.2)))) :
    IsKAutomaticSequence q U := by
  rw [← isKAutomatic_iff_isKAutomaticSequence]
  refine ⟨hq, ?_⟩
  let M : ℕ := max (max a b) 1
  let D : ℕ := M * q ^ (t + 1)
  let N₀ : ℕ := max (n₀ + M + a) D
  have hM1 : 1 ≤ M := le_max_right _ _
  have haM : a ≤ M := (le_max_left a b).trans (le_max_left _ _)
  have hbM : b ≤ M := (le_max_right a b).trans (le_max_left _ _)
  have hqt1_ge : 2 ≤ q ^ (t + 1) := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqt1_pos : (0 : ℤ) < (q ^ (t + 1) : ℕ) := by positivity
  -- Finite index set `(i, j, d)` with `i ≤ t`, `j < q ^ i`, `-D ≤ d ≤ D`.
  let Idx := { p : ℕ × ℕ × ℤ //
    p.1 ≤ t ∧ p.2.1 < q ^ p.1 ∧ -(D : ℤ) ≤ p.2.2 ∧ p.2.2 ≤ (D : ℤ) }
  have hIdxFin : Finite Idx := by
    let emb : Idx → Fin (t + 1) × Fin (q ^ t) × Fin (2 * D + 1) := fun x =>
      (⟨x.1.1, by omega⟩,
       ⟨x.1.2.1, lt_of_lt_of_le x.2.2.1 (Nat.pow_le_pow_right (by omega) x.2.1)⟩,
       ⟨(x.1.2.2 + D).toNat, by omega⟩)
    refine Finite.of_injective emb fun x y hxy => ?_
    have h1 : x.1.1 = y.1.1 := by simpa [emb] using congrArg (fun z => z.1.val) hxy
    have h2 : x.1.2.1 = y.1.2.1 := by simpa [emb] using congrArg (fun z => z.2.1.val) hxy
    have h3 : (x.1.2.2 + D).toNat = (y.1.2.2 + D).toNat := by
      simpa [emb] using congrArg (fun z => z.2.2.val) hxy
    have h3' : x.1.2.2 = y.1.2.2 := by
      have hx := x.2.2.2.1
      have hy := y.2.2.2.1
      omega
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3'))
  -- Window tuple `V k r n : Idx → A` evaluating `U` around `q^k (n + N₀) + r`.
  let V (k r n : ℕ) : Idx → A := fun x =>
    U (((q ^ (k + x.1.1) * (n + N₀) + q ^ x.1.1 * r + x.1.2.1 : ℕ) : ℤ) + x.1.2.2).toNat
  -- One-step transition `Ψ s : (Idx → A) → (Idx → A)` for a base-`q` digit `s < q`.
  let Ψ (s : Fin q) (v : Idx → A) : Idx → A := fun x =>
    if hi : x.1.1 < t then
      v ⟨(x.1.1 + 1, q ^ x.1.1 * s.val + x.1.2.1, x.1.2.2), by
        refine ⟨by omega, ?_, x.2.2.2.1, x.2.2.2.2⟩
        have hlt : q ^ x.1.1 * s.val + x.1.2.1 < q ^ x.1.1 * (s.val + 1) := by
          have := x.2.2.1
          nlinarith
        calc q ^ x.1.1 * s.val + x.1.2.1
            < q ^ x.1.1 * (s.val + 1) := hlt
          _ ≤ q ^ x.1.1 * q := Nat.mul_le_mul_left _ s.isLt
          _ = q ^ (x.1.1 + 1) := (pow_succ q x.1.1).symm⟩
    else
      let z : ℤ := ((q ^ t * s.val + x.1.2.1 : ℕ) : ℤ) + x.1.2.2
      let c : ℤ := z / (q ^ (t + 1) : ℕ)
      let j₁ : ℕ := (z % (q ^ (t + 1) : ℕ)).toNat
      have hit : x.1.1 = t := by omega
      have hqs : q ^ t * s.val + x.1.2.1 < q ^ (t + 1) := by
        have hxlt : x.1.2.1 < q ^ t := by simpa [hit] using x.2.2.1
        calc q ^ t * s.val + x.1.2.1
            < q ^ t * (s.val + 1) := by nlinarith
          _ ≤ q ^ t * q := Nat.mul_le_mul_left _ s.isLt
          _ = q ^ (t + 1) := (pow_succ q t).symm
      have hc_lo : -(M : ℤ) ≤ c := by
        dsimp only [c, z]
        rw [Int.le_ediv_iff_mul_le hqt1_pos]
        have hxlo : -(D : ℤ) ≤ x.1.2.2 := x.2.2.2.1
        have hD : (D : ℤ) = (M : ℤ) * (q ^ (t + 1) : ℕ) := by simp [D]
        nlinarith
      have hc_hi : c ≤ (M : ℤ) := by
        have hlt : z < ((M : ℤ) + 1) * (q ^ (t + 1) : ℕ) := by
          have hxhi : x.1.2.2 ≤ (D : ℤ) := x.2.2.2.2
          have hD : (D : ℤ) = (M : ℤ) * (q ^ (t + 1) : ℕ) := by simp [D]
          have hqs' : ((q ^ t * s.val + x.1.2.1 : ℕ) : ℤ) < (q ^ (t + 1) : ℕ) := by
            exact_mod_cast hqs
          dsimp only [z]
          nlinarith
        have hdiv_lt : c < (M : ℤ) + 1 := (Int.ediv_lt_iff_lt_mul hqt1_pos).2 (by linarith)
        omega
      f j₁ (Sum.elim
        (fun ℓ => v ⟨(0, 0, c + (ℓ.val : ℤ) - a), by
          have hD : (D : ℤ) = (M : ℤ) * (q ^ (t + 1) : ℕ) := by simp [D]
          have hqt' : (2 : ℤ) ≤ (q ^ (t + 1) : ℕ) := by exact_mod_cast hqt1_ge
          refine ⟨Nat.zero_le t, by simp, ?_, ?_⟩ <;> dsimp only <;> nlinarith [ℓ.isLt]⟩)
        (fun p => v ⟨(p.1.1, p.1.2, (q ^ p.1.1 : ℕ) * c), by
          have hD : (D : ℤ) = (M : ℤ) * (q ^ (t + 1) : ℕ) := by simp [D]
          have hqp : ((q ^ p.1.1 : ℕ) : ℤ) ≤ (q ^ (t + 1) : ℕ) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : p.1.1 ≤ t + 1)
          have hqp0 : (0 : ℤ) ≤ (q ^ p.1.1 : ℕ) := by positivity
          refine ⟨p.2.1, p.2.2.1, ?_, ?_⟩ <;> dsimp only <;> nlinarith⟩))
  have hstep : ∀ k r n (s : Fin q), V (k + 1) (q * r + s.val) n = Ψ s (V k r n) := by
    intro k r n s
    funext x
    dsimp only [Ψ]
    split_ifs with hi
    · dsimp only [V]
      congr 1
      have harg : q ^ (k + 1 + x.1.1) * (n + N₀) + q ^ x.1.1 * (q * r + s.val) + x.1.2.1 =
          q ^ (k + (x.1.1 + 1)) * (n + N₀) + q ^ (x.1.1 + 1) * r +
            (q ^ x.1.1 * s.val + x.1.2.1) := by
        rw [show k + 1 + x.1.1 = k + (x.1.1 + 1) by omega, pow_succ]
        ring
      rw [harg]
    · have hit : x.1.1 = t := by omega
      set z : ℤ := ((q ^ t * s.val + x.1.2.1 : ℕ) : ℤ) + x.1.2.2
      set c : ℤ := z / (q ^ (t + 1) : ℕ)
      set j₁ : ℕ := (z % (q ^ (t + 1) : ℕ)).toNat
      have hqs : q ^ t * s.val + x.1.2.1 < q ^ (t + 1) := by
        have hxlt : x.1.2.1 < q ^ t := by simpa [hit] using x.2.2.1
        calc q ^ t * s.val + x.1.2.1
            < q ^ t * (s.val + 1) := by nlinarith
          _ ≤ q ^ t * q := Nat.mul_le_mul_left _ s.isLt
          _ = q ^ (t + 1) := (pow_succ q t).symm
      have hc_lo : -(M : ℤ) ≤ c := by
        rw [show c = z / (q ^ (t + 1) : ℕ) from rfl, Int.le_ediv_iff_mul_le hqt1_pos]
        have hxlo : -(D : ℤ) ≤ x.1.2.2 := x.2.2.2.1
        have hD : (D : ℤ) = (M : ℤ) * (q ^ (t + 1) : ℕ) := by simp [D]
        have hz_ge : -(D : ℤ) ≤ z := by dsimp only [z]; omega
        nlinarith
      have hmod_nonneg : 0 ≤ z % (q ^ (t + 1) : ℕ) := Int.emod_nonneg z (ne_of_gt hqt1_pos)
      have hmod_lt : z % (q ^ (t + 1) : ℕ) < (q ^ (t + 1) : ℕ) := Int.emod_lt_of_pos z hqt1_pos
      have hj₁_lt : j₁ < q ^ (t + 1) := by omega
      have hj₁_coe : (j₁ : ℤ) = z % (q ^ (t + 1) : ℕ) := Int.toNat_of_nonneg hmod_nonneg
      have hz_eq : (q ^ (t + 1) : ℕ) * c + (j₁ : ℤ) = z := by
        rw [hj₁_coe]
        exact Int.mul_ediv_add_emod z (q ^ (t + 1) : ℕ)
      let mZ : ℤ := ((q ^ k * (n + N₀) + r : ℕ) : ℤ) + c
      have hmZ_ge : (n₀ + a : ℤ) ≤ mZ := by
        have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
        have hN₀ : n₀ + M + a ≤ N₀ := le_max_left _ _
        have h1 : (N₀ : ℤ) ≤ (q ^ k * (n + N₀) + r : ℕ) := by
          exact_mod_cast (show N₀ ≤ q ^ k * (n + N₀) + r by nlinarith)
        dsimp only [mZ]
        omega
      let m : ℕ := mZ.toNat
      have hm_coe : (m : ℤ) = mZ := Int.toNat_of_nonneg (by omega)
      have hm_ge : n₀ ≤ m := by omega
      have hma_ge : a ≤ m := by omega
      have hmain : (((q ^ (k + 1 + x.1.1) * (n + N₀) + q ^ x.1.1 * (q * r + s.val) +
            x.1.2.1 : ℕ) : ℤ) + x.1.2.2).toNat = q ^ (t + 1) * m + j₁ := by
        apply Int.ofNat.inj
        have hnn : 0 ≤ ((q ^ (k + 1 + x.1.1) * (n + N₀) + q ^ x.1.1 * (q * r + s.val) +
            x.1.2.1 : ℕ) : ℤ) + x.1.2.2 := by
          have hqk1 : 1 ≤ q ^ (k + 1 + x.1.1) := Nat.one_le_pow _ q (by omega)
          have hDN : D ≤ N₀ := le_max_right _ _
          have h1 : (D : ℤ) ≤ (q ^ (k + 1 + x.1.1) * (n + N₀) +
              q ^ x.1.1 * (q * r + s.val) + x.1.2.1 : ℕ) := by
            have hle : N₀ ≤ q ^ (k + 1 + x.1.1) * (n + N₀) := by nlinarith
            exact_mod_cast (show D ≤ q ^ (k + 1 + x.1.1) * (n + N₀) +
              q ^ x.1.1 * (q * r + s.val) + x.1.2.1 by omega)
          have hxlo : -(D : ℤ) ≤ x.1.2.2 := x.2.2.2.1
          omega
        change ((((q ^ (k + 1 + x.1.1) * (n + N₀) + q ^ x.1.1 * (q * r + s.val) +
            x.1.2.1 : ℕ) : ℤ) + x.1.2.2).toNat : ℤ) = ((q ^ (t + 1) * m + j₁ : ℕ) : ℤ)
        rw [Int.toNat_of_nonneg hnn]
        push_cast
        rw [hm_coe, hj₁_coe, hit]
        dsimp only [mZ]
        have hpow : (q : ℤ) ^ (k + 1 + t) = (q : ℤ) ^ (t + 1) * (q : ℤ) ^ k := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : (q : ℤ) ^ t * (q : ℤ) = (q : ℤ) ^ (t + 1) := (pow_succ (q : ℤ) t).symm
        have hz' : (q : ℤ) ^ (t + 1) * c + z % ((q ^ (t + 1) : ℕ) : ℤ) =
            (q : ℤ) ^ t * (s.val : ℤ) + (x.1.2.1 : ℤ) + x.1.2.2 := by
          rw [← hj₁_coe]
          simpa [z] using hz_eq
        have hcast : ((q ^ k * (n + N₀) + r : ℕ) : ℤ) =
            (q : ℤ) ^ k * ((n : ℤ) + (N₀ : ℤ)) + (r : ℤ) := by push_cast; ring
        rw [hcast]
        linear_combination hz'.symm + hpow * ((n : ℤ) + (N₀ : ℤ)) + hpow2 * (r : ℤ)
      dsimp only [V]
      rw [hmain, hf m hm_ge j₁ hj₁_lt]
      congr 1
      funext arg
      cases arg with
      | inl ℓ =>
        simp only [Sum.elim_inl]
        congr 1
        apply Int.ofNat.inj
        change ((m + ℓ.val - a : ℕ) : ℤ) =
          ((((q ^ (k + 0) * (n + N₀) + q ^ 0 * r + 0 : ℕ) : ℤ) +
            (c + (ℓ.val : ℤ) - a)).toNat : ℤ)
        have hnn : 0 ≤ ((q ^ (k + 0) * (n + N₀) + q ^ 0 * r + 0 : ℕ) : ℤ) +
            (c + (ℓ.val : ℤ) - a) := by
          have : (m : ℤ) + ℓ.val - a =
              ((q ^ (k + 0) * (n + N₀) + q ^ 0 * r + 0 : ℕ) : ℤ) +
                (c + (ℓ.val : ℤ) - a) := by
            rw [hm_coe]; dsimp only [mZ]; simp; ring
          omega
        rw [Int.toNat_of_nonneg hnn,
          show ((m + ℓ.val - a : ℕ) : ℤ) = (m : ℤ) + ℓ.val - a by omega, hm_coe]
        dsimp only [mZ]
        simp
        ring
      | inr p =>
        simp only [Sum.elim_inr]
        congr 1
        apply Int.ofNat.inj
        change ((q ^ p.1.1 * m + p.1.2 : ℕ) : ℤ) =
          ((((q ^ (k + p.1.1) * (n + N₀) + q ^ p.1.1 * r + p.1.2 : ℕ) : ℤ) +
            (q ^ p.1.1 : ℕ) * c).toNat : ℤ)
        have harg : (q ^ p.1.1 * m + p.1.2 : ℤ) =
            ((q ^ (k + p.1.1) * (n + N₀) + q ^ p.1.1 * r + p.1.2 : ℕ) : ℤ) +
              (q ^ p.1.1 : ℕ) * c := by
          rw [hm_coe]
          dsimp only [mZ]
          push_cast
          rw [pow_add]
          ring
        have hnn : 0 ≤ ((q ^ (k + p.1.1) * (n + N₀) + q ^ p.1.1 * r + p.1.2 : ℕ) : ℤ) +
            (q ^ p.1.1 : ℕ) * c := by
          rw [← harg]
          positivity
        rw [Int.toNat_of_nonneg hnn]
        exact_mod_cast harg
  -- By induction on `k`, every `V k r` is `g ∘ V 0 0` for some `g : (Idx → A) → (Idx → A)`.
  have hcomp : ∀ k r, r < q ^ k →
      ∃ g : (Idx → A) → (Idx → A), ∀ n, V k r n = g (V 0 0 n) := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have hr0 : r = 0 := by simpa using hr
      subst hr0
      exact ⟨id, fun _ => rfl⟩
    | succ k ih =>
      intro r hr
      have hrq : r / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hr
      obtain ⟨g, hg⟩ := ih (r / q) hrq
      let s : Fin q := ⟨r % q, Nat.mod_lt r (by omega)⟩
      refine ⟨Ψ s ∘ g, fun n => ?_⟩
      have hdivmod : q * (r / q) + s.val = r := Nat.div_add_mod r q
      rw [← hdivmod, hstep k (r / q) n s, hg n]
      rfl
  -- Map from `((Idx → A) → (Idx → A)) × (Fin N₀ → A)` onto `kKernel q U`.
  let x0 : Idx := ⟨(0, 0, 0), ⟨Nat.zero_le t, by simp, by simp, by simp⟩⟩
  let decode : ((Idx → A) → (Idx → A)) × (Fin N₀ → A) → (ℕ → A) :=
    fun ⟨g, pref⟩ n =>
    if hn : n < N₀ then pref ⟨n, hn⟩ else g (V 0 0 (n - N₀)) x0
  have hfin : (Set.range decode).Finite := Set.finite_range decode
  rw [Set.finite_coe_iff]
  refine hfin.subset ?_
  rintro _ ⟨k, r, hr, rfl⟩
  obtain ⟨g, hg⟩ := hcomp k r hr
  refine ⟨(g, fun i => U (q ^ k * i.val + r)), funext fun n => ?_⟩
  dsimp only [decode]
  split_ifs with hn
  · rfl
  · rw [← hg (n - N₀)]
    dsimp only [V, x0]
    congr 1
    have hsub : n - N₀ + N₀ = n := Nat.sub_add_cancel (by omega)
    simp [hsub]
    norm_cast

/-! ### Right-special factor counts of `k`-automatic binary words -/

section RightSpecialRegular

open Matrix

/-- Evaluation of a word of `m`-tuples of base-`k` digits (LSD-first) as an `m`-tuple of
natural numbers. -/
private def tupleVal {k m : ℕ} (w : List (Fin m → Fin k)) : Fin m → ℕ :=
  fun c => baseWordValueLSD (w.map fun x => x c)

private theorem tupleVal_nil {k m : ℕ} :
    tupleVal ([] : List (Fin m → Fin k)) = fun _ => 0 := rfl

private theorem tupleVal_cons {k m : ℕ} (x : Fin m → Fin k)
    (w : List (Fin m → Fin k)) (c : Fin m) :
    tupleVal (x :: w) c = (x c).val + k * tupleVal w c := rfl

private theorem baseWordValueLSD_append {k : ℕ} (xs ys : List (Fin k)) :
    baseWordValueLSD (xs ++ ys) =
      baseWordValueLSD xs + k ^ xs.length * baseWordValueLSD ys := by
  induction xs with
  | nil => simp [baseWordValueLSD]
  | cons d xs ih =>
    change d.val + k * baseWordValueLSD (xs ++ ys) =
      (d.val + k * baseWordValueLSD xs) + k ^ (xs.length + 1) * baseWordValueLSD ys
    rw [ih, pow_succ]
    ring

private theorem baseWordValueLSD_replicate_zero {k : ℕ} (hk : 0 < k) (t : ℕ) :
    baseWordValueLSD (List.replicate t (⟨0, hk⟩ : Fin k)) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change 0 + k * baseWordValueLSD (List.replicate t (⟨0, hk⟩ : Fin k)) = 0
    rw [ih]
    simp

private theorem baseWordValueLSD_lt {k : ℕ} (ds : List (Fin k)) :
    baseWordValueLSD ds < k ^ ds.length := by
  induction ds with
  | nil => simp [baseWordValueLSD]
  | cons d ds ih =>
    change d.val + k * baseWordValueLSD ds < k ^ (ds.length + 1)
    rw [pow_succ]
    have hd : d.val < k := d.isLt
    nlinarith

private theorem tupleVal_append {k m : ℕ} (w₁ w₂ : List (Fin m → Fin k)) (c : Fin m) :
    tupleVal (w₁ ++ w₂) c = tupleVal w₁ c + k ^ w₁.length * tupleVal w₂ c := by
  simp only [tupleVal, List.map_append, baseWordValueLSD_append, List.length_map]

/-- A predicate on `Fin m → ℕ` is LSD-`k`-regular if it is recognized by a DFA reading
`m`-tuples of base-`k` digits least significant digit first (invariant under trailing zeros). -/
private def LSDReg (k m : ℕ) (P : (Fin m → ℕ) → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q₀ : Q) (δ : Q → (Fin m → Fin k) → Q) (acc : Q → Prop),
    ∀ w : List (Fin m → Fin k), acc (w.foldl δ q₀) ↔ P (tupleVal w)

private theorem lsdReg_not {k m : ℕ} {P : (Fin m → ℕ) → Prop} (h : LSDReg k m P) :
    LSDReg k m (fun v => ¬ P v) := by
  obtain ⟨Q, hQ, q₀, δ, acc, hacc⟩ := h
  exact ⟨Q, hQ, q₀, δ, fun q => ¬ acc q, fun w => not_congr (hacc w)⟩

private theorem lsdReg_and {k m : ℕ} {P₁ P₂ : (Fin m → ℕ) → Prop}
    (h₁ : LSDReg k m P₁) (h₂ : LSDReg k m P₂) :
    LSDReg k m (fun v => P₁ v ∧ P₂ v) := by
  obtain ⟨Q₁, hQ₁, q₁, δ₁, acc₁, hacc₁⟩ := h₁
  obtain ⟨Q₂, hQ₂, q₂, δ₂, acc₂, hacc₂⟩ := h₂
  refine ⟨Q₁ × Q₂, inferInstance, (q₁, q₂), fun q x => (δ₁ q.1 x, δ₂ q.2 x),
    fun q => acc₁ q.1 ∧ acc₂ q.2, fun w => ?_⟩
  have hfold : ∀ (s₁ : Q₁) (s₂ : Q₂),
      w.foldl (fun q x => (δ₁ q.1 x, δ₂ q.2 x)) (s₁, s₂) =
        (w.foldl δ₁ s₁, w.foldl δ₂ s₂) := by
    induction w with
    | nil => intro _ _; rfl
    | cons x xs ih => intro s₁ s₂; exact ih (δ₁ s₁ x) (δ₂ s₂ x)
  rw [hfold]
  dsimp only
  rw [hacc₁, hacc₂]

private theorem lsdReg_imp {k m : ℕ} {P₁ P₂ : (Fin m → ℕ) → Prop}
    (h₁ : LSDReg k m P₁) (h₂ : LSDReg k m P₂) :
    LSDReg k m (fun v => P₁ v → P₂ v) := by
  have h := lsdReg_not (lsdReg_and h₁ (lsdReg_not h₂))
  simpa [not_and_not_right, Classical.not_not] using h

private theorem lsdReg_iff {k m : ℕ} {P₁ P₂ : (Fin m → ℕ) → Prop}
    (h₁ : LSDReg k m P₁) (h₂ : LSDReg k m P₂) :
    LSDReg k m (fun v => P₁ v ↔ P₂ v) := by
  have h := lsdReg_and (lsdReg_imp h₁ h₂) (lsdReg_imp h₂ h₁)
  simpa [iff_iff_implies_and_implies] using h

private theorem lsdReg_reindex {k m₁ m₂ : ℕ} {P : (Fin m₁ → ℕ) → Prop}
    (σ : Fin m₁ → Fin m₂) (h : LSDReg k m₁ P) :
    LSDReg k m₂ (fun v => P (fun c => v (σ c))) := by
  obtain ⟨Q, hQ, q₀, δ, acc, hacc⟩ := h
  refine ⟨Q, hQ, q₀, fun q x => δ q (fun c => x (σ c)), acc, fun w => ?_⟩
  have hfold : ∀ s : Q, w.foldl (fun q x => δ q (fun c => x (σ c))) s =
      (w.map fun x c => x (σ c)).foldl δ s := by
    induction w with
    | nil => intro _; rfl
    | cons x xs ih => intro s; exact ih (δ s fun c => x (σ c))
  rw [hfold, hacc]
  have hval : tupleVal (w.map fun x c => x (σ c)) = fun c => tupleVal w (σ c) := by
    funext c
    simp [tupleVal, List.map_map, Function.comp_def]
  rw [hval]

private theorem exists_digits_ge_len {k : ℕ} (hk : 2 ≤ k) (x L : ℕ) :
    ∃ ds : List (Fin k), L ≤ ds.length ∧ baseWordValueLSD ds = x := by
  have hk1 : 1 < k := by omega
  have hk0 : 0 < k := by omega
  have hmem : ∀ d ∈ Nat.digits k x, d < k := fun d hd => Nat.digits_lt_base hk1 hd
  let base : List (Fin k) := (Nat.digits k x).pmap (fun d h => (⟨d, h⟩ : Fin k)) hmem
  have hbase_val : baseWordValueLSD base = x := by
    have hmap : base.map Fin.val = Nat.digits k x := by
      have : ∀ (l : List ℕ) (H : ∀ d ∈ l, d < k),
          (l.pmap (fun d h => (⟨d, h⟩ : Fin k)) H).map Fin.val = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons d l ih => intro H; simp [ih]
      exact this _ _
    have hof : ∀ ds : List (Fin k), baseWordValueLSD ds = Nat.ofDigits k (ds.map Fin.val) := by
      intro ds
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        change d.val + k * baseWordValueLSD ds = _
        rw [List.map_cons, Nat.ofDigits_cons, ih]
    rw [hof, hmap, Nat.ofDigits_digits]
  refine ⟨base ++ List.replicate (L - base.length) ⟨0, hk0⟩, by simp; omega, ?_⟩
  rw [baseWordValueLSD_append, hbase_val, baseWordValueLSD_replicate_zero hk0, mul_zero, add_zero]

private theorem lsdReg_exists {k m : ℕ} (hk : 2 ≤ k) {P : (Fin (m + 1) → ℕ) → Prop}
    (h : LSDReg k (m + 1) P) :
    LSDReg k m (fun v => ∃ x : ℕ, P (Fin.snoc v x)) := by
  classical
  obtain ⟨Q, hQ, q₀, δ, acc, hacc⟩ := h
  have hk0 : 0 < k := by omega
  let zeroVec : Fin m → Fin k := fun _ => ⟨0, hk0⟩
  let δ' : Set Q → (Fin m → Fin k) → Set Q := fun S x =>
    { q' | ∃ q ∈ S, ∃ c : Fin k, δ q (Fin.snoc x c) = q' }
  let acc' : Set Q → Prop := fun S =>
    ∃ q ∈ S, ∃ u : List (Fin k), acc (u.foldl (fun s c => δ s (Fin.snoc zeroVec c)) q)
  have hfold : ∀ (w : List (Fin m → Fin k)) (S : Set Q) (q' : Q),
      q' ∈ w.foldl δ' S ↔
        ∃ q ∈ S, ∃ cs : List (Fin k), cs.length = w.length ∧
          (List.zipWith Fin.snoc w cs).foldl δ q = q' := by
    intro w
    induction w with
    | nil =>
      intro S q'
      simp only [List.foldl_nil, List.length_nil, List.length_eq_zero_iff]
      constructor
      · intro hq'; exact ⟨q', hq', [], rfl, rfl⟩
      · rintro ⟨q, hq, _, rfl, rfl⟩; exact hq
    | cons x xs ih =>
      intro S q'
      simp only [List.foldl_cons, ih]
      constructor
      · rintro ⟨q₁, ⟨q, hq, c, rfl⟩, cs, hlen, hres⟩
        exact ⟨q, hq, c :: cs, by simp [hlen], by simpa [List.zipWith_cons_cons] using hres⟩
      · rintro ⟨q, hq, cs, hlen, hres⟩
        cases cs with
        | nil => simp at hlen
        | cons c cs =>
          exact ⟨δ q (Fin.snoc x c), ⟨q, hq, c, rfl⟩, cs, by simpa using hlen,
            by simpa [List.zipWith_cons_cons] using hres⟩
  have hmap_fold : ∀ (u : List (Fin k)) (q : Q),
      u.foldl (fun s c => δ s (Fin.snoc zeroVec c)) q =
        (u.map (Fin.snoc zeroVec)).foldl δ q := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons c cs ih => intro q; exact ih (δ q (Fin.snoc zeroVec c))
  refine ⟨Set Q, inferInstance, {q₀}, δ', acc', fun w => ?_⟩
  simp only [acc', hfold, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨q', ⟨cs, hlen, rfl⟩, u, hu⟩
    rw [hmap_fold, ← List.foldl_append, hacc] at hu
    refine ⟨baseWordValueLSD (cs ++ u), ?_⟩
    have htv : tupleVal (List.zipWith Fin.snoc w cs ++ u.map (Fin.snoc zeroVec)) =
        Fin.snoc (tupleVal w) (baseWordValueLSD (cs ++ u)) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last, tupleVal, List.map_append]
        have h1 : (List.zipWith (fun x c => Fin.snoc (α := fun _ => Fin k) x c) w cs).map
            (fun y => y (Fin.last m)) = cs := by
          refine List.ext_getElem (by simp [hlen]) fun t h1 h2 => ?_
          simp [Fin.snoc_last]
        have h2 : (u.map (Fin.snoc (α := fun _ => Fin k) zeroVec)).map
            (fun y => y (Fin.last m)) = u := by
          simp [List.map_map, Function.comp_def, Fin.snoc_last]
        rw [h1, h2]
      · simp only [Fin.snoc_castSucc, tupleVal, List.map_append]
        have h1 : (List.zipWith (fun x c => Fin.snoc (α := fun _ => Fin k) x c) w cs).map
            (fun y => y i.castSucc) = w.map (· i) := by
          refine List.ext_getElem (by simp [hlen]) fun t h1 h2 => ?_
          simp [Fin.snoc_castSucc]
        have h2 : (u.map (Fin.snoc (α := fun _ => Fin k) zeroVec)).map (fun y => y i.castSucc) =
            List.replicate u.length ⟨0, hk0⟩ := by
          refine List.ext_getElem (by simp) fun t h1 h2 => ?_
          simp [Fin.snoc_castSucc, zeroVec]
        rw [h1, h2, baseWordValueLSD_append, baseWordValueLSD_replicate_zero hk0, mul_zero,
          add_zero]
    rwa [← htv]
  · rintro ⟨x, hx⟩
    obtain ⟨ds, hlen, hval⟩ := exists_digits_ge_len hk x w.length
    let cs := ds.take w.length
    let u := ds.drop w.length
    have hcs_len : cs.length = w.length := by simp [cs, hlen]
    have hds_eq : cs ++ u = ds := List.take_append_drop w.length ds
    refine ⟨(List.zipWith Fin.snoc w cs).foldl δ q₀, ⟨cs, hcs_len, rfl⟩, u, ?_⟩
    rw [hmap_fold, ← List.foldl_append, hacc]
    have htv : tupleVal (List.zipWith Fin.snoc w cs ++ u.map (Fin.snoc zeroVec)) =
        Fin.snoc (tupleVal w) x := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last, tupleVal, List.map_append]
        have h1 : (List.zipWith (fun x c => Fin.snoc (α := fun _ => Fin k) x c) w cs).map
            (fun y => y (Fin.last m)) = cs := by
          refine List.ext_getElem (by simp [hcs_len]) fun t h1 h2 => ?_
          simp [Fin.snoc_last]
        have h2 : (u.map (Fin.snoc (α := fun _ => Fin k) zeroVec)).map
            (fun y => y (Fin.last m)) = u := by
          simp [List.map_map, Function.comp_def, Fin.snoc_last]
        rw [h1, h2, hds_eq, hval]
      · simp only [Fin.snoc_castSucc, tupleVal, List.map_append]
        have h1 : (List.zipWith (fun x c => Fin.snoc (α := fun _ => Fin k) x c) w cs).map
            (fun y => y i.castSucc) = w.map (· i) := by
          refine List.ext_getElem (by simp [hcs_len]) fun t h1 h2 => ?_
          simp [Fin.snoc_castSucc]
        have h2 : (u.map (Fin.snoc (α := fun _ => Fin k) zeroVec)).map (fun y => y i.castSucc) =
            List.replicate u.length ⟨0, hk0⟩ := by
          refine List.ext_getElem (by simp) fun t h1 h2 => ?_
          simp [Fin.snoc_castSucc, zeroVec]
        rw [h1, h2, baseWordValueLSD_append, baseWordValueLSD_replicate_zero hk0, mul_zero,
          add_zero]
    rwa [htv]

private theorem lsdReg_forall {k m : ℕ} (hk : 2 ≤ k) {P : (Fin (m + 1) → ℕ) → Prop}
    (h : LSDReg k (m + 1) P) :
    LSDReg k m (fun v => ∀ x : ℕ, P (Fin.snoc v x)) := by
  have h' := lsdReg_not (lsdReg_exists hk (lsdReg_not h))
  simpa using h'

/-- Atomic LSD-`k`-regular predicate: `a (v 0) = true` for a `k`-automatic binary word `a`. -/
private theorem lsdReg_auto {k : ℕ} {a : ℕ → Bool} (ha : IsKAutomaticSequence k a) :
    LSDReg k 1 (fun v => a (v 0) = true) := by
  obtain ⟨_, q, _, start, trans, out, hauto⟩ := ha
  refine ⟨Fin q, inferInstance, start, fun s x => trans s (x 0),
    fun s => out s = true, fun w => ?_⟩
  have hfold : ∀ s : Fin q, w.foldl (fun s x => trans s (x 0)) s =
      (w.map fun x => x 0).foldl trans s := by
    induction w with
    | nil => intro _; rfl
    | cons x xs ih => intro s; exact ih (trans s (x 0))
  rw [hfold]
  dsimp only
  rw [hauto (tupleVal w 0) (w.map fun x => x 0) rfl]

/-- Atomic LSD-`k`-regular predicate: `v 0 + v 1 = v 2`. -/
private theorem lsdReg_add {k : ℕ} (hk : 2 ≤ k) :
    LSDReg k 3 (fun v => v 0 + v 1 = v 2) := by
  let δ : Option Bool → (Fin 3 → Fin k) → Option Bool := fun s x =>
    match s with
    | none => none
    | some c =>
      let sum := (x 0).val + (x 1).val + c.toNat
      if sum % k = (x 2).val then some (decide (k ≤ sum)) else none
  have hinv : ∀ (w : List (Fin 3 → Fin k)) (c : Bool),
      (w.foldl δ (some c) = some false ↔
        tupleVal w 0 + tupleVal w 1 + c.toNat = tupleVal w 2) ∧
      (w.foldl δ (some c) = some true ↔
        tupleVal w 0 + tupleVal w 1 + c.toNat = tupleVal w 2 + k ^ w.length) := by
    intro w
    induction w with
    | nil =>
      intro c
      cases c <;> simp [tupleVal_nil]
    | cons x xs ih =>
      intro c
      have hnone : ∀ (ys : List (Fin 3 → Fin k)), ys.foldl δ none = none := by
        intro ys
        induction ys with
        | nil => rfl
        | cons _ _ ihy => exact ihy
      simp only [List.foldl_cons, tupleVal_cons, List.length_cons, pow_succ]
      dsimp only [δ]
      set sum := (x 0).val + (x 1).val + c.toNat
      have hsum_lt : sum < 2 * k := by
        have h0 := (x 0).isLt
        have h1 := (x 1).isLt
        have hc : c.toNat ≤ 1 := by cases c <;> decide
        omega
      by_cases hmod : sum % k = (x 2).val
      · rw [ite_eq_left hmod]
        have hdiv : sum = (x 2).val + k * (decide (k ≤ sum)).toNat := by
          by_cases hks : k ≤ sum
          · have h1 : sum % k = sum - k := by
              rw [Nat.mod_eq_sub_mod hks, Nat.mod_eq_of_lt (by omega)]
            simp [hks]; omega
          · have h1 : sum % k = sum := Nat.mod_eq_of_lt (by omega)
            simp [hks]; omega
        obtain ⟨ih0, ih1⟩ := ih (decide (k ≤ sum))
        rw [ih0, ih1]
        have hsum_eq : (x 0).val + (x 1).val + c.toNat = sum := rfl
        constructor
        · constructor <;> intro h <;> nlinarith
        · constructor <;> intro h <;> nlinarith
      · rw [ite_eq_right hmod, hnone]
        have hsum_eq : (x 0).val + (x 1).val + c.toNat = sum := rfl
        constructor
        · constructor
          · intro h; simp at h
          · intro h
            have h1 : (tupleVal xs 0 * k + tupleVal xs 1 * k + sum) % k = (x 2).val := by
              have heq : tupleVal xs 0 * k + tupleVal xs 1 * k + sum =
                  (x 2).val + k * tupleVal xs 2 := by nlinarith
              rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 2).isLt]
            have h2 : (tupleVal xs 0 * k + tupleVal xs 1 * k + sum) % k = sum % k := by
              rw [show tupleVal xs 0 * k + tupleVal xs 1 * k + sum =
                sum + k * (tupleVal xs 0 + tupleVal xs 1) by ring, Nat.add_mul_mod_self_left]
            exact absurd (h2.symm.trans h1) hmod
        · constructor
          · intro h; simp at h
          · intro h
            have h1 : (tupleVal xs 0 * k + tupleVal xs 1 * k + sum) % k = (x 2).val := by
              have heq : tupleVal xs 0 * k + tupleVal xs 1 * k + sum =
                  (x 2).val + k * (tupleVal xs 2 + k ^ xs.length) := by nlinarith
              rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x 2).isLt]
            have h2 : (tupleVal xs 0 * k + tupleVal xs 1 * k + sum) % k = sum % k := by
              rw [show tupleVal xs 0 * k + tupleVal xs 1 * k + sum =
                sum + k * (tupleVal xs 0 + tupleVal xs 1) by ring, Nat.add_mul_mod_self_left]
            exact absurd (h2.symm.trans h1) hmod
  refine ⟨Option Bool, inferInstance, some false, δ, fun s => s = some false, fun w => ?_⟩
  simpa using (hinv w false).1

/-- Atomic LSD-`k`-regular predicate: `v 0 < v 1`. -/
private theorem lsdReg_lt {k : ℕ} :
    LSDReg k 2 (fun v => v 0 < v 1) := by
  let δ : Bool → (Fin 2 → Fin k) → Bool := fun b x =>
    if (x 0).val < (x 1).val then true
    else if (x 1).val < (x 0).val then false
    else b
  have hinv : ∀ (w : List (Fin 2 → Fin k)),
      w.foldl δ false = decide (tupleVal w 0 < tupleVal w 1) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs x ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp only [δ, tupleVal_append]
      have h0 : tupleVal [x] 0 = (x 0).val := by simp [tupleVal, baseWordValueLSD]
      have h1 : tupleVal [x] 1 = (x 1).val := by simp [tupleVal, baseWordValueLSD]
      have hlt0 : tupleVal xs 0 < k ^ xs.length := by
        simpa [tupleVal, List.length_map] using baseWordValueLSD_lt (xs.map fun y => y 0)
      have hlt1 : tupleVal xs 1 < k ^ xs.length := by
        simpa [tupleVal, List.length_map] using baseWordValueLSD_lt (xs.map fun y => y 1)
      rw [h0, h1]
      split_ifs with hlt hgt
      · symm; simp only [decide_eq_true_eq]; nlinarith
      · symm; simp only [decide_eq_false_iff_not]; nlinarith
      · have heq : (x 0).val = (x 1).val := by omega
        rw [heq]
        congr 1
        exact propext (by omega)
  refine ⟨Bool, inferInstance, false, δ, fun b => b = true, fun w => ?_⟩
  dsimp only
  rw [hinv w, decide_eq_true_eq]

/-- Right-special first-occurrence relation: `i` is the smallest index of a right-special factor
of length `n` in `a`. -/
private def rsFirstOcc (a : ℕ → Bool) (n i : ℕ) : Prop :=
  (∀ j, j < i → ¬ ∀ t, t < n → a (i + t) = a (j + t)) ∧
    (∃ j, (∀ t, t < n → a (i + t) = a (j + t)) ∧ a (i + n) ≠ a (j + n))

private theorem lsdReg_rsFirstOcc {k : ℕ} {a : ℕ → Bool} (ha : IsKAutomaticSequence k a) :
    LSDReg k 2 (fun v => rsFirstOcc a (v 0) (v 1)) := by
  have hk : 2 ≤ k := ha.1
  -- `eqAt (i, j, t) ↔ a (i + t) = a (j + t)`.
  have hAdd1 : LSDReg k 5 (fun v => v 0 + v 2 = v 3) :=
    lsdReg_reindex ![0, 2, 3] (lsdReg_add hk)
  have hAdd2 : LSDReg k 5 (fun v => v 1 + v 2 = v 4) :=
    lsdReg_reindex ![1, 2, 4] (lsdReg_add hk)
  have hA3 : LSDReg k 5 (fun v => a (v 3) = true) :=
    lsdReg_reindex ![3] (lsdReg_auto ha)
  have hA4 : LSDReg k 5 (fun v => a (v 4) = true) :=
    lsdReg_reindex ![4] (lsdReg_auto ha)
  have hEq5 : LSDReg k 5 (fun v => (v 0 + v 2 = v 3 ∧ v 1 + v 2 = v 4) ∧
      (a (v 3) = true ↔ a (v 4) = true)) :=
    lsdReg_and (lsdReg_and hAdd1 hAdd2) (lsdReg_iff hA3 hA4)
  have hEq4 := lsdReg_exists hk hEq5
  have hEq3' := lsdReg_exists hk hEq4
  have hEq3 : LSDReg k 3 (fun v => a (v 0 + v 2) = a (v 1 + v 2)) := by
    obtain ⟨Q, hQ, q₀, δ, acc, hacc⟩ := hEq3'
    refine ⟨Q, hQ, q₀, δ, acc, fun w => (hacc w).trans ?_⟩
    have hsn : ∀ (v : Fin 3 → ℕ) (u v' : ℕ),
        Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) v u) v' 0 = v 0 ∧
        Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) v u) v' 1 = v 1 ∧
        Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) v u) v' 2 = v 2 ∧
        Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) v u) v' 3 = u ∧
        Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) v u) v' 4 = v' := fun v u v' =>
          ⟨by
             rw [show (0 : Fin 5) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc,
               show (0 : Fin 4) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc],
           by
             rw [show (1 : Fin 5) = Fin.castSucc 1 from rfl, Fin.snoc_castSucc,
               show (1 : Fin 4) = Fin.castSucc 1 from rfl, Fin.snoc_castSucc],
           by
             rw [show (2 : Fin 5) = Fin.castSucc 2 from rfl, Fin.snoc_castSucc,
               show (2 : Fin 4) = Fin.castSucc 2 from rfl, Fin.snoc_castSucc],
           by
             rw [show (3 : Fin 5) = Fin.castSucc 3 from rfl, Fin.snoc_castSucc,
               show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last],
           by rw [show (4 : Fin 5) = Fin.last 4 from rfl, Fin.snoc_last]⟩
    constructor
    · rintro ⟨u, v', ⟨hu, hv'⟩, hiff⟩
      obtain ⟨h0, h1, h2, h3, h4⟩ := hsn (tupleVal w) u v'
      rw [h0, h2, h3] at hu
      rw [h1, h2, h4] at hv'
      rw [h3, h4, ← hu, ← hv'] at hiff
      cases ha1 : a (tupleVal w 0 + tupleVal w 2) <;>
        cases ha2 : a (tupleVal w 1 + tupleVal w 2) <;> simp_all
    · intro h
      refine ⟨tupleVal w 0 + tupleVal w 2, tupleVal w 1 + tupleVal w 2, ?_, ?_⟩
      · obtain ⟨h0, h1, h2, h3, h4⟩ := hsn (tupleVal w)
          (tupleVal w 0 + tupleVal w 2) (tupleVal w 1 + tupleVal w 2)
        rw [h0, h1, h2, h3, h4]
        exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, _, h3, h4⟩ := hsn (tupleVal w)
          (tupleVal w 0 + tupleVal w 2) (tupleVal w 1 + tupleVal w 2)
        rw [h3, h4, h]
  -- `sameFactor (n, i, j) ↔ ∀ t < n, a (i + t) = a (j + t)`.
  have hLt4 : LSDReg k 4 (fun v => v 3 < v 0) := lsdReg_reindex ![3, 0] lsdReg_lt
  have hEqAt4 : LSDReg k 4 (fun v => a (v 1 + v 3) = a (v 2 + v 3)) :=
    lsdReg_reindex ![1, 2, 3] hEq3
  have hSameFactor' := lsdReg_forall hk (lsdReg_imp hLt4 hEqAt4)
  have hSameFactor : LSDReg k 3 (fun v => ∀ t, t < v 0 → a (v 1 + t) = a (v 2 + t)) := by
    obtain ⟨Q, hQ, q₀, δ, acc, hacc⟩ := hSameFactor'
    refine ⟨Q, hQ, q₀, δ, acc, fun w => (hacc w).trans ?_⟩
    exact Iff.rfl
  -- `firstOcc (n, i) ↔ ∀ j < i, ¬ sameFactor (n, i, j)`.
  have hLtJI : LSDReg k 3 (fun v => v 2 < v 1) := lsdReg_reindex ![2, 1] lsdReg_lt
  have hFirstOcc' := lsdReg_forall hk (lsdReg_imp hLtJI (lsdReg_not hSameFactor))
  have hFirstOcc : LSDReg k 2 (fun v =>
      ∀ j, j < v 1 → ¬ ∀ t, t < v 0 → a (v 1 + t) = a (j + t)) := by
    obtain ⟨Q, hQ, q₀, δ, acc, hacc⟩ := hFirstOcc'
    refine ⟨Q, hQ, q₀, δ, acc, fun w => (hacc w).trans ?_⟩
    exact Iff.rfl
  -- `isRS (n, i) ↔ ∃ j, sameFactor (n, i, j) ∧ a (i + n) ≠ a (j + n)`.
  have hDiffN : LSDReg k 3 (fun v => a (v 1 + v 0) ≠ a (v 2 + v 0)) :=
    lsdReg_not (lsdReg_reindex ![1, 2, 0] hEq3)
  have hIsRS' := lsdReg_exists hk (lsdReg_and hSameFactor hDiffN)
  have hIsRS : LSDReg k 2 (fun v =>
      ∃ j, (∀ t, t < v 0 → a (v 1 + t) = a (j + t)) ∧ a (v 1 + v 0) ≠ a (j + v 0)) := by
    obtain ⟨Q, hQ, q₀, δ, acc, hacc⟩ := hIsRS'
    refine ⟨Q, hQ, q₀, δ, acc, fun w => (hacc w).trans ?_⟩
    exact Iff.rfl
  exact lsdReg_and hFirstOcc hIsRS

private theorem rsFirstOcc_ncard_eq (a : ℕ → Bool) (n : ℕ) :
    {i : ℕ | rsFirstOcc a n i}.Finite ∧
      {i : ℕ | rsFirstOcc a n i}.ncard = (rightSpecialFactors a n).ncard := by
  classical
  have hbij : Set.BijOn (InfiniteWord.factor a n) {i : ℕ | rsFirstOcc a n i}
      (rightSpecialFactors a n) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro i ⟨_, j, hsame, hdiff⟩ b
      have hfactor_j : InfiniteWord.factor a n j = InfiniteWord.factor a n i := by
        funext t
        exact (hsame t.val t.isLt).symm
      by_cases hb : b = a (i + n)
      · refine ⟨i, funext fun t => ?_⟩
        refine Fin.lastCases ?_ (fun r => ?_) t
        · simp [hb]
        · simp [Fin.snoc_castSucc]
      · have hbj : b = a (j + n) := by
          cases hb' : b <;> cases hi' : a (i + n) <;> cases hj' : a (j + n) <;> simp_all
        refine ⟨j, funext fun t => ?_⟩
        refine Fin.lastCases ?_ (fun r => ?_) t
        · simp [hbj]
        · simp only [Fin.snoc_castSucc, InfiniteWord.factor_apply, Fin.val_castSucc]
          exact (hsame r.val r.isLt).symm
    · intro i₁ hi₁ i₂ hi₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hi₂.1 i₁ hlt fun t ht => (congrFun heq ⟨t, ht⟩).symm
      · exact hi₁.1 i₂ hlt fun t ht => congrFun heq ⟨t, ht⟩
    · intro u hu
      have hex : ∃ i, InfiniteWord.factor a n i = u := by
        obtain ⟨i, hi⟩ := hu false
        refine ⟨i, funext fun t => ?_⟩
        simpa [Fin.snoc_castSucc] using congrFun hi t.castSucc
      let i := Nat.find hex
      have hi : InfiniteWord.factor a n i = u := Nat.find_spec hex
      refine ⟨i, ⟨?_, ?_⟩, hi⟩
      · intro j hj hsame
        have hj' : InfiniteWord.factor a n j = u := by
          rw [← hi]
          funext t
          exact (hsame t.val t.isLt).symm
        exact Nat.find_min hex hj hj'
      · obtain ⟨j, hj⟩ := hu (!a (i + n))
        refine ⟨j, fun t ht => ?_, ?_⟩
        · have h1 := congrFun hi ⟨t, ht⟩
          have h2 := congrFun hj (Fin.castSucc ⟨t, ht⟩)
          simp only [Fin.snoc_castSucc, InfiniteWord.factor_apply, Fin.val_castSucc] at h1 h2
          exact h1.trans h2.symm
        · have hlast := congrFun hj (Fin.last n)
          simp only [Fin.snoc_last, InfiniteWord.factor_apply, Fin.val_last] at hlast
          rw [hlast]
          cases a (i + n) <;> decide
  have hfin_rs : (rightSpecialFactors a n).Finite := Set.toFinite _
  have hfin_img : (InfiniteWord.factor a n '' {i : ℕ | rsFirstOcc a n i}).Finite := by
    rw [hbij.image_eq]; exact hfin_rs
  have hfin_i : {i : ℕ | rsFirstOcc a n i}.Finite :=
    Set.Finite.of_finite_image hfin_img hbij.injOn
  exact ⟨hfin_i, hbij.ncard_eq⟩

/-- Canonical base-`k` digit list of `n` as `List (Fin k)` (least significant digit first). -/
private def canonDigits {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : List (Fin k) :=
  (Nat.digits k n).pmap (fun d h => (⟨d, h⟩ : Fin k))
    (fun _ hd => Nat.digits_lt_base (by omega) hd)

private theorem canonDigits_zero {k : ℕ} (hk : 2 ≤ k) : canonDigits hk 0 = [] := by
  simp [canonDigits, Nat.digits_zero]

private theorem canonDigits_len {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (canonDigits hk n).length = (Nat.digits k n).length := List.length_pmap

private theorem canonDigits_val {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    baseWordValueLSD (canonDigits hk n) = n := by
  have hmap : (canonDigits hk n).map Fin.val = Nat.digits k n := by
    have : ∀ (l : List ℕ) (H : ∀ d ∈ l, d < k),
        (l.pmap (fun d h => (⟨d, h⟩ : Fin k)) H).map Fin.val = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons d l ih => intro H; simp [ih]
    exact this _ _
  have hof : ∀ ds : List (Fin k), baseWordValueLSD ds = Nat.ofDigits k (ds.map Fin.val) := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      change d.val + k * baseWordValueLSD ds = _
      rw [List.map_cons, Nat.ofDigits_cons, ih]
  rw [hof, hmap, Nat.ofDigits_digits]

private theorem canonDigits_ne_zero {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : n ≠ 0) :
    canonDigits hk n = ⟨n % k, Nat.mod_lt n (by omega)⟩ :: canonDigits hk (n / k) := by
  simp only [canonDigits]
  have h := Nat.digits_eq_cons_digits_div (by omega : 1 < k) hn
  generalize_proofs h1 h2
  revert h1 h2
  rw [h]
  intro h1 h2
  rfl

/-- Fixed-length LSD-first base-`k` encoding of `r < k ^ L`. -/
private def fixedDigits {k : ℕ} (hk : 2 ≤ k) : (L : ℕ) → ℕ → List (Fin k)
  | 0, _ => []
  | L + 1, r => ⟨r % k, Nat.mod_lt r (by omega)⟩ :: fixedDigits hk L (r / k)

private theorem fixedDigits_len {k : ℕ} (hk : 2 ≤ k) (L r : ℕ) :
    (fixedDigits hk L r).length = L := by
  induction L generalizing r with
  | zero => rfl
  | succ L ih => simp [fixedDigits, ih]

private theorem fixedDigits_val {k : ℕ} (hk : 2 ≤ k) (L r : ℕ) (hr : r < k ^ L) :
    baseWordValueLSD (fixedDigits hk L r) = r := by
  induction L generalizing r with
  | zero => simp [fixedDigits, baseWordValueLSD]; simp at hr; omega
  | succ L ih =>
    have hdiv : r / k < k ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hr
    change r % k + k * baseWordValueLSD (fixedDigits hk L (r / k)) = r
    rw [ih (r / k) hdiv, Nat.mod_add_div]

private theorem fixedDigits_of_val {k : ℕ} (hk : 2 ≤ k) (ds : List (Fin k)) :
    fixedDigits hk ds.length (baseWordValueLSD ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons, fixedDigits]
    have hval : baseWordValueLSD (d :: ds) = d.val + k * baseWordValueLSD ds := rfl
    have hmod : (d.val + k * baseWordValueLSD ds) % k = d.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    have hdiv : (d.val + k * baseWordValueLSD ds) / k = baseWordValueLSD ds := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt d.isLt, zero_add]
    refine List.cons_eq_cons.mpr ⟨Fin.ext ?_, ?_⟩
    · simp [hval, hmod]
    · rw [hval, hdiv, ih]

/-- Every LSD-`k`-regular binary relation with finite fibers has a `k`-linear representation
of its fiber counts over `ℤ`. -/
private theorem hasKLinearRepresentation_of_lsdReg_count {k : ℕ} (hk : 2 ≤ k)
    (R : ℕ → ℕ → Prop) (hreg : LSDReg k 2 (fun v => R (v 0) (v 1)))
    (hfin : ∀ n, {i : ℕ | R n i}.Finite) :
    HasKLinearRepresentation k (fun n => ({i : ℕ | R n i}.ncard : ℤ)) := by
  classical
  obtain ⟨Q, hQ, q₀, δ, acc, hacc⟩ := hreg
  have hk0 : 0 < k := by omega
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let step2 (q : Q) (d₀ d₁ : Fin k) : Q := δ q ![d₀, d₁]
  -- Canonical tail set from state `q`: all `m : ℕ` accepted when reading `(0, canonDigits m)`.
  let tailSet (q : Q) : Set ℕ :=
    { m : ℕ | acc ((canonDigits hk m).foldl (fun s c => step2 s ⟨0, hk0⟩ c) q) }
  -- Helper: running `(ds_n, ds_i)` then `(0, canonDigits m)` evaluates `R`.
  have hrun_iff : ∀ (n m : ℕ) (ds_i : List (Fin k)),
      ds_i.length = (canonDigits hk n).length →
      (m ∈ tailSet
          ((List.zipWith (fun d₀ d₁ => ![d₀, d₁]) (canonDigits hk n) ds_i).foldl δ q₀) ↔
        R n (baseWordValueLSD ds_i + k ^ (canonDigits hk n).length * m)) := by
    intro n m ds_i hlen
    have hmap : ∀ (u : List (Fin k)) (q : Q),
        u.foldl (fun s c => step2 s ⟨0, hk0⟩ c) q =
          (u.map fun c => ![⟨0, hk0⟩, c]).foldl δ q := by
      intro u
      induction u with
      | nil => intro _; rfl
      | cons c cs ih => intro q; exact ih (step2 q ⟨0, hk0⟩ c)
    change acc ((canonDigits hk m).foldl (fun s c => step2 s ⟨0, hk0⟩ c)
      ((List.zipWith (fun d₀ d₁ => ![d₀, d₁]) (canonDigits hk n) ds_i).foldl δ q₀)) ↔ _
    rw [hmap, ← List.foldl_append, hacc]
    have htv0 : tupleVal (List.zipWith (fun d₀ d₁ => ![d₀, d₁]) (canonDigits hk n) ds_i ++
        (canonDigits hk m).map fun c => ![⟨0, hk0⟩, c]) 0 = n := by
      simp only [tupleVal, List.map_append]
      have h1 : (List.zipWith (fun d₀ d₁ => ![d₀, d₁]) (canonDigits hk n) ds_i).map (· 0) =
          canonDigits hk n := by
        refine List.ext_getElem (by simp [hlen]) fun t h1 h2 => ?_
        simp
      have h2 : ((canonDigits hk m).map fun c => ![⟨0, hk0⟩, c]).map (· 0) =
          List.replicate (canonDigits hk m).length ⟨0, hk0⟩ := by
        refine List.ext_getElem (by simp) fun t h1 h2 => ?_
        simp
      rw [h1, h2, baseWordValueLSD_append, canonDigits_val, baseWordValueLSD_replicate_zero hk0,
        mul_zero, add_zero]
    have htv1 : tupleVal (List.zipWith (fun d₀ d₁ => ![d₀, d₁]) (canonDigits hk n) ds_i ++
        (canonDigits hk m).map fun c => ![⟨0, hk0⟩, c]) 1 =
        baseWordValueLSD ds_i + k ^ (canonDigits hk n).length * m := by
      simp only [tupleVal, List.map_append]
      have h1 : (List.zipWith (fun d₀ d₁ => ![d₀, d₁]) (canonDigits hk n) ds_i).map (· 1) =
          ds_i := by
        refine List.ext_getElem (by simp [hlen]) fun t h1 h2 => ?_
        simp
      have h2 : ((canonDigits hk m).map fun c => ![⟨0, hk0⟩, c]).map (· 1) =
          canonDigits hk m := by
        refine List.ext_getElem (by simp) fun t h1 h2 => ?_
        simp
      rw [h1, h2, baseWordValueLSD_append, hlen, canonDigits_val]
    dsimp only
    rw [htv0, htv1]
  -- Define the linear representation over `ℤ`.
  let v : Fin (Fintype.card Q) → ℤ := fun j => if j = e q₀ then 1 else 0
  let w : Fin (Fintype.card Q) → ℤ := fun j => ((tailSet (e.symm j)).ncard : ℤ)
  let M : Fin k → Matrix (Fin (Fintype.card Q)) (Fin (Fintype.card Q)) ℤ := fun d =>
    Matrix.of fun i j =>
      ((Finset.univ.filter fun c : Fin k => step2 (e.symm i) d c = e.symm j).card : ℤ)
  -- For any digit list `ds_n`, `v ᵥ* prod(M, ds_n)` counts `ds_i` reaching `q`.
  have hvec : ∀ (ds_n : List (Fin k)) (q : Q),
      (v ᵥ* (ds_n.map M).prod) (e q) =
        ((Finset.univ.filter fun ds_i : Fin ds_n.length → Fin k =>
          (List.zipWith (fun d₀ d₁ => ![d₀, d₁]) ds_n (List.ofFn ds_i)).foldl δ q₀ =
            q).card : ℤ) := by
    intro ds_n
    induction ds_n using List.reverseRecOn with
    | nil =>
      intro q
      simp only [List.map_nil, List.prod_nil, Matrix.vecMul_one, v, List.length_nil,
        List.zipWith_nil_left, List.foldl_nil]
      by_cases hq : q = q₀
      · subst hq
        simp
      · have hne : e q ≠ e q₀ := fun h => hq (e.injective h)
        simp [hne, Ne.symm hq]
    | append_singleton xs d ih =>
      intro q
      rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        ← Matrix.vecMul_vecMul]
      change ∑ j : Fin (Fintype.card Q), (v ᵥ* (xs.map M).prod) j * M d j (e q) = _
      have hsum : ∑ j : Fin (Fintype.card Q), (v ᵥ* (xs.map M).prod) j * M d j (e q) =
          ∑ s : Q, (v ᵥ* (xs.map M).prod) (e s) * M d (e s) (e q) :=
        Fintype.sum_equiv e.symm _ _ fun j => by simp
      rw [hsum]
      simp_rw [ih, M, Matrix.of_apply, Equiv.symm_apply_apply]
      norm_cast
      -- Biject pairs `(ds_i : Fin xs.length → Fin k, c : Fin k)` with
      -- `Fin (xs.length + 1) → Fin k`.
      let split : (Fin (xs ++ [d]).length → Fin k) ≃ (Fin xs.length → Fin k) × Fin k :=
        { toFun := fun f => (fun t => f ⟨t.val, by simp⟩, f ⟨xs.length, by simp⟩)
          invFun := fun p t =>
            if h : t.val < xs.length then p.1 ⟨t.val, h⟩ else p.2
          left_inv := fun f => by
            funext t
            by_cases h : t.val < xs.length
            · simp [h]
            · have ht : t.val = xs.length := by have := t.isLt; simp at this; omega
              simp only [h, ↓reduceDIte]
              congr 1; exact Fin.ext ht.symm
          right_inv := fun ⟨g, c⟩ =>
            Prod.ext (funext fun t => by simp [t.isLt]) (by simp) }
      have hfold_split : ∀ f : Fin (xs ++ [d]).length → Fin k,
          (List.zipWith (fun d₀ d₁ => ![d₀, d₁]) (xs ++ [d]) (List.ofFn f)).foldl δ q₀ =
            step2
              ((List.zipWith (fun d₀ d₁ => ![d₀, d₁]) xs (List.ofFn (split f).1)).foldl δ q₀)
              d (split f).2 := by
        intro f
        have hof : List.ofFn f = List.ofFn (split f).1 ++ [(split f).2] := by
          refine List.ext_getElem (by simp) fun t h1 h2 => ?_
          rw [List.getElem_ofFn]
          by_cases ht : t < xs.length
          · rw [List.getElem_append_left (by simp [ht]), List.getElem_ofFn]
            rfl
          · have hteq : t = xs.length := by simp at h1; omega
            subst hteq
            rw [List.getElem_append_right (by simp)]
            simp [split]
        rw [hof, List.zipWith_append (by simp), List.foldl_append]
        simp [step2]
      simp_rw [← Finset.card_product]
      rw [← Finset.card_biUnion (s := Finset.univ)
        (t := fun s : Q =>
          (Finset.univ.filter fun g : Fin xs.length → Fin k =>
            (List.zipWith (fun d₀ d₁ => ![d₀, d₁]) xs (List.ofFn g)).foldl δ q₀ = s) ×ˢ
          (Finset.univ.filter fun c : Fin k => step2 s d c = q))]
      · refine Finset.card_bij (fun p _ => split.symm p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
            Finset.mem_filter] at hp
          obtain ⟨s, hs, hc⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hfold_split, Equiv.apply_symm_apply, hs, hc]
        · intro p₁ _ p₂ _ h
          exact split.symm.injective h
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          refine ⟨split f, ?_, split.symm_apply_apply f⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
            Finset.mem_filter]
          exact ⟨_, rfl, by rwa [← hfold_split]⟩
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨g, c⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
  -- Connect `kDigitMatrixProd k M n` with `((canonDigits hk n).map M).prod`.
  have hprod_eq : ∀ n, kDigitMatrixProd k M n = ((canonDigits hk n).map M).prod := by
    intro n
    simp only [kDigitMatrixProd, canonDigits]
    congr 1
    have : ∀ (l : List ℕ) (H : ∀ d ∈ l, d < k),
        (l.map fun d => if h : d < k then M ⟨d, h⟩ else 1) =
          (l.pmap (fun d h => (⟨d, h⟩ : Fin k)) H).map M := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons d l ih =>
        intro H
        have hd : d < k := H d (List.mem_cons_self ..)
        have hl : ∀ x ∈ l, x < k := fun x hx => H x (List.mem_cons_of_mem d hx)
        simp only [List.map_cons, List.pmap_cons, dite_eq_left hd]
        congr 1
        exact ih hl
    exact this _ _
  refine ⟨hk, Fintype.card Q, v, w, M, fun n => ?_⟩
  rw [Matrix.dotProduct_mulVec, hprod_eq]
  simp only [dotProduct]
  have hsum_q : ∑ j : Fin (Fintype.card Q), (v ᵥ* ((canonDigits hk n).map M).prod) j * w j =
      ∑ q : Q, (v ᵥ* ((canonDigits hk n).map M).prod) (e q) * ((tailSet q).ncard : ℤ) :=
    Fintype.sum_equiv e.symm _ _ fun j => by simp [w]
  rw [hsum_q]
  simp_rw [hvec]
  norm_cast
  -- Partition `{i | R n i}` by the low `L = (canonDigits hk n).length` base-`k` digits of `i`.
  let L := (canonDigits hk n).length
  let stateOf (f : Fin L → Fin k) : Q :=
    (List.zipWith (fun d₀ d₁ => ![d₀, d₁]) (canonDigits hk n) (List.ofFn f)).foldl δ q₀
  have hsum_f : ∑ q : Q,
      (Finset.univ.filter fun f : Fin L → Fin k => stateOf f = q).card * (tailSet q).ncard =
      ∑ f : Fin L → Fin k, (tailSet (stateOf f)).ncard := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := stateOf) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    congr 1
    funext q
    rw [Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]]
    simp
  rw [hsum_f]
  -- Show `{i | R n i}` is the disjoint union over `f : Fin L → Fin k` of `fiber f`.
  let fiber (f : Fin L → Fin k) : Set ℕ :=
    (fun m => baseWordValueLSD (List.ofFn f) + k ^ L * m) '' tailSet (stateOf f)
  have hpart : {i : ℕ | R n i} = ⋃ f : Fin L → Fin k, fiber f := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, fiber, Set.mem_image]
    constructor
    · intro hi
      let ds_i := fixedDigits hk L (i % k ^ L)
      have hds_len : ds_i.length = L := fixedDigits_len hk L _
      let f : Fin L → Fin k := fun t => ds_i[t.val]'(by omega)
      have hof : List.ofFn f = ds_i := by
        refine List.ext_getElem (by simp [hds_len]) fun t h1 h2 => ?_
        simp [f]
      have hval : baseWordValueLSD (List.ofFn f) = i % k ^ L := by
        rw [hof]
        exact fixedDigits_val hk L (i % k ^ L) (Nat.mod_lt i (pow_pos hk0 L))
      refine ⟨f, i / k ^ L, ?_, by rw [hval, Nat.mod_add_div]⟩
      rw [hrun_iff n (i / k ^ L) (List.ofFn f) (by simp [L]), hval, Nat.mod_add_div]
      exact hi
    · rintro ⟨f, m, hm, rfl⟩
      exact (hrun_iff n m (List.ofFn f) (by simp [L])).1 hm
  have hdisj : Pairwise fun f₁ f₂ : Fin L → Fin k => Disjoint (fiber f₁) (fiber f₂) := by
    intro f₁ f₂ hne
    rw [Set.disjoint_left]
    rintro i ⟨m₁, _, rfl⟩ ⟨m₂, _, heq⟩
    have hlt1 : baseWordValueLSD (List.ofFn f₁) < k ^ L := by
      simpa using baseWordValueLSD_lt (List.ofFn f₁)
    have hlt2 : baseWordValueLSD (List.ofFn f₂) < k ^ L := by
      simpa using baseWordValueLSD_lt (List.ofFn f₂)
    have hmod : baseWordValueLSD (List.ofFn f₁) = baseWordValueLSD (List.ofFn f₂) := by
      have := congrArg (· % k ^ L) heq.symm
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using this
    have hof : List.ofFn f₁ = List.ofFn f₂ := by
      have h1 := fixedDigits_of_val hk (List.ofFn f₁)
      have h2 := fixedDigits_of_val hk (List.ofFn f₂)
      simp only [List.length_ofFn] at h1 h2
      rw [← h1, hmod, h2]
    apply hne
    funext t
    have := congrArg (fun l : List (Fin k) => l[t.val]?) hof
    simpa [t.isLt] using this
  have hfib_fin : ∀ f : Fin L → Fin k, (fiber f).Finite := fun f =>
    (hfin n).subset (by rw [hpart]; exact Set.subset_iUnion fiber f)
  have hfib_card : ∀ f : Fin L → Fin k, (fiber f).ncard = (tailSet (stateOf f)).ncard :=
    fun f => by
    apply Set.ncard_image_of_injective
    intro m₁ m₂ h
    have hkL : 0 < k ^ L := pow_pos hk0 L
    nlinarith
  have hunion_fin : (⋃ f : Fin L → Fin k, fiber f).Finite := Set.finite_iUnion hfib_fin
  rw [hpart, Set.ncard_eq_toFinset_card _ hunion_fin]
  have htoFinset : hunion_fin.toFinset = Finset.univ.biUnion fun f => (hfib_fin f).toFinset := by
    ext i
    simp
  rw [htoFinset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Set.ncard_eq_toFinset_card _ (hfib_fin f), hfib_card f]
  · intro f₁ _ f₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact Set.disjoint_left.mp (hdisj hne)
      ((hfib_fin f₁).mem_toFinset.mp h1) ((hfib_fin f₂).mem_toFinset.mp h2)

/-- Any finite-dimensional `ℚ`-subspace of `ℕ → ℚ` injects into `Fin d → ℚ` via evaluation at
finitely many coordinates. -/
private theorem exists_eval_injective {V : Submodule ℚ (ℕ → ℚ)} [FiniteDimensional ℚ V] :
    ∃ (d : ℕ) (pts : Fin d → ℕ),
      Function.Injective (fun v : V => fun i : Fin d => v.1 (pts i)) := by
  induction hn : Module.finrank ℚ V generalizing V with
  | zero =>
    refine ⟨0, Fin.elim0, fun u v _ => ?_⟩
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hn
    have hu : u.1 = 0 := by simpa [hbot] using u.2
    have hv : v.1 = 0 := by simpa [hbot] using v.2
    exact Subtype.ext (hu.trans hv.symm)
  | succ m ih =>
    have hne : V ≠ ⊥ := fun h => by
      have : Module.finrank ℚ V = 0 := by rw [h, finrank_bot]
      omega
    obtain ⟨v₀, hv₀V, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hex : ∃ p : ℕ, v₀ p ≠ 0 := by
      by_contra h
      push Not at h
      exact hv₀ne (funext h)
    obtain ⟨p₀, hp₀⟩ := hex
    let ev : V →ₗ[ℚ] ℚ :=
      { toFun := fun v => v.1 p₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let K : Submodule ℚ (ℕ → ℚ) := (LinearMap.ker ev).map V.subtype
    have hK_le : K ≤ V := Submodule.map_subtype_le V _
    have hK_fin : FiniteDimensional ℚ K := Submodule.finiteDimensional_of_le hK_le
    have hker_rank :
        Module.finrank ℚ (LinearMap.ker ev) + Module.finrank ℚ (LinearMap.range ev) =
        Module.finrank ℚ V := LinearMap.finrank_range_add_finrank_ker ev |>.symm ▸ by
          rw [add_comm]
    have hrange_pos : Module.finrank ℚ (LinearMap.range ev) = 1 := by
      have htop : LinearMap.range ev = ⊤ := by
        rw [eq_top_iff]
        intro q _
        exact ⟨(q * (v₀ p₀)⁻¹) • ⟨v₀, hv₀V⟩, by simp [ev, hp₀]⟩
      rw [htop, finrank_top, Module.finrank_self]
    have hK_rank : Module.finrank ℚ K = m := by
      have heq : Module.finrank ℚ K = Module.finrank ℚ (LinearMap.ker ev) :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).symm
      omega
    obtain ⟨d, pts, hinj⟩ := ih (V := K) hK_rank
    refine ⟨d + 1, Fin.cons p₀ pts, fun u v huv => ?_⟩
    have h0 : u.1 p₀ = v.1 p₀ := by simpa using congrFun huv 0
    have hdiff_ker : u - v ∈ LinearMap.ker ev := by
      simp [ev, h0]
    have hdiff_K : (u - v).1 ∈ K := ⟨u - v, hdiff_ker, rfl⟩
    have hzero_K : (⟨(u - v).1, hdiff_K⟩ : K) = 0 := by
      apply hinj
      funext i
      have hi := congrFun huv i.succ
      simp only [Fin.cons_succ] at hi
      change u.1 (pts i) - v.1 (pts i) = 0
      linarith
    have hsub : u.1 - v.1 = 0 := congrArg Subtype.val hzero_K
    exact Subtype.ext (sub_eq_zero.mp hsub)

/-- A bounded `k`-regular integer sequence is `k`-automatic. -/
private theorem isKAutomaticSequence_of_regular_bounded {k C : ℕ} (f : ℕ → ℕ)
    (hreg : IsKRegularSequence k (fun n => (f n : ℤ))) (hC : ∀ n, f n ≤ C) :
    IsKAutomaticSequence k (fun n => Fin.ofNat (C + 1) (f n)) := by
  rw [← isKAutomatic_iff_isKAutomaticSequence]
  refine ⟨hreg.1, ?_⟩
  obtain ⟨S, hS⟩ := hreg.2
  let lift : (ℕ → ℤ) → (ℕ → ℚ) := fun g n => (g n : ℚ)
  let V : Submodule ℚ (ℕ → ℚ) := Submodule.span ℚ (lift '' (S : Set (ℕ → ℤ)))
  have hV_fg : V.FG := Submodule.fg_span (S.finite_toSet.image lift)
  have : FiniteDimensional ℚ V := (Submodule.fg_iff_finiteDimensional V).mp hV_fg
  obtain ⟨d, pts, hinj⟩ := exists_eval_injective (V := V)
  have hmemV : ∀ g ∈ kKernel k (fun n => (f n : ℤ)), lift g ∈ V := by
    intro g hg
    have hspan : g ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) := by
      rw [hS]; exact Submodule.subset_span hg
    refine Submodule.span_induction (p := fun x _ => lift x ∈ V) ?_ ?_ ?_ ?_ hspan
    · intro x hx
      exact Submodule.subset_span (Set.mem_image_of_mem lift hx)
    · convert V.zero_mem
    · intro x y _ _ hx hy
      have hadd : lift (x + y) = lift x + lift y := by funext n; simp [lift]
      rw [hadd]
      exact V.add_mem hx hy
    · intro c x _ hx
      convert V.smul_mem (c : ℚ) hx
      funext n; simp [lift]
  -- Embed `kKernel k (fun n => Fin.ofNat (C + 1) (f n))` into `Fin d → Fin (C + 1)`.
  let eval : ↥(kKernel k (fun n => Fin.ofNat (C + 1) (f n))) → (Fin d → Fin (C + 1)) :=
    fun b i => b.1 (pts i)
  refine Finite.of_injective eval ?_
  intro b₁ b₂ heq
  obtain ⟨e₁, r₁, hr₁, hb₁⟩ := b₁.2
  obtain ⟨e₂, r₂, hr₂, hb₂⟩ := b₂.2
  let g₁ : ℕ → ℤ := fun n => (f (k ^ e₁ * n + r₁) : ℤ)
  let g₂ : ℕ → ℤ := fun n => (f (k ^ e₂ * n + r₂) : ℤ)
  have hg₁ : lift g₁ ∈ V := hmemV g₁ ⟨e₁, r₁, hr₁, rfl⟩
  have hg₂ : lift g₂ ∈ V := hmemV g₂ ⟨e₂, r₂, hr₂, rfl⟩
  have hev : (fun i : Fin d => (⟨lift g₁, hg₁⟩ : V).1 (pts i)) =
      (fun i : Fin d => (⟨lift g₂, hg₂⟩ : V).1 (pts i)) := by
    funext i
    have hi := congrFun heq i
    simp only [eval, hb₁, hb₂] at hi
    have hval := congrArg Fin.val hi
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hC _))] at hval
    change (f (k ^ e₁ * pts i + r₁) : ℚ) = (f (k ^ e₂ * pts i + r₂) : ℚ)
    exact_mod_cast hval
  have hlift_eq : lift g₁ = lift g₂ := congrArg Subtype.val (hinj hev)
  apply Subtype.ext
  funext n
  rw [hb₁, hb₂]
  have hn : (f (k ^ e₁ * n + r₁) : ℚ) = (f (k ^ e₂ * n + r₂) : ℚ) := congrFun hlift_eq n
  have hn' : f (k ^ e₁ * n + r₁) = f (k ^ e₂ * n + r₂) := by exact_mod_cast hn
  exact congrArg (Fin.ofNat (C + 1)) hn'

end RightSpecialRegular

/-- **Right-special factor counts of automatic sequences are regular.** Let $k$ be a natural
number and $a$ an infinite binary word that is $k$-automatic, and for each $n$ let
$\mathrm{RS}_a(n)$ be the set of right-special factors of $a$ of length $n$. Then the integer
sequence $n \mapsto \#\mathrm{RS}_a(n)$ is $k$-regular. Moreover, for every natural number $C$
with $\#\mathrm{RS}_a(n) \le C$ for all $n$, the sequence $n \mapsto \#\mathrm{RS}_a(n)$, taken
with values in $\{0, 1, \ldots, C\}$, is $k$-automatic.

The source also states that this sequence is effectively computable from any automaton for
$a$; that algorithmic claim is not part of this statement.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Lemma 28 (`jis-2026-26.4.1-lem-28`). -/
public theorem rightSpecial_count_regular (k : ℕ) (a : ℕ → Bool)
    (ha : IsKAutomaticSequence k a) :
    IsKRegularSequence k (fun n => ((rightSpecialFactors a n).ncard : ℤ)) ∧
      ∀ C : ℕ, (∀ n, (rightSpecialFactors a n).ncard ≤ C) →
        IsKAutomaticSequence k (fun n => Fin.ofNat (C + 1) (rightSpecialFactors a n).ncard) := by
  have hreg : IsKRegularSequence k (fun n => ((rightSpecialFactors a n).ncard : ℤ)) := by
    have hrep := hasKLinearRepresentation_of_lsdReg_count ha.1 (rsFirstOcc a)
      (lsdReg_rsFirstOcc ha) (fun n => (rsFirstOcc_ncard_eq a n).1)
    have hfun : (fun n => ({i : ℕ | rsFirstOcc a n i}.ncard : ℤ)) =
        (fun n => ((rightSpecialFactors a n).ncard : ℤ)) :=
      funext fun n => congrArg Nat.cast (rsFirstOcc_ncard_eq a n).2
    rw [hfun] at hrep
    exact hrep.isKRegularSequenceOver
  exact ⟨hreg, fun C hC => isKAutomaticSequence_of_regular_bounded _ hreg hC⟩

end

end MetaMathlibExt
