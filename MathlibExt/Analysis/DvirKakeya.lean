/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FraserKakeya
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Dvir's bound for finite-field Kakeya sets

This module proves `dvir_kakeya_bound` (Dvir, *J. Amer. Math. Soc.* 22(4), 2009; Alon–Tao
argument in arXiv:0803.2336v3, §1.1): every Kakeya set $K \subseteq \mathbb{F}_q^d$ ($d \ge 1$)
satisfies
$$|K| \ge \binom{q + d - 2}{d} \ge \frac{1}{2^d \, d!} q^d.$$

## Proof overview

1. **Monomial counting**: The set of exponent vectors $e \in \mathbb{N}^d$ with
   $\sum_i e_i \le r$ has cardinality $\binom{r + d}{d}$.
2. **Polynomial interpolation by pigeonhole**: If $|K| < \binom{q + d - 2}{d}$, the evaluation
   map on polynomials of total degree $\le q - 2$ has domain larger than codomain, yielding a
   nonzero polynomial $P \in \mathbb{F}_q[X_1, \dots, X_d]$ of total degree $k \le q - 2$
   vanishing on $K$.
3. **Line restriction**: For every direction $v \in \mathbb{F}_q^d$, restricting $P$ to a line
   $t \mapsto y + t v \subseteq K$ yields a univariate polynomial $g(T)$ of degree $\le k \le q - 2$
   vanishing at all $q$ elements of $\mathbb{F}_q$; hence $g = 0$, so its $T^k$-coefficient
   $P_k(v) = 0$, where $P_k \ne 0$ is the top homogeneous component of $P$.
4. **Non-vanishing on $\mathbb{F}_q^d$**: Induction on $d$ via `MvPolynomial.finSuccEquiv` shows
   no nonzero polynomial with individual degrees $< q$ can vanish on all of $\mathbb{F}_q^d$,
   yielding a contradiction.
5. **Asymptotic constant**: Since $q \ge 2$ implies $q - 1 \ge q / 2$,
   $\binom{q + d - 2}{d} \ge \frac{(q - 1)^d}{d!} \ge \frac{1}{2^d \, d!} q^d$.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.DvirKakeyaWanted
namespace Analysis.DvirKakeya

open MathlibExt.Combinatorics.FraserKakeyaWanted.Combinatorics.FraserKakeyaProblem

/-! ### Section 1: Monomial counting -/

/-- All exponent tuples `e : Fin d → ℕ` with `∑ i, e i ≤ r`. -/
private def monomialSet : (d : ℕ) → ℕ → Finset (Fin d → ℕ)
  | 0, _ => {Fin.elim0}
  | d + 1, r =>
      (Finset.range (r + 1)).biUnion fun k =>
        (monomialSet d (r - k)).map
          ⟨Fin.cons k, fun _ _ h => funext fun i => by simpa using congrFun h i.succ⟩

private lemma mem_monomialSet {d r : ℕ} {e : Fin d → ℕ} :
    e ∈ monomialSet d r ↔ ∑ i, e i ≤ r := by
  induction d generalizing r with
  | zero =>
      simp only [monomialSet, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.zero_le, iff_true]
      exact Subsingleton.elim e Fin.elim0
  | succ d ih =>
      simp only [monomialSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
      constructor
      · rintro ⟨k, hk, e', he', rfl⟩
        change ∑ i, Fin.cons k e' i ≤ r
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        have h' : ∑ i, e' i ≤ r - k := ih.mp he'
        omega
      · intro hsum
        rw [Fin.sum_univ_succ] at hsum
        refine ⟨e 0, by omega, Fin.tail e, ih.mpr ?_, Fin.cons_self_tail e⟩
        have htail : ∑ i : Fin d, Fin.tail e i = ∑ i : Fin d, e i.succ := rfl
        omega

private lemma sum_range_choose_add (d r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), Nat.choose (j + d) d = Nat.choose (r + d + 1) (d + 1) := by
  induction r with
  | zero => simp [Nat.choose_self]
  | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : r + 1 + d + 1 = (r + d + 1) + 1 := by omega
      have h2 : r + 1 + d = r + d + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ (r + d + 1) d, add_comm]

private lemma card_monomialSet (d r : ℕ) :
    (monomialSet d r).card = Nat.choose (r + d) d := by
  induction d generalizing r with
  | zero => simp [monomialSet]
  | succ d ih =>
      simp only [monomialSet]
      rw [Finset.card_biUnion]
      · simp only [Finset.card_map, ih]
        have hrev :
            ∑ k ∈ Finset.range (r + 1), Nat.choose (r - k + d) d =
              ∑ j ∈ Finset.range (r + 1), Nat.choose (j + d) d := by
          refine Finset.sum_bij (fun k _ => r - k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_range] at hk ⊢
            omega
          · intro k₁ hk₁ k₂ hk₂ h
            simp only [Finset.mem_range] at hk₁ hk₂
            omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            exact ⟨r - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k _
            rfl
        rw [hrev, sum_range_choose_add]
        have harg : r + (d + 1) = r + d + 1 := by omega
        rw [harg]
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        simp only [Finset.mem_map] at he₁ he₂
        obtain ⟨e₁, _, rfl⟩ := he₁
        obtain ⟨e₂, _, hcons⟩ := he₂
        have h0 : k₂ = k₁ := by
          have h' : Fin.cons (α := fun _ => ℕ) k₂ e₂ = Fin.cons (α := fun _ => ℕ) k₁ e₁ := hcons
          simpa using congrFun h' 0
        exact hne h0.symm

/-! ### Section 2: Non-vanishing of low-degree polynomials over a finite field -/

private lemma exists_eval_ne_zero_of_degreeOf_lt {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (Q : MvPolynomial (Fin d) F) (hQ : Q ≠ 0)
    (hdeg : ∀ i : Fin d, Q.degreeOf i < Fintype.card F) :
    ∃ v : Fin d → F, MvPolynomial.eval v Q ≠ 0 := by
  induction d with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      intro h0
      apply hQ
      have hconst : Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
        ext e
        have he : e = 0 := Subsingleton.elim e 0
        subst he
        rw [MvPolynomial.coeff_C, MvPolynomial.eval_eq']
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro x _ hx; exact absurd (Subsingleton.elim x 0) hx
        · intro h0'; simp [MvPolynomial.notMem_support_iff.mp h0']
      rw [h0, map_zero] at hconst
      exact hconst
  | succ d ih =>
      let P : Polynomial (MvPolynomial (Fin d) F) := MvPolynomial.finSuccEquiv F d Q
      have hP_ne : P ≠ 0 := by
        intro h0
        apply hQ
        exact (MvPolynomial.finSuccEquiv F d).injective (by simpa [P] using h0)
      let j : ℕ := P.natDegree
      have hPj_ne : P.coeff j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      have hj_lt : j < Fintype.card F := by
        have h1 : P.natDegree = Q.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Q
        simpa [j, h1] using hdeg 0
      have hPj_deg : ∀ i : Fin d, (P.coeff j).degreeOf i < Fintype.card F := by
        intro i
        have hle : (P.coeff j).degreeOf i ≤ Q.degreeOf i.succ := by
          rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
          refine Finset.sup_le fun m hm => ?_
          have hcoeff_ne : (P.coeff j).coeff m ≠ 0 :=
            MvPolynomial.mem_support_iff.mp hm
          rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hcoeff_ne
          have hmem : Finsupp.cons j m ∈ Q.support :=
            MvPolynomial.mem_support_iff.mpr hcoeff_ne
          have hsup := Finset.le_sup (f := fun s : Fin (d + 1) →₀ ℕ => s i.succ) hmem
          simpa using hsup
        exact lt_of_le_of_lt hle (hdeg i.succ)
      obtain ⟨v', hv'⟩ := ih (P.coeff j) hPj_ne hPj_deg
      let h : Polynomial F := P.map (MvPolynomial.eval v')
      have hh_ne : h ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial F => p.coeff j) h0
        simp only [h, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        exact hv' hc
      have hh_deg : h.natDegree < Fintype.card F := by
        calc
          h.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
          _ < Fintype.card F := hj_lt
      have hex_a : ∃ a : F, h.eval a ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset F).val ≤ h.roots :=
          (Multiset.le_iff_subset Finset.univ.nodup).mpr fun a _ =>
            (Polynomial.mem_roots hh_ne).mpr (hall a)
        have hcard : Fintype.card F ≤ h.roots.card := by
          simpa using Multiset.card_le_card hsub
        have hle : h.roots.card ≤ h.natDegree := Polynomial.card_roots' h
        omega
      obtain ⟨a, ha⟩ := hex_a
      refine ⟨Fin.cons a v', ?_⟩
      have heval : MvPolynomial.eval (Fin.cons a v') Q = h.eval a := by
        simpa [h, P] using (MvPolynomial.eval_eq_eval_mv_eval' v' a Q)
      rw [heval]
      exact ha

/-! ### Section 3: Line restriction and leading homogeneous coefficient -/

private lemma lineRestrict_coeff_eq_homogeneous {F : Type*} [Field F] {d : ℕ}
    (P : MvPolynomial (Fin d) F) (y v : Fin d → F) {k : ℕ}
    (hdeg : ∀ e ∈ P.support, e.sum (fun _ m => m) ≤ k) :
    let g : Polynomial F :=
      MvPolynomial.aeval (fun i => Polynomial.C (y i) + Polynomial.C (v i) * Polynomial.X) P
    (∀ m > k, g.coeff m = 0) ∧
    g.coeff k = MvPolynomial.eval v (P.homogeneousComponent k) := by
  intro g
  let φ : Fin d → Polynomial F := fun i => Polynomial.C (y i) + Polynomial.C (v i) * Polynomial.X
  have hprod_coeff : ∀ (S : Finset (Fin d)) (e : Fin d →₀ ℕ),
      (∀ m > ∑ i ∈ S, e i, (∏ i ∈ S, (φ i) ^ e i).coeff m = 0) ∧
      (∏ i ∈ S, (φ i) ^ e i).coeff (∑ i ∈ S, e i) = ∏ i ∈ S, (v i) ^ e i := by
    intro S e
    classical
    induction S using Finset.induction with
    | empty =>
        simp only [Finset.sum_empty, Finset.prod_empty, Polynomial.coeff_one]
        exact ⟨fun m hm => ite_eq_right_iff.mpr (fun h => by omega), rfl⟩
    | @insert i S hi ih =>
        have hlin : ∀ n : ℕ,
            (∀ m > n, ((φ i) ^ n).coeff m = 0) ∧ ((φ i) ^ n).coeff n = (v i) ^ n := by
          intro n
          induction n with
          | zero =>
              simp only [pow_zero, Polynomial.coeff_one]
              exact ⟨fun m hm => ite_eq_right_iff.mpr (fun h => by omega), rfl⟩
          | succ n ihn =>
              rw [pow_succ]
              have hmul : ∀ m : ℕ, (((φ i) ^ n) * φ i).coeff m =
                  ((φ i) ^ n).coeff m * y i +
                  (if m = 0 then 0 else ((φ i) ^ n).coeff (m - 1) * v i) := by
                intro m
                dsimp only [φ]
                rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc]
                cases m with
                | zero => simp
                | succ m => simp [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
              refine ⟨fun m hm => ?_, ?_⟩
              · rw [hmul m, ihn.1 m (by omega), zero_mul, zero_add]
                split_ifs with hm0
                · rfl
                · rw [ihn.1 (m - 1) (by omega), zero_mul]
              · rw [hmul (n + 1), ihn.1 (n + 1) (by omega), zero_mul, zero_add]
                simp [ihn.2, pow_succ]
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        have hmul_coeff : ∀ m : ℕ,
            (((φ i) ^ e i) * ∏ j ∈ S, (φ j) ^ e j).coeff m =
              ∑ p ∈ Finset.antidiagonal m,
                ((φ i) ^ e i).coeff p.1 * (∏ j ∈ S, (φ j) ^ e j).coeff p.2 := fun m =>
          Polynomial.coeff_mul _ _ m
        refine ⟨fun m hm => ?_, ?_⟩
        · rw [hmul_coeff m]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
          by_cases h1 : e i < p.1
          · rw [(hlin (e i)).1 p.1 h1, zero_mul]
          · have h2 : ∑ j ∈ S, e j < p.2 := by omega
            rw [ih.1 p.2 h2, mul_zero]
        · rw [hmul_coeff (e i + ∑ j ∈ S, e j)]
          have hmem : (e i, ∑ j ∈ S, e j) ∈ Finset.antidiagonal (e i + ∑ j ∈ S, e j) :=
            Finset.mem_antidiagonal.mpr rfl
          rw [Finset.sum_eq_single (e i, ∑ j ∈ S, e j)]
          · rw [(hlin (e i)).2, ih.2, Finset.prod_insert hi]
          · intro p hp hne
            have hsum : p.1 + p.2 = e i + ∑ j ∈ S, e j := Finset.mem_antidiagonal.mp hp
            by_cases h1 : e i < p.1
            · rw [(hlin (e i)).1 p.1 h1, zero_mul]
            · have h2 : ∑ j ∈ S, e j < p.2 := by
                by_contra hle
                have hp1 : p.1 = e i := by omega
                have hp2 : p.2 = ∑ j ∈ S, e j := by omega
                exact hne (Prod.ext hp1 hp2)
              rw [ih.1 p.2 h2, mul_zero]
          · intro hnot
            exact absurd hmem hnot
  have hg_eq : g = ∑ e ∈ P.support, Polynomial.C (P.coeff e) *
      ∏ i : Fin d, (φ i) ^ e i := by
    dsimp only [g, φ]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    rfl
  have hsum_eq : ∀ e : Fin d →₀ ℕ, e.sum (fun _ m => m) = ∑ i : Fin d, e i := by
    intro e
    rw [Finsupp.sum_fintype]
    intro _; rfl
  have hcoeff_sum : ∀ (S : Finset (Fin d →₀ ℕ)) (f : (Fin d →₀ ℕ) → Polynomial F) (m : ℕ),
      (∑ a ∈ S, f a).coeff m = ∑ a ∈ S, (f a).coeff m := fun S f m =>
    map_sum (Polynomial.lcoeff F m) f S
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hg_eq, hcoeff_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [Polynomial.coeff_C_mul]
    have hlt : ∑ i : Fin d, e i < m := by
      have := hdeg e he
      rw [hsum_eq] at this
      omega
    rw [(hprod_coeff Finset.univ e).1 m hlt, mul_zero]
  · rw [hg_eq, hcoeff_sum]
    rw [MvPolynomial.eval_eq']
    have hsupp : (P.homogeneousComponent k).support =
        P.support.filter (fun e => e.sum (fun _ m => m) = k) := by
      ext e
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent,
        Finset.mem_filter]
      by_cases h : Finsupp.degree e = k
      · have h' : e.sum (fun _ m => m) = k := h
        simp [h, h']
      · have h' : e.sum (fun _ m => m) ≠ k := h
        simp [h, h']
    rw [hsupp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Polynomial.coeff_C_mul]
    by_cases heq : e.sum (fun _ m => m) = k
    · have hsum_k : ∑ i : Fin d, e i = k := by rwa [← hsum_eq]
      have hdeg_e : Finsupp.degree e = k := heq
      simp only [heq, ↓reduceIte, MvPolynomial.coeff_homogeneousComponent, hdeg_e]
      rw [← hsum_k, (hprod_coeff Finset.univ e).2]
    · have hlt : ∑ i : Fin d, e i < k := by
        have := hdeg e he
        rw [hsum_eq] at this
        rw [hsum_eq] at heq
        omega
      simp only [heq, ↓reduceIte]
      rw [(hprod_coeff Finset.univ e).1 k hlt, mul_zero]

/-! ### Section 4: Main theorem -/

set_option linter.dupNamespace false in
open MathlibExt.Combinatorics.FraserKakeyaWanted.Combinatorics.FraserKakeyaProblem in
/-- **Dvir's polynomial-method bound for finite-field Kakeya sets.** Let $d \ge 1$ and let $F_q$ be
a finite field with $q$ elements. Every Kakeya set $K \subseteq F_q^d$, that is, a set containing a
full affine line $\{a + t v : t \in F_q\}$ in every nonzero direction $v$, satisfies
$|K| \ge C_d q^d$ for a constant $C_d > 0$ depending only on $d$. Moreover, the proof of Theorem 3
of arXiv:0803.2336v3, an argument of N. Alon and T. Tao written out in Section 1.1 of that version,
gives the explicit bound $|K| \ge \binom{q+d-2}{d}$.

The hypothesis is stated with `IsKakeya`, which quantifies over all directions including zero;
for $d \ge 1$ this is equivalent to the nonzero-direction condition above, since a set
containing a line is nonempty.

Source: Z. Dvir, 'On the size of Kakeya sets in finite fields', J. Amer. Math. Soc. 22(4)
(2009), 1093–1097, https://doi.org/10.1090/s0894-0347-08-00607-3; theorem and section numbers
are those of the author's version arXiv:0803.2336v3 (2008), Theorem 1 and Theorem 3,
https://arxiv.org/abs/0803.2336v3. -/
public theorem dvir_kakeya_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] (K : Finset (Space F d)),
      IsKakeya (K : Set (Space F d)) →
        C * (Fintype.card F : ℝ) ^ d ≤ K.card ∧
        Nat.choose (Fintype.card F + d - 2) d ≤ K.card := by
  let C : ℝ := 1 / ((2 : ℝ) ^ d * (Nat.factorial d : ℝ))
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, fun F _ _ K hK => ?_⟩
  classical
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hchoose_le : Nat.choose (q + d - 2) d ≤ K.card := by
    by_contra hlt
    push Not at hlt
    let r : ℕ := q - 2
    let M : Finset (Fin d → ℕ) := monomialSet d r
    have hM_card : M.card = Nat.choose (q + d - 2) d := by
      have harg : r + d = q + d - 2 := by omega
      rw [card_monomialSet, harg]
    have hK_lt_M : K.card < M.card := by omega
    -- Build evaluation map `(M → F) → (K → F)` and apply pigeonhole.
    let ev : (M → F) → (K → F) := fun c x =>
      ∑ e : M, c e * ∏ i : Fin d, (x.1 i) ^ (e.1 i)
    have hcard_lt : Fintype.card (K → F) < Fintype.card (M → F) := by
      simp only [Fintype.card_fun, Fintype.card_coe]
      exact Nat.pow_lt_pow_right (by omega : 1 < Fintype.card F) hK_lt_M
    obtain ⟨c₁, c₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt ev hcard_lt
    let c : M → F := fun e => c₁ e - c₂ e
    have hc_ne : ∃ e : M, c e ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      funext e
      exact sub_eq_zero.mp (hall e)
    have hc_vanish : ∀ x : K, ∑ e : M, c e * ∏ i : Fin d, (x.1 i) ^ (e.1 i) = 0 := by
      intro x
      have h1 : ev c₁ x = ev c₂ x := congrFun heq x
      dsimp only [ev, c] at h1 ⊢
      simp only [sub_mul, Finset.sum_sub_distrib, h1, sub_self]
    -- Assemble `P : MvPolynomial (Fin d) F` from `c`.
    let P : MvPolynomial (Fin d) F :=
      ∑ e : M, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e.1) (c e)
    have hP_coeff : ∀ e : M,
        P.coeff (Finsupp.equivFunOnFinite.symm e.1) = c e := by
      intro e
      dsimp only [P]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e]
      · simp [MvPolynomial.coeff_monomial]
      · intro e' _ hne'
        have hne_fs : Finsupp.equivFunOnFinite.symm e'.1 ≠ Finsupp.equivFunOnFinite.symm e.1 := by
          intro hEq
          exact hne' (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective hEq))
        simp [MvPolynomial.coeff_monomial, hne_fs]
      · intro hnot
        exact absurd (Finset.mem_univ e) hnot
    have hP_ne : P ≠ 0 := by
      obtain ⟨e₀, he₀⟩ := hc_ne
      intro h0
      have h := hP_coeff e₀
      rw [h0, AddMonoidAlgebra.coeff_zero] at h
      exact he₀ h.symm
    have hP_eval_K : ∀ x ∈ K, MvPolynomial.eval x P = 0 := by
      intro x hx
      dsimp only [P]
      rw [map_sum]
      have hterm : ∀ e : M,
          MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e.1) (c e)) =
            c e * ∏ i : Fin d, (x i) ^ (e.1 i) := by
        intro e
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
        · rfl
        · intro _; simp
      simp only [hterm]
      exact hc_vanish ⟨x, hx⟩
    have hP_supp_deg : ∀ m ∈ P.support, m.sum (fun _ n => n) ≤ r := by
      intro m hm
      have hne_coeff : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      dsimp only [P] at hne_coeff
      rw [MvPolynomial.coeff_sum] at hne_coeff
      obtain ⟨e, _, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_coeff
      rw [MvPolynomial.coeff_monomial] at he_ne
      split_ifs at he_ne with hEq
      · subst hEq
        have hmem := mem_monomialSet.mp e.2
        have hsum : (Finsupp.equivFunOnFinite.symm e.1).sum (fun _ n => n) =
            ∑ i : Fin d, e.1 i := by
          rw [Finsupp.sum_fintype]
          · rfl
          · intro _; rfl
        rwa [hsum]
      · exact absurd rfl he_ne
    -- Let `k = P.totalDegree ≤ r` and `Pk = P.homogeneousComponent k ≠ 0`.
    let k : ℕ := P.totalDegree
    have hk_le : k ≤ r := by
      dsimp only [k, MvPolynomial.totalDegree]
      exact Finset.sup_le fun m hm => hP_supp_deg m hm
    have hP_supp_k : ∀ m ∈ P.support, m.sum (fun _ n => n) ≤ k := by
      intro m hm
      exact Finset.le_sup (f := fun s : Fin d →₀ ℕ => s.sum fun _ n => n) hm
    let Pk : MvPolynomial (Fin d) F := P.homogeneousComponent k
    have hPk_ne : Pk ≠ 0 := by
      have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
      obtain ⟨m₀, hm₀, hm₀_max⟩ :=
        Finset.exists_max_image P.support (fun s => s.sum fun _ n => n) hsupp_ne
      have hm₀_deg : m₀.sum (fun _ n => n) = k := by
        apply le_antisymm (hP_supp_k m₀ hm₀)
        dsimp only [k, MvPolynomial.totalDegree]
        exact Finset.sup_le fun m hm => hm₀_max m hm
      intro h0
      have hc0 := congrArg (fun p : MvPolynomial (Fin d) F => p.coeff m₀) h0
      have hm₀_fdeg : Finsupp.degree m₀ = k := hm₀_deg
      simp only [Pk, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_homogeneousComponent,
        hm₀_fdeg, ↓reduceIte] at hc0
      exact (MvPolynomial.mem_support_iff.mp hm₀) hc0
    -- Every direction `v : Space F d` satisfies `eval v Pk = 0`.
    have hPk_vanish : ∀ v : Space F d, MvPolynomial.eval v Pk = 0 := by
      intro v
      obtain ⟨y, hy⟩ := hK v
      let g : Polynomial F :=
        MvPolynomial.aeval (fun i => Polynomial.C (y i) + Polynomial.C (v i) * Polynomial.X) P
      have ⟨hg_hi, hg_lead⟩ := lineRestrict_coeff_eq_homogeneous P y v hP_supp_k
      have hg_zero_on_F : ∀ t : F, g.eval t = 0 := by
        intro t
        have hmem : y + t • v ∈ K := by
          have := hy ⟨t, rfl⟩
          simpa using this
        have heval : g.eval t = MvPolynomial.eval (y + t • v) P := by
          dsimp only [g]
          rw [MvPolynomial.aeval_def]
          change (Polynomial.evalRingHom t)
            (MvPolynomial.eval₂ Polynomial.C
              (fun i => Polynomial.C (y i) + Polynomial.C (v i) * Polynomial.X) P) = _
          rw [MvPolynomial.hom_eval₂]
          have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id F := by
            ext a; simp
          rw [hC]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_X]
          have hfun : (fun i => y i + v i * t) = y + t • v := by
            funext i
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
          rw [hfun]
          rfl
        rw [heval]
        exact hP_eval_K (y + t • v) hmem
      have hg_zero : g = 0 := by
        by_contra hg_ne
        have hdeg_le : g.natDegree ≤ k := by
          by_contra hgt
          push Not at hgt
          exact (Polynomial.leadingCoeff_ne_zero.mpr hg_ne) (hg_hi g.natDegree hgt)
        have hsub : (Finset.univ : Finset F).val ≤ g.roots :=
          (Multiset.le_iff_subset Finset.univ.nodup).mpr fun t _ =>
            (Polynomial.mem_roots hg_ne).mpr (hg_zero_on_F t)
        have hcard : q ≤ g.roots.card := by
          simpa [q] using Multiset.card_le_card hsub
        have hroots : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
        omega
      dsimp only [g] at hg_zero
      rw [← hg_lead, hg_zero, Polynomial.coeff_zero]
    -- Contradict non-vanishing of `Pk` on `F ^ d`.
    have hPk_deg : ∀ i : Fin d, Pk.degreeOf i < Fintype.card F := by
      intro i
      have h1 : Pk.degreeOf i ≤ k := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Finset.sup_le fun m hm => ?_
        have hne_c : Pk.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        rw [MvPolynomial.coeff_homogeneousComponent] at hne_c
        split_ifs at hne_c with hm_deg
        · have hle : m i ≤ m.sum (fun _ n => n) := by
            rw [Finsupp.sum_fintype]
            · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ i)
            · intro _; rfl
          have hm_eq : m.sum (fun _ n => n) = Finsupp.degree m := rfl
          omega
        · exact absurd rfl hne_c
      omega
    obtain ⟨v, hv⟩ := exists_eval_ne_zero_of_degreeOf_lt Pk hPk_ne hPk_deg
    exact hv (hPk_vanish v)
  refine ⟨?_, hchoose_le⟩
  -- Deduce `C * q ^ d ≤ choose (q + d - 2) d ≤ K.card`.
  have hreal_choose : C * (q : ℝ) ^ d ≤ (Nat.choose (q + d - 2) d : ℝ) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    dsimp only [C]
    rw [one_div_mul_eq_div, div_le_iff₀ (mul_pos h2_pos hfac_pos)]
    have hnat : (q - 1) ^ d ≤ Nat.choose (q + d - 2) d * Nat.factorial d := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hdesc : ∀ m : ℕ, (q - 1) ^ m ≤ Nat.descFactorial (q + m - 2) m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            have h1 : q + (m + 1) - 2 = (q + m - 2) + 1 := by omega
            rw [h1, Nat.succ_descFactorial_succ, pow_succ']
            have h2 : q - 1 ≤ q + m - 2 + 1 := by omega
            exact Nat.mul_le_mul h2 ihm
      exact hdesc d
    have hq_half : (q : ℝ) ≤ 2 * ((q - 1 : ℕ) : ℝ) := by
      have : q ≤ 2 * (q - 1) := by omega
      exact_mod_cast this
    have hpow : (q : ℝ) ^ d ≤ (2 : ℝ) ^ d * ((q - 1 : ℕ) : ℝ) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg q) hq_half d
    have hnat_real : ((q - 1 : ℕ) : ℝ) ^ d ≤
        (Nat.choose (q + d - 2) d : ℝ) * (Nat.factorial d : ℝ) := by
      exact_mod_cast hnat
    calc
      (q : ℝ) ^ d ≤ (2 : ℝ) ^ d * ((q - 1 : ℕ) : ℝ) ^ d := hpow
      _ ≤ (2 : ℝ) ^ d * ((Nat.choose (q + d - 2) d : ℝ) * (Nat.factorial d : ℝ)) :=
          mul_le_mul_of_nonneg_left hnat_real h2_pos.le
      _ = (Nat.choose (q + d - 2) d : ℝ) * ((2 : ℝ) ^ d * (Nat.factorial d : ℝ)) := by ring
  exact le_trans hreal_choose (by exact_mod_cast hchoose_le)

end Analysis.DvirKakeya

end MathlibExt.Analysis.DvirKakeyaWanted
