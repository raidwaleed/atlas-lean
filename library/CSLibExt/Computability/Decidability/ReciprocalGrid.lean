/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import MathlibExt.NumberTheory.ReciprocalGrid
import MathlibExt.NumberTheory.DPRM
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic

/-!
**Undecidability on a reciprocal grid.** With $k\ge6$ as part of the input, no algorithm decides
whether a polynomial in $\mathbb Z[x_1,\ldots,x_k]$ is nonnegative on $\{1-1/n:n\ge1\}^k$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities].
-/

@[expose] public section

namespace ReciprocalGrid

open MvPolynomial Cslib.Decidability

/-- **Sparse integer polynomial inputs.** A pair $(m,L)$ gives the arity $k=\max(m,6)$ and
terms $(e,a,b)$ representing $(a-b)\prod_{i<k}x_i^{e_i}$. A missing exponent is zero;
extra exponents are ignored. Repeated terms are added.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; encoding here. -/
abbrev Input := ℕ × List (List ℕ × ℕ × ℕ)

/-- **Polynomial given by a list of terms.** For $k$ variables the list $L$ represents
$\sum_{(e,a,b)\in L}(a-b)\prod_{i<k}x_i^{e_i}$, reading missing exponents as zero.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; encoding here. -/
noncomputable def polynomial (k : ℕ) (L : List (List ℕ × ℕ × ℕ)) : MvPolynomial (Fin k) ℤ :=
  (L.map fun t ↦ monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ t.1.getD i 0)
    ((t.2.1 : ℤ) - t.2.2)).sum

/-- **Nonnegativity on the reciprocal grid.** For the input $(m,L)$ put $k=\max(m,6)$.
The represented polynomial satisfies $p(1-1/n_1,\ldots,1-1/n_k)\ge0$ for all $n_i\ge1$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]. -/
def Nonnegative (I : Input) : Prop :=
  ∀ n : Fin (max I.1 6) → ℕ+, 0 ≤ eval₂Hom (Int.castRingHom ℚ) (fun i ↦ 1 - (n i : ℚ)⁻¹)
    (polynomial _ I.2)

/-- **Negativity somewhere on the reciprocal grid.** For $k=\max(m,6)$, there exist positive
integers $n_1,\ldots,n_k$ with $p(1-1/n_1,\ldots,1-1/n_k)<0$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]. -/
def HasNegativeValue (I : Input) : Prop :=
  ∃ n : Fin (max I.1 6) → ℕ+, eval₂Hom (Int.castRingHom ℚ) (fun i ↦ 1 - (n i : ℚ)⁻¹)
    (polynomial _ I.2) < 0

/-- **Computable reciprocal substitution on sparse terms.** Given one full exponent vector
for every nonzero coefficient of $q$, compute $d=\max_a\sum_i a_i$ (zero for the empty list).
Return $(d-a_i)_i$ with the same coefficient, in the basis of powers of $1-x_i$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, proof of Lemma 5.1) (not read; unverified)][hatami2011graphdensities]. -/
def clearedTerms (L : List (List ℕ × ℕ × ℕ)) : List (List ℕ × ℕ × ℕ) :=
  L.map fun t ↦ (t.1.map ((L.map fun u ↦ u.1.sum).foldr max 0 - ·), t.2)

/-- **Effectivity of exponent complementation.** The sparse-list map
$(a,c_a)\mapsto((d-a_i)_i,c_a)$, including the calculation of $d$, is primitive recursive.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; code derived here. -/
theorem primrec_clearedTerms : Primrec clearedTerms := by
  have hd : Primrec (fun L : List (List ℕ × ℕ × ℕ) ↦ (L.map fun u ↦ u.1.sum).foldr max 0) :=
    Primrec.list_foldr (Primrec.list_map Primrec.id (Primrec.list_sum
      (Primrec.fst.comp Primrec.snd)).to₂) (.const 0) (Primrec.nat_max.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_map Primrec.id ((Primrec.list_map (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_sub.comp (hd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂).pair
    (Primrec.snd.comp Primrec.snd)).to₂

/-- **Full sparse listing.** List each exponent vector $a$ in the support of $q$ once,
with $c_a=\max(c_a,0)-\max(-c_a,0)$. The order of the terms does not matter.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; encoding here. -/
noncomputable def termsOf {k : ℕ} (q : MvPolynomial (Fin k) ℤ) : List (List ℕ × ℕ × ℕ) :=
  q.support.toList.map fun a ↦ (List.ofFn (fun i ↦ a i), (q.coeff a).toNat, (-q.coeff a).toNat)

private theorem fullVector {k : ℕ} (a : Fin k →₀ ℕ) :
    (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ (List.ofFn (fun j ↦ a j)).getD i 0) = a := by
  ext i
  simp [List.getD_eq_getElem?_getD]

/-- **Every polynomial has a sparse input code.** Decoding the full coefficient list of $q$
returns $q=\sum_a c_a x^a$, including the empty list when $q=0$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]; encoding here. -/
theorem polynomial_termsOf {k : ℕ} (q : MvPolynomial (Fin k) ℤ) :
    polynomial k (termsOf q) = q := by
  simp only [polynomial, termsOf, List.map_map, Function.comp_def, fullVector,
    Int.toNat_sub_toNat_neg, Finset.sum_map_toList]
  exact q.as_sum.symm

private theorem max_degree_list {α : Type*} [DecidableEq α] (f : α → ℕ) (L : List α) :
    (L.map f).foldr max 0 = L.toFinset.sup f := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private theorem degree_of_terms {k : ℕ} (q : MvPolynomial (Fin k) ℤ) :
    ((termsOf q).map fun t ↦ t.1.sum).foldr max 0 = q.totalDegree := by
  classical
  simp only [termsOf, List.map_map, Function.comp_def, List.sum_ofFn, max_degree_list,
    Finset.toList_toFinset, totalDegree]
  exact Finset.sup_congr rfl fun a _ ↦ (Finsupp.sum_fintype a (fun _ e ↦ e) (fun _ ↦ rfl)).symm

/-- **Correctness of the sparse clearing algorithm.** Interpreting its output in the basis
of $1-x_i$ gives exactly $\sum_a c_a\prod_i(1-x_i)^{d-a_i}$ for $d=\deg q$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, proof of Lemma 5.1) (not read; unverified)][hatami2011graphdensities]. -/
theorem polynomial_clearedTerms {k : ℕ} (q : MvPolynomial (Fin k) ℤ) :
    aeval (fun i ↦ 1 - X i) (polynomial k (clearedTerms (termsOf q))) = clearDenominators q := by
  classical
  simp only [clearedTerms, degree_of_terms]
  simp only [polynomial, termsOf, List.map_map, Function.comp_def, Finset.sum_map_toList, map_sum,
    aeval_monomial, Int.toNat_sub_toNat_neg, Finsupp.prod_pow, clearDenominators]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [List.map_ofFn, List.getD_eq_getElem?_getD]

private theorem primrec_fixed_pow (e : ℕ) : Primrec fun n : ℕ ↦ n ^ e := by
  induction e with
  | zero => simpa using (Primrec.const (α := ℕ) 1)
  | succ e ih => simpa only [pow_succ, id_eq] using Primrec.nat_mul.comp ih Primrec.id

-- A coefficient polynomial in the parameter is evaluated as a difference of two naturals.
private theorem coefficient_code (p : Polynomial ℤ) :
    ∃ a b : ℕ → ℕ, Primrec a ∧ Primrec b ∧ ∀ n : ℕ, (a n : ℤ) - b n = p.eval (n : ℤ) := by
  induction p using Polynomial.induction_on' with
  | monomial e z =>
    refine ⟨fun n ↦ z.toNat * n ^ e, fun n ↦ (-z).toNat * n ^ e,
      Primrec.nat_mul.comp (.const _) (primrec_fixed_pow e),
      Primrec.nat_mul.comp (.const _) (primrec_fixed_pow e), fun n ↦ ?_⟩
    simp only [Nat.cast_mul, Nat.cast_pow, Polynomial.eval_monomial, ← sub_mul,
      Int.toNat_sub_toNat_neg]
  | add p q ihp ihq =>
    obtain ⟨a, b, ha, hb, hp⟩ := ihp
    obtain ⟨c, d, hc, hd, hq⟩ := ihq
    refine ⟨fun n ↦ a n + c n, fun n ↦ b n + d n, Primrec.nat_add.comp ha hc,
      Primrec.nat_add.comp hb hd, fun n ↦ ?_⟩
    rw [Polynomial.eval_add, ← hp, ← hq, Nat.cast_add, Nat.cast_add]
    abel

private theorem code_specialization {k : ℕ} (p : MvPolynomial (Fin k) (Polynomial ℤ)) :
    ∃ f : ℕ → List (List ℕ × ℕ × ℕ), Primrec f ∧ ∀ n : ℕ,
      polynomial k (f n) = MvPolynomial.map (Polynomial.evalRingHom (n : ℤ)) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e z =>
    obtain ⟨a, b, ha, hb, hab⟩ := coefficient_code z
    refine ⟨fun n ↦ [(List.ofFn (fun i ↦ e i), a n, b n)],
      Primrec.list_cons.comp ((Primrec.const _).pair (ha.pair hb)) (.const []), fun n ↦ ?_⟩
    simp only [polynomial, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      fullVector, hab, map_monomial, Polynomial.coe_evalRingHom]
  | add p q ihp ihq =>
    obtain ⟨f, hf, hfp⟩ := ihp
    obtain ⟨g, hg, hgq⟩ := ihq
    refine ⟨fun n ↦ f n ++ g n, Primrec.list_append.comp hf hg, fun n ↦ ?_⟩
    rw [map_add, ← hfp, ← hgq]
    simp [polynomial]

private theorem mv_representation {α : Type*} {p : (α → ℕ) → ℤ} (hp : IsPoly p) :
    ∃ P : MvPolynomial α ℤ, ∀ v : α → ℕ, eval (fun i ↦ (v i : ℤ)) P = p v := by
  induction hp with
  | proj i => exact ⟨X i, fun v ↦ eval_X i⟩
  | const z => exact ⟨C z, fun v ↦ eval_C z⟩
  | sub _ _ ihf ihg =>
    obtain ⟨f, hf⟩ := ihf
    obtain ⟨g, hg⟩ := ihg
    exact ⟨f - g, fun v ↦ by rw [map_sub, hf, hg]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨f, hf⟩ := ihf
    obtain ⟨g, hg⟩ := ihg
    exact ⟨f * g, fun v ↦ by rw [map_mul, hf, hg]⟩

-- The parameter stays free when the finitely many witness coordinates are reindexed.
private theorem finite_representation (S : ℕ → Prop) (hS : REPred S) :
    ∃ (m : ℕ) (q : MvPolynomial (Unit ⊕ Fin m) ℤ), ∀ n : ℕ,
      S n ↔ ∃ w : Fin m → ℕ, eval (Sum.elim (fun _ ↦ (n : ℤ)) (fun i ↦ (w i : ℤ))) q = 0 := by
  classical
  obtain ⟨β, p, hp⟩ := (MathlibExt.NumberTheory.DPRMWanted.dprm_theorem {n | S n}).mp hS
  obtain ⟨P, hP⟩ := mv_representation p.isPoly
  obtain ⟨m, f, hf, q, hq⟩ := exists_fin_right_rename P
  refine ⟨m, q, fun n ↦ ?_⟩
  have he (u : β → ℕ) : p (Sum.elim (fun _ ↦ n) u) =
      eval (Sum.elim (fun _ ↦ (n : ℤ)) (fun j ↦ (u (f j) : ℤ))) q := by
    rw [← hP, hq, eval_rename]
    apply congrArg (fun g ↦ eval g q)
    funext x
    cases x <;> rfl
  have hn : S n ↔ ∃ u : β → ℕ, p (Sum.elim (fun _ ↦ n) u) = 0 := hp (fun _ ↦ n)
  rw [hn]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u ∘ f, (he u).symm.trans hu⟩
  · rintro ⟨w, hw⟩
    refine ⟨Function.extend f w (fun _ ↦ 0), ?_⟩
    simpa only [he, hf.extend_apply] using hw

-- Make the input parameter a coefficient variable. Translate each natural witness by one
-- and pad with unused coordinates when there are fewer than six witnesses.
private noncomputable def positiveFamily {m : ℕ} (q : MvPolynomial (Unit ⊕ Fin m) ℤ) :
    MvPolynomial (Fin (max m 6)) (Polynomial ℤ) :=
  eval₂Hom (C.comp Polynomial.C) (Sum.elim (fun _ ↦ C Polynomial.X)
    (fun i ↦ X (Fin.castLE (Nat.le_max_left m 6) i) - 1)) q

private theorem eval_positiveFamily {m : ℕ} (q : MvPolynomial (Unit ⊕ Fin m) ℤ)
    (t : ℕ) (n : Fin (max m 6) → ℕ+) :
    eval₂Hom (Polynomial.evalRingHom (t : ℤ)) (fun i ↦ (n i : ℤ)) (positiveFamily q) =
      eval (Sum.elim (fun _ ↦ (t : ℤ))
        (fun i ↦ ((n (Fin.castLE (Nat.le_max_left m 6) i)).natPred : ℤ))) q := by
  rw [positiveFamily, map_eval₂Hom]
  apply eval₂Hom_congr _ _ rfl
  · ext z
    simp
  · funext i
    cases i with
    | inl u => simp
    | inr j =>
      simp only [Sum.elim_inr, map_sub, eval₂Hom_X', map_one]
      have hsucc := (n (Fin.castLE (Nat.le_max_left m 6) j)).natPred_add_one
      omega

private theorem lift_witnesses {m : ℕ} (w : Fin m → ℕ) :
    ∃ n : Fin (max m 6) → ℕ+, ∀ j, (n (Fin.castLE (Nat.le_max_left m 6) j)).natPred = w j := by
  refine ⟨fun i ↦ (if h : i.val < m then w ⟨i.val, h⟩ else 0).succPNat, fun j ↦ ?_⟩
  simp [j.isLt]

-- Clear the fixed Diophantine polynomial before specializing its parameter. This gives one
-- finite polynomial template whose integer-coefficient specializations are primitive recursive.
private theorem reduce_re_pred (S : ℕ → Prop) (hS : REPred S) : S ≤₀ HasNegativeValue := by
  obtain ⟨m, q, hq⟩ := finite_representation S hS
  obtain ⟨f, hf, hpoly⟩ := code_specialization (clearDenominators (positiveFamily q ^ 2 - 1))
  refine ⟨fun t ↦ (m, f t), ((Primrec.const m).pair hf).to_comp, fun t ↦ ?_⟩
  have he (n : Fin (max m 6) → ℕ+) : eval₂Hom (Int.castRingHom ℚ) (fun i ↦ 1 - (n i : ℚ)⁻¹)
      (polynomial _ (f t)) < 0 ↔ eval (Sum.elim (fun _ ↦ (t : ℤ))
        (fun i ↦ ((n (Fin.castLE (Nat.le_max_left m 6) i)).natPred : ℤ))) q = 0 := by
    rw [hpoly, eval₂Hom_map_hom, eval_clear_sq_sub_one_neg_iff, eval_positiveFamily]
  rw [hq]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨n, hn⟩ := lift_witnesses w
    exact ⟨n, (he n).mpr (by simpa only [hn] using hw)⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, (he n).mp hn⟩

/-- **No algorithm decides either sign question on the reciprocal grid.** For input arity
$k\ge6$ and $p\in\mathbb Z[x_1,\ldots,x_k]$, neither $\forall x\in S^k,\ p(x)\ge0$ nor
$\exists x\in S^k,\ p(x)<0$ is computable or decidable by a multi-stack Turing machine,
where $S=\{1-1/n:n\ge1\}$.

Source: [H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
densities* (§5, Lemma 5.1) (not read; unverified)][hatami2011graphdensities]. -/
theorem undecidable_sign : (¬ComputablePred Nonnegative) ∧ (¬TM2Decidable Nonnegative) ∧
    (¬ComputablePred HasNegativeValue) ∧ (¬TM2Decidable HasNegativeValue) := by
  have hneg : ¬ComputablePred HasNegativeValue := by
    intro hdec
    apply ComputablePred.halting_problem 0
    have hRE := (ComputablePred.halting_problem_re 0).comp (Computable.ofNat Nat.Partrec.Code)
    have hred := ComputablePred.computable_of_manyOneReducible (reduce_re_pred _ hRE) hdec
    refine ComputablePred.computable_of_manyOneReducible
      ⟨Encodable.encode, Computable.encode, ?_⟩ hred
    intro c
    simp
  have hnon : ¬ComputablePred Nonnegative := fun hc ↦ hneg (hc.not.of_eq fun I ↦ by
    simp [Nonnegative, HasNegativeValue])
  exact ⟨hnon, fun h ↦ hnon (tm2Decidable_iff_computablePred.mp h), hneg,
    fun h ↦ hneg (tm2Decidable_iff_computablePred.mp h)⟩

attribute [inherit_doc polynomial] polynomial.eq_1
attribute [inherit_doc Nonnegative] Nonnegative.eq_1
attribute [inherit_doc HasNegativeValue] HasNegativeValue.eq_1
attribute [inherit_doc clearedTerms] clearedTerms.eq_1
attribute [inherit_doc termsOf] termsOf.eq_1

end ReciprocalGrid
