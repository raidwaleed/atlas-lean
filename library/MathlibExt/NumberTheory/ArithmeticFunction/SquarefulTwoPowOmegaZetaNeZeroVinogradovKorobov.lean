/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmega
public import MathlibExt.NumberTheory.KFull
public import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
public import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmegaZetaFourthMomentLeUniform

import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.NumberTheory.Bertrand
import MathlibExt.Analysis.Fourier.ZModAddCharSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.ZetaZeros
import MathlibExt.NumberTheory.LSeries.RiemannZetaLogDeriv
import MathlibExt.NumberTheory.PrimeCounting.Uniform.CharacterDisk
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDisks
import MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegion
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Vinogradov–Korobov zero-free region for the Riemann zeta function

This module proves `MetaMathlibExt.zeta_ne_zero_vinogradov_korobov`: there are real constants
$C > 0$ and $t_0 \ge 3$ such that $\zeta(\sigma + it) \ne 0$ whenever $|t| \ge t_0$ and
$\sigma \ge 1 - C / \bigl((\log |t|)^{2/3} (\log \log |t|)^{1/3}\bigr)$. Every other declaration
of the module is a private helper. The proof has four steps (with an explicit width constant
$C = 10^{-10}$ and existentially supplied height thresholds).

1. **Mean value theorem.** Let $J_{s,k}(P)$ be the number of pairs of $s$-tuples of integers in
   $[1, P]$ with equal $j$-th power sums for $1 \le j \le k$. Linnik's $p$-adic iteration gives,
   for $k \ge 2$, $r \ge 0$, $P \ge 1$ and $s = k(k + r)$,
   $J_{s,k}(P) \le (2k(k + r))^{k^3 + 5k(k + r)r} P^{2s - k(k+1)/2 + (k(k+1)/2)(1 - 1/k)^r}$.
2. **Exponential sums.** For $t > 1$ and integers $1024 \le N \le t^2$ and $N < R \le 2N$,
   $$\Bigl|\sum_{N < n \le R} n^{-it}\Bigr| \le
     1028 (1 + \log N) N^{1 - 10^{-9} (\log N / \log t)^2}.$$
   Averaging over the shifts $n \mapsto n + ab$ and a Taylor expansion of $\log (n + ab)$ turn
   the sum into bilinear sums of polynomial phases in $ab$. Hölder's inequality bounds these by
   step 1 times, for each Taylor coefficient $\gamma$, a sum over $d$ of geometric sums in
   $\gamma d$; these are estimated by counting the $d$ for which $\gamma d$ is close to an
   integer.
3. **Growth of $\zeta$.** There is $t_1 \ge 4$ such that $|\zeta(\sigma + it)| \le (\log t)^3$ for
   $t \ge t_1$ and $1 - 10^{-3} (\log \log t / \log t)^{2/3} \le \sigma \le 3$. This follows from
   the Euler–Maclaurin expansion of $\zeta$ with about $t^2$ terms, partial summation and step 2
   on dyadic blocks.
4. **Zeros.** Landau's lemma on discs of radius about $(\log \log t / \log t)^{2/3}$, step 3 and the
   inequality $3 + 4 \cos \theta + \cos 2\theta \ge 0$ for the logarithmic derivative of $\zeta$
   give the region for $t \ge t_0$ with $C = 10^{-10}$. Landau's lemma for $\zeta$ follows from
   `MetaMathlibExt.zero_count_and_norm_logDeriv_sub_le`, and the $3$–$4$–$1$ inequality is
   `DirichletCharacter.logDeriv_three_four_one` for the character modulo $1$. The conjugation
   symmetry `riemannZeta_conj` gives $t \le -t_0$.

## Main results

* `MetaMathlibExt.zeta_ne_zero_vinogradov_korobov`: the Vinogradov–Korobov zero-free region.

## References

* Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the Distribution of the
  Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24 (2024), Article A110, Lemma 6.
-/

namespace MetaMathlibExt

namespace VinogradovKorobov

/-! ### Step 1: the mean value theorem -/

section

open Finset Polynomial ComplexConjugate

/-- Powers `x ^ (j + 1)` for `j < k`. -/
private def pv (k : ℕ) (x : ℤ) : Fin k → ℤ := fun j => x ^ (j.val + 1)

/-- Power sums of a finite family. -/
private def ps (k : ℕ) {ι : Type*} [Fintype ι] (x : ι → ℤ) : Fin k → ℤ := ∑ i, pv k (x i)

/-- The number of pairs `(x, y) ∈ S × T` with `v x = w y`. -/
private def wc {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (k : ℕ) (S : Finset ι) (T : Finset κ)
    (v : ι → Fin k → ℤ) (w : κ → Fin k → ℤ) : ℕ :=
  #{q ∈ S ×ˢ T | v q.1 = w q.2}

/-- The Vinogradov count `J_{s,k}(A)`. -/
private def JJ (k s : ℕ) (A : Finset ℤ) : ℕ :=
  wc k (Fintype.piFinset fun _ : Fin s => A) (Fintype.piFinset fun _ : Fin s => A) (ps k) (ps k)

section
variable {k : ℕ} {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The number of `x ∈ S` with `v x = c`. -/
private def fib (S : Finset ι) (v : ι → Fin k → ℤ) (c : Fin k → ℤ) : ℕ := #{x ∈ S | v x = c}

private lemma wc_eq_sum (S : Finset ι) (T : Finset κ) (v : ι → Fin k → ℤ) (w : κ → Fin k → ℤ)
    (U : Finset (Fin k → ℤ)) (hU : ∀ x ∈ S, v x ∈ U) :
    wc k S T v w = ∑ c ∈ U, fib S v c * fib T w c := by
  classical
  unfold wc fib
  rw [Finset.card_filter, Finset.sum_product]
  rw [← Finset.sum_fiberwise_of_maps_to (g := v) (t := U) hU]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.card_filter, Finset.sum_mul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [one_mul, Finset.card_filter]
    exact Finset.sum_congr rfl fun y _ => by rw [hx]; exact if_congr eq_comm rfl rfl
  · simp

private lemma wc_sq_le (S : Finset ι) (T : Finset κ) (v : ι → Fin k → ℤ) (w : κ → Fin k → ℤ) :
    wc k S T v w ^ 2 ≤ wc k S S v v * wc k T T w w := by
  classical
  set U := S.image v ∪ T.image w
  have hS : ∀ x ∈ S, v x ∈ U := fun x hx => mem_union_left _ (mem_image_of_mem v hx)
  have hT : ∀ x ∈ T, w x ∈ U := fun x hx => mem_union_right _ (mem_image_of_mem w hx)
  rw [wc_eq_sum S T v w U hS, wc_eq_sum S S v v U hS, wc_eq_sum T T w w U hT]
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq U (fib S v) (fib T w)

private lemma wc_le_of_sq (S : Finset ι) (T : Finset κ) (v : ι → Fin k → ℤ) (w : κ → Fin k → ℤ)
    {B : ℕ} (hS : wc k S S v v ≤ B) (hT : wc k T T w w ≤ B) : wc k S T v w ≤ B := by
  have h := wc_sq_le S T v w
  have : wc k S T v w ^ 2 ≤ B ^ 2 := h.trans (by rw [sq]; exact Nat.mul_le_mul hS hT)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this

/-- Shifting one side by `d` does not increase the pair count: `J(d) ≤ J(0)`. -/
private lemma wc_add_le (S : Finset ι) (v : ι → Fin k → ℤ) (d : Fin k → ℤ) :
    wc k S S v (fun x => v x + d) ≤ wc k S S v v := by
  refine wc_le_of_sq _ _ _ _ le_rfl (le_of_eq ?_)
  unfold wc
  congr 1
  ext q
  simp

end

section

variable {k : ℕ} {ι : Type*} [Fintype ι]

/-- Power sums including exponent `0`. -/
private def P (l : ℕ) (x : ι → ℤ) : ℤ := ∑ i, x i ^ l

private lemma ps_apply (x : ι → ℤ) (j : Fin k) : ps k x j = P (j.val + 1) x := by
  simp [ps, pv, P, Finset.sum_apply]

private lemma P_add (m : ℕ) (x : ι → ℤ) (c : ℤ) :
    P m (fun i => x i + c) = ∑ l ∈ range (m + 1), (m.choose l : ℤ) * c ^ (m - l) * P l x := by
  simp only [P, add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

private lemma P_eq_of_ps_eq {κ : Type*} [Fintype κ] (x : ι → ℤ) (y : κ → ℤ)
    (hc : Fintype.card ι = Fintype.card κ) (h : ps k x = ps k y) :
    ∀ l ≤ k, P l x = P l y := by
  intro l hl
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · simp [P, hc]
  · obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    have := congrFun h ⟨j, by omega⟩
    rwa [ps_apply, ps_apply] at this

private lemma ps_add_eq {κ : Type*} [Fintype κ] (x : ι → ℤ) (y : κ → ℤ)
    (hc : Fintype.card ι = Fintype.card κ) (h : ps k x = ps k y) (c : ℤ) :
    ps k (fun i => x i + c) = ps k (fun i => y i + c) := by
  have hP := P_eq_of_ps_eq x y hc h
  funext j
  rw [ps_apply, ps_apply, P_add, P_add]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hP l (by have := j.2; simp at hl; omega)]

private lemma ps_add_iff {κ : Type*} [Fintype κ] (x : ι → ℤ) (y : κ → ℤ)
    (hc : Fintype.card ι = Fintype.card κ) (c : ℤ) :
    ps k (fun i => x i + c) = ps k (fun i => y i + c) ↔ ps k x = ps k y := by
  refine ⟨fun h => ?_, fun h => ps_add_eq x y hc h c⟩
  have := ps_add_eq _ _ hc h (-c)
  simpa using this

private lemma ps_mul (x : ι → ℤ) (p : ℤ) (j : Fin k) :
    ps k (fun i => p * x i) j = p ^ (j.val + 1) * ps k x j := by
  rw [ps_apply, ps_apply]
  simp [P, mul_pow, Finset.mul_sum]

private lemma ps_mul_iff {κ : Type*} [Fintype κ] (x : ι → ℤ) (y : κ → ℤ) {p : ℤ} (hp : p ≠ 0) :
    ps k (fun i => p * x i) = ps k (fun i => p * y i) ↔ ps k x = ps k y := by
  constructor
  · intro h
    funext j
    have := congrFun h j
    rw [ps_mul, ps_mul] at this
    exact mul_left_cancel₀ (pow_ne_zero _ hp) this
  · intro h
    funext j
    rw [ps_mul, ps_mul, h]

variable (k)

private lemma JJ_mono (s : ℕ) {A B : Finset ℤ} (h : A ⊆ B) : JJ k s A ≤ JJ k s B := by
  unfold JJ wc
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.product_subset_product (Fintype.piFinset_subset _ _ fun _ => h)
    (Fintype.piFinset_subset _ _ fun _ => h)

private lemma JJ_image_add (s : ℕ) (A : Finset ℤ) (c : ℤ) :
    JJ k s (A.image (· + c)) = JJ k s A := by
  unfold JJ wc
  symm
  refine Finset.card_nbij' (fun q => (fun i => q.1 i + c, fun i => q.2 i + c))
    (fun q => (fun i => q.1 i - c, fun i => q.2 i - c)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset, mem_image] at hq ⊢
    exact ⟨⟨fun i => ⟨_, hq.1.1 i, rfl⟩, fun i => ⟨_, hq.1.2 i, rfl⟩⟩,
      (ps_add_iff _ _ rfl c).2 hq.2⟩
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset, mem_image] at hq ⊢
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · obtain ⟨a, ha, he⟩ := hq.1.1 i; rw [← he]; simpa using ha
    · obtain ⟨a, ha, he⟩ := hq.1.2 i; rw [← he]; simpa using ha
    · have := (ps_add_iff (k := k) (fun i => q.1 i - c) (fun i => q.2 i - c) rfl c).1
      simp only [sub_add_cancel] at this
      exact this hq.2
  · intro q _; simp
  · intro q _; simp

private lemma JJ_image_mul (s : ℕ) (A : Finset ℤ) {p : ℤ} (hp : p ≠ 0) :
    JJ k s (A.image (p * ·)) = JJ k s A := by
  unfold JJ wc
  symm
  refine Finset.card_nbij' (fun q => (fun i => p * q.1 i, fun i => p * q.2 i))
    (fun q => (fun i => q.1 i / p, fun i => q.2 i / p)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset, mem_image] at hq ⊢
    exact ⟨⟨fun i => ⟨_, hq.1.1 i, rfl⟩, fun i => ⟨_, hq.1.2 i, rfl⟩⟩,
      (ps_mul_iff _ _ hp).2 hq.2⟩
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset, mem_image] at hq ⊢
    have h1 : ∀ i, p * (q.1 i / p) = q.1 i := fun i => by
      obtain ⟨a, _, he⟩ := hq.1.1 i; rw [← he, Int.mul_ediv_cancel_left _ hp]
    have h2 : ∀ i, p * (q.2 i / p) = q.2 i := fun i => by
      obtain ⟨a, _, he⟩ := hq.1.2 i; rw [← he, Int.mul_ediv_cancel_left _ hp]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · obtain ⟨a, ha, he⟩ := hq.1.1 i; rw [← he, Int.mul_ediv_cancel_left _ hp]; exact ha
    · obtain ⟨a, ha, he⟩ := hq.1.2 i; rw [← he, Int.mul_ediv_cancel_left _ hp]; exact ha
    · rw [← ps_mul_iff _ _ hp]
      simp only [h1, h2]
      exact hq.2
  · intro q hq
    simp [Int.mul_ediv_cancel_left _ hp]
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, Fintype.mem_piFinset, mem_image] at hq
    ext i
    · obtain ⟨a, _, he⟩ := hq.1.1 i; simp only; rw [← he, Int.mul_ediv_cancel_left _ hp]
    · obtain ⟨a, _, he⟩ := hq.1.2 i; simp only; rw [← he, Int.mul_ediv_cancel_left _ hp]

private lemma JJ_Icc (s : ℕ) (a : ℤ) (L : ℕ) :
    JJ k s (Icc a (a + L - 1)) = JJ k s (Icc 1 (L : ℤ)) := by
  have : Icc a (a + L - 1) = (Icc 1 (L : ℤ)).image (· + (a - 1)) := by
    ext x; simp only [mem_Icc, mem_image]
    constructor
    · intro h; exact ⟨x - (a - 1), by omega, by ring⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [this, JJ_image_add]

end

private lemma esymm_eq_of_psum_eq {R : Type*} [CommRing R] {k : ℕ} (z z0 : Fin k → R)
    (hunit : ∀ n, 1 ≤ n → n ≤ k → IsUnit (n : R))
    (h : ∀ j, 1 ≤ j → j ≤ k → ∑ i, z i ^ j = ∑ i, z0 i ^ j) :
    ∀ n ≤ k, (univ.val.map z).esymm n = (univ.val.map z0).esymm n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [Multiset.esymm]
    have key : ∀ y : Fin k → R, (n : R) * (univ.val.map y).esymm n = (-1) ^ (n + 1) *
        ∑ a ∈ antidiagonal n with a.1 < n,
          (-1) ^ a.1 * (univ.val.map y).esymm a.1 * ∑ i, y i ^ a.2 := by
      intro y
      have := congrArg (MvPolynomial.aeval y) (MvPolynomial.mul_esymm_eq_sum (Fin k) R n)
      simpa [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, map_sum, map_mul,
        map_pow] using this
    have e : (n : R) * (univ.val.map z).esymm n = (n : R) * (univ.val.map z0).esymm n := by
      rw [key z, key z0]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [mem_filter, mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (by omega), h a.2 (by omega) (by omega)]
    exact (hunit n hn0 hn).mul_left_cancel e

private lemma prod_eq_of_esymm_eq {R : Type*} [CommRing R] {k : ℕ} (z z0 : Fin k → R)
    (h : ∀ n ≤ k, (univ.val.map z).esymm n = (univ.val.map z0).esymm n) (x : R) :
    ∏ l, (x - z l) = ∏ l, (x - z0 l) := by
  have hz := Multiset.prod_X_sub_X_eq_sum_esymm (univ.val.map z)
  have hz0 := Multiset.prod_X_sub_X_eq_sum_esymm (univ.val.map z0)
  have e1 : ((univ.val.map z).map fun t => X - C t).prod =
      ((univ.val.map z0).map fun t => X - C t).prod := by
    rw [hz, hz0]
    simp only [Multiset.card_map, card_val, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (by simp at hj; omega)]
  have e := congrArg (Polynomial.eval x) e1
  simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub,
    eval_X, eval_C] at e
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  exact e

section

variable {p k : ℕ}

private lemma isUnit_of_cast_ne_zero (hp : p.Prime) (hk : k ≠ 0) (a : ZMod (p ^ k))
    (ha : ZMod.castHom (dvd_pow_self p hk) (ZMod p) a ≠ 0) : IsUnit a := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right _ ?_
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  apply ha
  rw [ZMod.castHom_apply, ← ZMod.natCast_zmod_val a, ZMod.cast_natCast (dvd_pow_self p hk),
    ZMod.natCast_eq_zero_iff]
  exact hd

private lemma natCast_isUnit (hp : p.Prime) (hkp : k < p) (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ k) :
    IsUnit (n : ZMod (p ^ k)) := by
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right _ ?_
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

private lemma perm_of_psum_eq (hp : p.Prime) (hk : k ≠ 0) (hkp : k < p)
    (z z0 : Fin k → ZMod (p ^ k))
    (hz0 : ∀ i i', ZMod.castHom (dvd_pow_self p hk) (ZMod p) (z0 i) =
      ZMod.castHom (dvd_pow_self p hk) (ZMod p) (z0 i') → i = i')
    (hz : ∀ i i', ZMod.castHom (dvd_pow_self p hk) (ZMod p) (z i) =
      ZMod.castHom (dvd_pow_self p hk) (ZMod p) (z i') → i = i')
    (h : ∀ j, 1 ≤ j → j ≤ k → ∑ i, z i ^ j = ∑ i, z0 i ^ j) :
    ∃ π : Equiv.Perm (Fin k), ∀ i, z i = z0 (π i) := by
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk hp.one_lt⟩
  set red := ZMod.castHom (dvd_pow_self p hk) (ZMod p)
  have hes := esymm_eq_of_psum_eq z z0 (fun n h1 hn => natCast_isUnit hp hkp n h1 hn) h
  -- for each `i`, some `l` has the same residue, and then `z i = z0 l`
  have key : ∀ i, ∃ l, z i = z0 l := by
    intro i
    have hprod : ∏ l, (z i - z0 l) = 0 := by
      rw [← prod_eq_of_esymm_eq z z0 hes (z i)]
      exact Finset.prod_eq_zero (mem_univ i) (sub_self _)
    by_contra hne
    push Not at hne
    -- if no residue matches, the product is a unit
    by_cases hm : ∃ l, red (z i) = red (z0 l)
    · obtain ⟨l, hl⟩ := hm
      have hunit : IsUnit (∏ l' ∈ univ.erase l, (z i - z0 l')) := by
        refine IsUnit.prod_iff.mpr fun l' hl' => isUnit_of_cast_ne_zero hp hk _ ?_
        rw [map_sub, sub_ne_zero, hl]
        intro he
        exact (Finset.ne_of_mem_erase hl') (hz0 _ _ he).symm
      rw [← Finset.mul_prod_erase _ _ (mem_univ l)] at hprod
      have := (hunit.mul_left_eq_zero).1 hprod
      exact hne l (sub_eq_zero.1 this)
    · push Not at hm
      have hunit : IsUnit (∏ l, (z i - z0 l)) := by
        refine IsUnit.prod_iff.mpr fun l _ => isUnit_of_cast_ne_zero hp hk _ ?_
        rw [map_sub, sub_ne_zero]
        exact hm l
      rw [hprod] at hunit
      exact not_isUnit_zero hunit
  choose f hf using key
  have hinj : Function.Injective f := by
    intro i i' he
    apply hz
    rw [hf i, hf i', he]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

end

section

variable {p k : ℕ}

private lemma card_modEq_le (q m : ℕ) (hq : 0 < q) (a : ℤ) :
    #{v ∈ Ico (0 : ℤ) (q * m) | v ≡ a [ZMOD q]} ≤ m := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  calc _ ≤ #(Ico (0 : ℤ) m) := by
        refine card_le_card_of_injOn (fun v => v / q) ?_ ?_
        · intro v hv
          simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq, mem_coe] at hv ⊢
          refine ⟨Int.ediv_nonneg hv.1.1 hq'.le, ?_⟩
          rw [Int.ediv_lt_iff_lt_mul hq']
          linarith [hv.1.2]
        · intro v hv v' hv' he
          simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hv hv'
          have h1 := Int.mul_ediv_add_emod v q
          have h2 := Int.mul_ediv_add_emod v' q
          have h3 : v % q = v' % q := hv.2.trans hv'.2.symm
          simp only at he
          rw [← h1, ← h2, he, h3]
    _ = m := by simp

private lemma sum_exps (k : ℕ) : ∑ j : Fin k, (k - (j.val + 1)) = k * (k - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => k - (j + 1)) k]
  have := Finset.sum_range_reflect (fun j => j) k
  rw [← Finset.sum_range_id, ← this]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp at hj; omega

private lemma linnik (hp : p.Prime) (hk : k ≠ 0) (hkp : k < p) (I : Finset ℤ)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≡ y [ZMOD (p ^ k : ℕ)] → x = y) (w : Fin k → ℤ) :
    #{x ∈ Fintype.piFinset (fun _ : Fin k => I) |
        (∀ i i', x i ≡ x i' [ZMOD p] → i = i') ∧
        ∀ j : Fin k, ((p : ℤ) ^ (j.val + 1)) ∣ ps k x j - w j} ≤
      k.factorial * p ^ (k * (k - 1) / 2) := by
  classical
  set S := {x ∈ Fintype.piFinset (fun _ : Fin k => I) |
        (∀ i i', x i ≡ x i' [ZMOD p] → i = i') ∧
        ∀ j : Fin k, ((p : ℤ) ^ (j.val + 1)) ∣ ps k x j - w j} with hS
  have hpk : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos hp.pos k
  set Φ : (Fin k → ℤ) → (Fin k → ℤ) := fun x j => ps k x j % ((p ^ k : ℕ) : ℤ)
  set V := Fintype.piFinset (fun j : Fin k =>
    {v ∈ Ico (0 : ℤ) ((p ^ k : ℕ) : ℤ) | v ≡ w j [ZMOD ((p ^ (j.val + 1) : ℕ) : ℤ)]})
  have hmaps : ∀ x ∈ S, Φ x ∈ V := by
    intro x hx
    simp only [hS, mem_filter] at hx
    simp only [V, Fintype.mem_piFinset, mem_filter, mem_Ico]
    intro j
    refine ⟨⟨Int.emod_nonneg _ hpk.ne', Int.emod_lt_of_pos _ hpk⟩, ?_⟩
    have hdvd : ((p ^ (j.val + 1) : ℕ) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
      exact_mod_cast pow_dvd_pow p (by omega)
    have h1 : ps k x j % ((p ^ k : ℕ) : ℤ) ≡ ps k x j [ZMOD ((p ^ (j.val + 1) : ℕ) : ℤ)] :=
      Int.ModEq.of_dvd hdvd (Int.mod_modEq _ _)
    refine h1.trans ?_
    have := hx.2.2 j
    rw [Int.modEq_iff_dvd]
    push_cast
    rw [← dvd_neg]; simpa using this
  -- fibers have at most `k!` elements
  have hfib : ∀ v ∈ V, #{x ∈ S | Φ x = v} ≤ k.factorial := by
    intro v _
    rcases Finset.eq_empty_or_nonempty {x ∈ S | Φ x = v} with he | ⟨x0, hx0⟩
    · rw [he]; simp
    have hsub : {x ∈ S | Φ x = v} ⊆
        (univ : Finset (Equiv.Perm (Fin k))).image (fun π => fun i => x0 (π i)) := by
      intro x hx
      simp only [mem_filter, hS, Fintype.mem_piFinset] at hx hx0
      simp only [mem_image, mem_univ, true_and]
      have hcast : ∀ y : Fin k → ℤ, ∀ i i',
          ZMod.castHom (dvd_pow_self p hk) (ZMod p) ((y i : ℤ) : ZMod (p ^ k)) =
          ZMod.castHom (dvd_pow_self p hk) (ZMod p) ((y i' : ℤ) : ZMod (p ^ k)) →
          y i ≡ y i' [ZMOD p] := by
        intro y i i' h
        rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_intCast (dvd_pow_self p hk),
          ZMod.cast_intCast (dvd_pow_self p hk), ZMod.intCast_eq_intCast_iff] at h
        exact h
      obtain ⟨π, hπ⟩ := perm_of_psum_eq hp hk hkp (fun i => ((x i : ℤ) : ZMod (p ^ k)))
        (fun i => ((x0 i : ℤ) : ZMod (p ^ k)))
        (fun i i' h => hx0.1.2.1 i i' (hcast x0 i i' h))
        (fun i i' h => hx.1.2.1 i i' (hcast x i i' h))
        (by
          intro j hj1 hjk
          have e1 := congrFun (hx.2.trans hx0.2.symm) ⟨j - 1, by omega⟩
          simp only [Φ] at e1
          have e2 : ((ps k x ⟨j - 1, by omega⟩ : ℤ) : ZMod (p ^ k)) =
              ((ps k x0 ⟨j - 1, by omega⟩ : ℤ) : ZMod (p ^ k)) := by
            rw [ZMod.intCast_eq_intCast_iff]; exact e1
          rw [ps_apply, ps_apply] at e2
          simp only [P, Int.cast_sum, Int.cast_pow] at e2
          have hj : j - 1 + 1 = j := by omega
          simpa [hj] using e2)
      refine ⟨π, ?_⟩
      funext i
      have := hπ i
      rw [ZMod.intCast_eq_intCast_iff] at this
      exact (hI _ (hx.1.1 i) _ (hx0.1.1 (π i)) this).symm
    calc _ ≤ _ := card_le_card hsub
      _ ≤ #(univ : Finset (Equiv.Perm (Fin k))) := card_image_le
      _ = k.factorial := by simp [Fintype.card_perm]
  have hV : #V ≤ p ^ (k * (k - 1) / 2) := by
    simp only [V, Fintype.card_piFinset]
    calc _ ≤ ∏ j : Fin k, p ^ (k - (j.val + 1)) := by
          refine Finset.prod_le_prod fun j _ => ?_
          have := card_modEq_le (p ^ (j.val + 1)) (p ^ (k - (j.val + 1)))
            (pow_pos hp.pos _) (w j)
          rw [← Nat.cast_mul, ← pow_add, show j.val + 1 + (k - (j.val + 1)) = k by omega] at this
          exact_mod_cast this
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, sum_exps]
  calc #S = ∑ v ∈ V, #{x ∈ S | Φ x = v} := card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _v ∈ V, k.factorial := sum_le_sum hfib
    _ = #V * k.factorial := by simp
    _ ≤ p ^ (k * (k - 1) / 2) * k.factorial := Nat.mul_le_mul_right _ hV
    _ = _ := mul_comm _ _

end

section

variable {k Q : ℕ} [NeZero Q]

/-- The phase `e((v · α)/Q)`. -/
private noncomputable def ph (α : Fin k → ZMod Q) (v : Fin k → ℤ) : ℂ :=
  ZMod.stdAddChar (∑ j, (v j : ZMod Q) * α j)

private lemma ph_add (α : Fin k → ZMod Q) (v w : Fin k → ℤ) : ph α (v + w) = ph α v * ph α w := by
  simp only [ph, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    AddChar.map_add_eq_mul]

private lemma ph_sub (α : Fin k → ZMod Q) (v w : Fin k → ℤ) :
    ph α v * conj (ph α w) = ph α (v - w) := by
  have := MetaMathlibExt.stdAddChar_mul_star (∑ j, (v j : ZMod Q) * α j)
    (∑ j, (w j : ZMod Q) * α j)
  simp only [ph, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  exact this

private lemma norm_ph (α : Fin k → ZMod Q) (v : Fin k → ℤ) : ‖ph α v‖ = 1 := by
  simp [ph]

private lemma sum_ph (v : Fin k → ℤ) :
    ∑ α : Fin k → ZMod Q, ph α v = if (fun j => (v j : ZMod Q)) = 0 then (Q ^ k : ℂ) else 0 := by
  have := MetaMathlibExt.sum_stdAddChar_dot (N := Q) (fun j : Fin k => (v j : ZMod Q))
  simpa [ph] using this

/-- Fourier transform of a weighted finite set. -/
private noncomputable def FT {ι : Type*} (S : Finset ι) (v : ι → Fin k → ℤ)
    (α : Fin k → ZMod Q) : ℂ :=
  ∑ x ∈ S, ph α (v x)

private lemma wc_fourier {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (v : ι → Fin k → ℤ) (w : κ → Fin k → ℤ)
    (hQ : ∀ x ∈ S, ∀ y ∈ T, ∀ j, |v x j - w y j| < Q) :
    (Q ^ k : ℂ) * wc k S T v w = ∑ α : Fin k → ZMod Q, FT S v α * conj (FT T w α) := by
  have e1 : ∑ α : Fin k → ZMod Q, FT S v α * conj (FT T w α) =
      ∑ x ∈ S, ∑ y ∈ T, ∑ α : Fin k → ZMod Q, ph α (v x - w y) := by
    calc _ = ∑ α : Fin k → ZMod Q, ∑ x ∈ S, ∑ y ∈ T, ph α (v x - w y) := by
          simp only [FT, map_sum, Finset.sum_mul, Finset.mul_sum, ph_sub]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [e1]
  simp_rw [sum_ph]
  rw [wc, Finset.card_filter, Finset.sum_product, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have key : ((fun j => ((v x - w y) j : ZMod Q)) = 0) ↔ v x = w y := by
    constructor
    · intro h
      funext j
      have hj := congrFun h j
      simp only [Pi.sub_apply, Pi.zero_apply] at hj
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
      have hb := hQ x hx y hy j
      obtain ⟨m, hm⟩ := hj
      have : m = 0 := by
        rcases lt_trichotomy m 0 with h | h | h
        · have : (Q : ℤ) * m ≤ -Q := by nlinarith
          rw [← hm] at this; rw [abs_lt] at hb; linarith
        · exact h
        · have : (Q : ℤ) ≤ Q * m := by nlinarith
          rw [← hm] at this; rw [abs_lt] at hb; linarith
      rw [this, mul_zero] at hm
      linarith
    · intro h; funext j; simp [h]
  by_cases h : v x = w y
  · rw [ite_eq_left (key.2 h), ite_eq_left h]; simp
  · rw [ite_eq_right (fun h' => h (key.1 h')), ite_eq_right h]; simp

private lemma FT_product {ι κ : Type*} (S : Finset ι) (T : Finset κ) (v : ι → Fin k → ℤ)
    (w : κ → Fin k → ℤ) (α : Fin k → ZMod Q) :
    FT (S ×ˢ T) (fun q => v q.1 + w q.2) α = FT S v α * FT T w α := by
  rw [FT, FT, FT, Finset.sum_mul_sum, Finset.sum_product]
  simp only [ph_add]

private lemma ph_sum {ι : Type*} (α : Fin k → ZMod Q) (t : Finset ι) (f : ι → Fin k → ℤ) :
    ph α (∑ i ∈ t, f i) = ∏ i ∈ t, ph α (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [ph]
  | insert a t ha ih => rw [Finset.sum_insert ha, ph_add, Finset.prod_insert ha, ih]

private lemma FT_pi (s : ℕ) (A : Finset ℤ) (α : Fin k → ZMod Q) :
    FT (Fintype.piFinset fun _ : Fin s => A) (ps k) α = FT A (pv k) α ^ s := by
  have : FT A (pv k) α ^ s = ∏ _i : Fin s, ∑ a ∈ A, ph α (pv k a) := by simp [FT]
  rw [this, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ps, ph_sum]

end

section

variable {k : ℕ}

private lemma exists_Q {ι κ : Type*} (S : Finset ι) (T : Finset κ) (v : ι → Fin k → ℤ)
    (w : κ → Fin k → ℤ) : ∃ Q : ℕ, 0 < Q ∧ ∀ x ∈ S, ∀ y ∈ T, ∀ j, |v x j - w y j| < Q := by
  refine ⟨1 + ∑ x ∈ S, ∑ y ∈ T, ∑ j, (v x j - w y j).natAbs, by omega, fun x hx y hy j => ?_⟩
  have h1 : (v x j - w y j).natAbs ≤ ∑ x ∈ S, ∑ y ∈ T, ∑ j, (v x j - w y j).natAbs := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy)
    exact Finset.single_le_sum (f := fun j => (v x j - w y j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h2 : |v x j - w y j| = ((v x j - w y j).natAbs : ℤ) := Int.abs_eq_natAbs _
  have h3 : (v x j - w y j).natAbs < 1 + ∑ x ∈ S, ∑ y ∈ T, ∑ j, (v x j - w y j).natAbs := by
    omega
  rw [h2]
  exact_mod_cast h3

private lemma wc_real {Q : ℕ} [NeZero Q] {ι : Type*} [DecidableEq ι] (X : Finset ι)
    (v : ι → Fin k → ℤ)
    (hQ : ∀ x ∈ X, ∀ y ∈ X, ∀ j, |v x j - v y j| < Q) :
    (Q ^ k : ℝ) * wc k X X v v = ∑ α : Fin k → ZMod Q, ‖FT X v α‖ ^ 2 := by
  have h := wc_fourier X X v v hQ
  simp_rw [Complex.mul_conj'] at h
  exact_mod_cast h

private lemma norm_pow_sum_le {κ : Type*} (T : Finset κ) (z : κ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖∑ c ∈ T, z c‖ ^ (2 * n) ≤ (#T : ℝ) ^ (2 * n - 1) * ∑ c ∈ T, ‖z c‖ ^ (2 * n) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm, show m + 1 - 1 = m by omega]
  calc ‖∑ c ∈ T, z c‖ ^ (m + 1) ≤ (∑ c ∈ T, ‖z c‖) ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := pow_sum_le_card_mul_sum_pow (fun _ _ => norm_nonneg _) m

/-- Splitting the last block of variables into classes. -/
private lemma wc_union_le {ι κ : Type*} [DecidableEq ι] (W : Finset ι)
    (v : ι → Fin k → ℤ) (T : Finset κ) (A : κ → Finset ℤ)
    (hdisj : (T : Set κ).PairwiseDisjoint A) {n : ℕ} (hn : 1 ≤ n) :
    (wc k (W ×ˢ Fintype.piFinset (fun _ : Fin n => T.biUnion A))
        (W ×ˢ Fintype.piFinset (fun _ : Fin n => T.biUnion A))
        (fun q => v q.1 + ps k q.2) (fun q => v q.1 + ps k q.2) : ℝ) ≤
      (#T : ℝ) ^ (2 * n - 1) * ∑ c ∈ T, (wc k (W ×ˢ Fintype.piFinset (fun _ : Fin n => A c))
        (W ×ˢ Fintype.piFinset (fun _ : Fin n => A c))
        (fun q => v q.1 + ps k q.2) (fun q => v q.1 + ps k q.2) : ℝ) := by
  classical
  set X := W ×ˢ Fintype.piFinset (fun _ : Fin n => T.biUnion A)
  obtain ⟨Q, hQ0, hQ⟩ := exists_Q X X (fun q => v q.1 + ps k q.2) (fun q => v q.1 + ps k q.2)
  have : NeZero Q := ⟨hQ0.ne'⟩
  have hsub : ∀ c ∈ T, W ×ˢ Fintype.piFinset (fun _ : Fin n => A c) ⊆ X := by
    intro c hc
    exact Finset.product_subset_product (subset_refl _)
      (Fintype.piFinset_subset _ _ fun _ => Finset.subset_biUnion_of_mem A hc)
  have hQpos : (0 : ℝ) < (Q : ℝ) ^ k := by positivity
  have hX := wc_real X _ hQ
  have hc : ∀ c ∈ T, (Q ^ k : ℝ) * wc k (W ×ˢ Fintype.piFinset (fun _ : Fin n => A c))
        (W ×ˢ Fintype.piFinset (fun _ : Fin n => A c))
        (fun q => v q.1 + ps k q.2) (fun q => v q.1 + ps k q.2) =
      ∑ α : Fin k → ZMod Q, ‖FT W v α‖ ^ 2 * ‖FT (A c) (pv k) α‖ ^ (2 * n) := by
    intro c hc
    rw [wc_real _ _ (fun x hx y hy j => hQ x (hsub c hc hx) y (hsub c hc hy) j)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [FT_product, FT_pi, norm_mul, norm_pow]; ring
  have hFT : ∀ α : Fin k → ZMod Q, FT (T.biUnion A) (pv k) α = ∑ c ∈ T, FT (A c) (pv k) α := by
    intro α; simp only [FT]; exact Finset.sum_biUnion hdisj
  refine le_of_mul_le_mul_left ?_ hQpos
  calc (Q ^ k : ℝ) * _ = ∑ α : Fin k → ZMod Q, ‖FT X _ α‖ ^ 2 := hX
    _ = ∑ α : Fin k → ZMod Q, ‖FT W v α‖ ^ 2 * ‖∑ c ∈ T, FT (A c) (pv k) α‖ ^ (2 * n) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [FT_product, FT_pi, hFT, norm_mul, norm_pow]; ring
    _ ≤ ∑ α : Fin k → ZMod Q, ‖FT W v α‖ ^ 2 *
          ((#T : ℝ) ^ (2 * n - 1) * ∑ c ∈ T, ‖FT (A c) (pv k) α‖ ^ (2 * n)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        exact mul_le_mul_of_nonneg_left (norm_pow_sum_le _ _ hn) (by positivity)
    _ = (#T : ℝ) ^ (2 * n - 1) * ∑ c ∈ T, ∑ α : Fin k → ZMod Q,
          ‖FT W v α‖ ^ 2 * ‖FT (A c) (pv k) α‖ ^ (2 * n) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ => by ring
    _ = (#T : ℝ) ^ (2 * n - 1) * ∑ c ∈ T, (Q ^ k : ℝ) * wc k
          (W ×ˢ Fintype.piFinset (fun _ : Fin n => A c))
          (W ×ˢ Fintype.piFinset (fun _ : Fin n => A c))
          (fun q => v q.1 + ps k q.2) (fun q => v q.1 + ps k q.2) := by
        congr 1
        exact Finset.sum_congr rfl fun c hc' => (hc c hc').symm
    _ = _ := by rw [← Finset.mul_sum]; ring

end

section

variable {k : ℕ}

private lemma wc_mono {ι : Type*} [DecidableEq ι] {S S' : Finset ι} (v : ι → Fin k → ℤ)
    (h : S ⊆ S') :
    wc k S S v v ≤ wc k S' S' v v :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product h h))

private lemma fib_biUnion_le {ι τ : Type*} [DecidableEq ι] (T : Finset τ)
    (S : τ → Finset ι) (v : ι → Fin k → ℤ) (c : Fin k → ℤ) :
    fib (T.biUnion S) v c ≤ ∑ t ∈ T, fib (S t) v c := by
  classical
  unfold fib
  rw [Finset.filter_biUnion]
  exact Finset.card_biUnion_le

private lemma wc_biUnion_le {ι τ : Type*} [DecidableEq ι] (T : Finset τ)
    (S : τ → Finset ι) (v : ι → Fin k → ℤ) :
    wc k (T.biUnion S) (T.biUnion S) v v ≤ #T * ∑ t ∈ T, wc k (S t) (S t) v v := by
  classical
  set U := (T.biUnion S).image v
  have hU : ∀ x ∈ T.biUnion S, v x ∈ U := fun x hx => mem_image_of_mem v hx
  have hU' : ∀ t ∈ T, ∀ x ∈ S t, v x ∈ U := fun t ht x hx =>
    hU x (Finset.mem_biUnion.2 ⟨t, ht, hx⟩)
  rw [wc_eq_sum _ _ _ _ U hU]
  have hst : ∀ t ∈ T, wc k (S t) (S t) v v = ∑ c ∈ U, fib (S t) v c * fib (S t) v c :=
    fun t ht => wc_eq_sum _ _ _ _ U (hU' t ht)
  rw [Finset.sum_congr rfl hst, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 := fib_biUnion_le T S v c
  calc fib (T.biUnion S) v c * fib (T.biUnion S) v c ≤
        (∑ t ∈ T, fib (S t) v c) * (∑ t ∈ T, fib (S t) v c) := Nat.mul_le_mul h1 h1
    _ ≤ #T * ∑ t ∈ T, fib (S t) v c * fib (S t) v c := by
        have := sq_sum_le_card_mul_sum_sq (s := T) (f := fun t => fib (S t) v c)
        simpa [sq] using this

private lemma ps_comp_perm {n : ℕ} (x : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    ps k (fun i => x (π i)) = ps k x := by
  unfold ps
  exact Equiv.sum_comp π (fun i => pv k (x i))

/-- The image of a set of tuples under a permutation of coordinates has the same count. -/
private lemma wc_comp_perm {n : ℕ} (S : Finset (Fin n → ℤ)) (π : Equiv.Perm (Fin n)) :
    wc k (S.image fun x i => x (π i)) (S.image fun x i => x (π i)) (ps k) (ps k) =
      wc k S S (ps k) (ps k) := by
  have hinj : Function.Injective (fun (x : Fin n → ℤ) (i : Fin n) => x (π i)) := by
    intro x y h
    funext i
    have := congrFun h (π.symm i)
    simpa using this
  unfold wc
  symm
  refine Finset.card_nbij' (fun q => (fun i => q.1 (π i), fun i => q.2 (π i)))
    (fun q => (fun i => q.1 (π.symm i), fun i => q.2 (π.symm i))) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, mem_image] at hq ⊢
    exact ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, by rw [ps_comp_perm, ps_comp_perm]; exact hq.2⟩
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, mem_image] at hq ⊢
    obtain ⟨⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, he⟩ := hq
    rw [← hae, ← hbe] at he ⊢
    refine ⟨⟨by simpa using ha, by simpa using hb⟩, ?_⟩
    rw [ps_comp_perm, ps_comp_perm] at he
    simpa [ps_comp_perm] using he
  · intro q _; simp
  · intro q _; simp

private lemma ps_append {m n : ℕ} (a : Fin m → ℤ) (b : Fin n → ℤ) :
    ps k (Fin.append a b) = ps k a + ps k b := by
  unfold ps
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

private lemma ps_sumElim {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℤ) (b : κ → ℤ) (c : ℤ) :
    ps k (fun i => Sum.elim a b i + c) = ps k (fun i => a i + c) + ps k (fun i => b i + c) := by
  unfold ps
  rw [Fintype.sum_sum_type]
  simp

end

section

variable {k p : ℕ}

/-- Distinct residues mod `p`. -/
private def DR (p : ℕ) {k : ℕ} (x : Fin k → ℤ) : Prop := ∀ i i', x i ≡ x i' [ZMOD p] → i = i'

private instance (p : ℕ) {k : ℕ} (x : Fin k → ℤ) : Decidable (DR p x) := by
  unfold DR; infer_instance

/-- Residue classes in `[1, P]`. -/
private def cls (p P : ℕ) (c : ℤ) : Finset ℤ := (Icc (1 : ℤ) P).filter (· ≡ c [ZMOD p])

private lemma cong_of_exists (s : ℕ) (P : ℕ) (c : ℤ) (x' y' : Fin k → ℤ) (x'' y'' : Fin s → ℤ)
    (hx : ∀ i, x'' i ∈ cls p P c) (hy : ∀ i, y'' i ∈ cls p P c)
    (h : ps k x' + ps k x'' = ps k y' + ps k y'') :
    ∀ j : Fin k, ((p : ℤ) ^ (j.val + 1)) ∣
      ps k (fun i => x' i + -c) j - ps k (fun i => y' i + -c) j := by
  have h1 : ps k (Sum.elim x' x'') = ps k (Sum.elim y' y'') := by
    unfold ps at h ⊢
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simpa using h
  have h2 := ps_add_eq (k := k) _ _ rfl h1 (-c)
  rw [ps_sumElim, ps_sumElim] at h2
  have hdiv : ∀ z : Fin s → ℤ, (∀ i, z i ∈ cls p P c) →
      ∀ j : Fin k, ((p : ℤ) ^ (j.val + 1)) ∣ ps k (fun i => z i + -c) j := by
    intro z hz j
    rw [ps_apply]
    refine Finset.dvd_sum fun i _ => pow_dvd_pow_of_dvd ?_ _
    have := (hz i)
    simp only [cls, mem_filter] at this
    have h3 := this.2.symm.dvd
    simpa [sub_eq_add_neg] using h3
  intro j
  have e := congrFun h2 j
  simp only [Pi.add_apply] at e
  have : ps k (fun i => x' i + -c) j - ps k (fun i => y' i + -c) j =
      ps k (fun i => y'' i + -c) j - ps k (fun i => x'' i + -c) j := by linarith
  rw [this]
  exact dvd_sub (hdiv y'' hy j) (hdiv x'' hx j)

end

section

variable {k p : ℕ}

private lemma linnik_shift (hp : p.Prime) (hk : k ≠ 0) (hkp : k < p) (P : ℕ) (hP : P ≤ p ^ k)
    (c : ℤ)
    (w : Fin k → ℤ) :
    #{x' ∈ (Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) |
        ∀ j : Fin k, ((p : ℤ) ^ (j.val + 1)) ∣ ps k (fun i => x' i + -c) j - w j} ≤
      k.factorial * p ^ (k * (k - 1) / 2) := by
  refine le_trans ?_ (linnik hp hk hkp ((Icc (1 : ℤ) P).image (· + -c)) ?_ w)
  · refine card_le_card_of_injOn (fun x' i => x' i + -c) ?_ ?_
    · intro x' hx'
      simp only [coe_filter, mem_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq,
        DR] at hx' ⊢
      refine ⟨fun i => mem_image_of_mem _ (hx'.1.1 i), fun i i' h => hx'.1.2 i i' ?_, hx'.2⟩
      exact Int.ModEq.add_right_cancel' _ h
    · intro x _ y _ h
      funext i
      have := congrFun h i
      simpa using this
  · intro x hx y hy hxy
    simp only [mem_image, mem_Icc] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hd := hxy.symm.dvd
    have hlt : |a + -c - (b + -c)| < ((p ^ k : ℕ) : ℤ) := by
      have : (P : ℤ) ≤ ((p ^ k : ℕ) : ℤ) := by exact_mod_cast hP
      rw [abs_lt]; constructor <;> linarith
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    linarith

private lemma class_bound (hp : p.Prime) (hk : k ≠ 0) (hkp : k < p) (P s : ℕ) (hP : P ≤ p ^ k)
    (c : ℤ) :
    wc k ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) ×ˢ
        Fintype.piFinset (fun _ : Fin s => cls p P c))
      ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) ×ˢ
        Fintype.piFinset (fun _ : Fin s => cls p P c))
      (fun q => ps k q.1 + ps k q.2) (fun q => ps k q.1 + ps k q.2) ≤
    P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * JJ k s (cls p P c) := by
  classical
  set G' := (Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p)
  set Y := Fintype.piFinset (fun _ : Fin s => cls p P c)
  set N : (Fin k → ℤ) → (Fin k → ℤ) → ℕ := fun x' y' =>
    #{q ∈ Y ×ˢ Y | ps k x' + ps k q.1 = ps k y' + ps k q.2}
  set Cg : (Fin k → ℤ) → (Fin k → ℤ) → Prop := fun x' y' =>
    ∀ j : Fin k, ((p : ℤ) ^ (j.val + 1)) ∣
      ps k (fun i => x' i + -c) j - ps k (fun i => y' i + -c) j
  have h1 : wc k (G' ×ˢ Y) (G' ×ˢ Y) (fun q => ps k q.1 + ps k q.2)
      (fun q => ps k q.1 + ps k q.2) = ∑ x' ∈ G', ∑ y' ∈ G', N x' y' := by
    unfold wc
    simp only [N, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
  have h2 : ∀ x' y', N x' y' ≤ JJ k s (cls p P c) := by
    intro x' y'
    refine le_trans (le_of_eq ?_) (wc_add_le Y (ps k) (ps k y' - ps k x'))
    simp only [N, wc]
    refine congrArg _ (Finset.filter_congr fun q _ => ?_)
    constructor
    · intro h; funext j; have := congrFun h j; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
    · intro h; funext j; have := congrFun h j; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
  have h3 : ∀ x' y', N x' y' ≠ 0 → Cg x' y' := by
    intro x' y' hN
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hN)
    simp only [mem_filter, mem_product, Y, Fintype.mem_piFinset] at hq
    exact cong_of_exists s P c x' y' q.1 q.2 hq.1.1 hq.1.2 hq.2
  have h4 : ∀ x' y', N x' y' ≤ if Cg x' y' then JJ k s (cls p P c) else 0 := by
    intro x' y'
    by_cases hc : Cg x' y'
    · rw [ite_eq_left hc]; exact h2 x' y'
    · rw [ite_eq_right hc]
      by_contra hne
      exact hc (h3 x' y' (by omega))
  have hG : #G' ≤ P ^ k := by
    calc #G' ≤ #(Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)) := card_filter_le _ _
      _ = P ^ k := by simp
  rw [h1]
  calc ∑ x' ∈ G', ∑ y' ∈ G', N x' y'
      ≤ ∑ x' ∈ G', ∑ y' ∈ G', (if Cg x' y' then JJ k s (cls p P c) else 0) :=
        Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ => h4 x' y'
    _ = ∑ y' ∈ G', #{x' ∈ G' | Cg x' y'} * JJ k s (cls p P c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ y' ∈ G', (k.factorial * p ^ (k * (k - 1) / 2)) * JJ k s (cls p P c) := by
        refine Finset.sum_le_sum fun y' _ => Nat.mul_le_mul_right _ ?_
        exact linnik_shift hp hk hkp P hP c _
    _ = #G' * ((k.factorial * p ^ (k * (k - 1) / 2)) * JJ k s (cls p P c)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ P ^ k * ((k.factorial * p ^ (k * (k - 1) / 2)) * JJ k s (cls p P c)) :=
        Nat.mul_le_mul_right _ hG
    _ = _ := by ring

end

section

variable {k p : ℕ}

private lemma cls_disj (hp : 0 < p) (T : Finset ℤ) (hT : ∀ c ∈ T, 0 ≤ c ∧ c < p) (P : ℕ) :
    (T : Set ℤ).PairwiseDisjoint (cls p P) := by
  intro c hc c' hc' hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [cls, mem_filter] at hx hx'
  apply hne
  have h := hx.2.symm.trans hx'.2
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have e1 := hT c hc
  have e2 := hT c' hc'
  rw [Int.ModEq, Int.emod_eq_of_lt e1.1 e1.2, Int.emod_eq_of_lt e2.1 e2.2] at h
  exact h

private lemma Icc_eq_biUnion (hp : 0 < p) (P : ℕ) :
    Icc (1 : ℤ) P = (Ico (0 : ℤ) p).biUnion (cls p P) := by
  ext x
  simp only [mem_biUnion, cls, mem_filter, mem_Ico]
  constructor
  · intro hx
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    exact ⟨x % p, ⟨Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩, hx,
      Int.mod_modEq _ _ |>.symm⟩
  · rintro ⟨c, _, hx, _⟩; exact hx

private lemma JJ_cls_le (hp : 0 < p) (n P : ℕ) (c : ℤ) (hc : 0 ≤ c ∧ c < p) :
    JJ k n (cls p P c) ≤ JJ k n (Icc 1 ((P / p + 1 : ℕ) : ℤ)) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hsub : cls p P c ⊆ ((Icc (0 : ℤ) ((P / p : ℕ) : ℤ)).image ((p : ℤ) * ·)).image (· + c) := by
    intro x hx
    simp only [cls, mem_filter, mem_Icc] at hx
    simp only [mem_image, mem_Icc]
    have hxc : x % p = c := by
      have := hx.2; rw [Int.ModEq, Int.emod_eq_of_lt hc.1 hc.2] at this; exact this
    refine ⟨p * (x / p), ⟨x / p, ⟨Int.ediv_nonneg (by linarith) hp'.le, ?_⟩, rfl⟩, ?_⟩
    · have : x / p ≤ (P : ℤ) / p := Int.ediv_le_ediv hp' hx.1.2
      calc x / p ≤ (P : ℤ) / p := this
        _ = ((P / p : ℕ) : ℤ) := by push_cast; rfl
    · have := Int.mul_ediv_add_emod x p
      rw [hxc] at this; linarith
  calc JJ k n (cls p P c) ≤ _ := JJ_mono k n hsub
    _ = JJ k n (Icc (0 : ℤ) ((P / p : ℕ) : ℤ)) := by
        rw [JJ_image_add, JJ_image_mul k n _ (by exact_mod_cast hp.ne')]
    _ = _ := by
        have := JJ_Icc k n 0 (P / p + 1)
        simp only [zero_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
        exact this

private lemma JJ_eq_wc_unit (n : ℕ) (A : Finset ℤ) :
    JJ k n A = wc k ({()} ×ˢ Fintype.piFinset (fun _ : Fin n => A))
      ({()} ×ˢ Fintype.piFinset (fun _ : Fin n => A))
      (fun q => (fun _ : Unit => (0 : Fin k → ℤ)) q.1 + ps k q.2)
      (fun q => (fun _ : Unit => (0 : Fin k → ℤ)) q.1 + ps k q.2) := by
  unfold JJ wc
  refine Finset.card_nbij' (fun q => (((), q.1), ((), q.2))) (fun q => (q.1.2, q.2.2))
    ?_ ?_ ?_ ?_
  · intro q hq; simpa using hq
  · intro q hq
    simp only [mem_coe, mem_filter, mem_product, mem_singleton, Fintype.mem_piFinset] at hq ⊢
    exact ⟨⟨hq.1.1.2, hq.1.2.2⟩, by simpa using hq.2⟩
  · intro q _; rfl
  · intro q _; rfl

private lemma JJ_union_le {κ : Type*} (T : Finset κ) (A : κ → Finset ℤ)
    (hdisj : (T : Set κ).PairwiseDisjoint A) {n : ℕ} (hn : 1 ≤ n) :
    (JJ k n (T.biUnion A) : ℝ) ≤ (#T : ℝ) ^ (2 * n - 1) * ∑ c ∈ T, (JJ k n (A c) : ℝ) := by
  classical
  have h := wc_union_le (k := k) {()} (fun _ => 0) T A hdisj hn
  rw [← JJ_eq_wc_unit] at h
  have e : ∀ c ∈ T, (wc k ({()} ×ˢ Fintype.piFinset (fun _ : Fin n => A c))
      ({()} ×ˢ Fintype.piFinset (fun _ : Fin n => A c))
      (fun q => (fun _ : Unit => (0 : Fin k → ℤ)) q.1 + ps k q.2)
      (fun q => (fun _ : Unit => (0 : Fin k → ℤ)) q.1 + ps k q.2) : ℝ) = JJ k n (A c) := by
    intro c _; rw [← JJ_eq_wc_unit]
  rw [Finset.sum_congr rfl e] at h
  exact h

end

section

variable {k p : ℕ}

/-- Some `k` coordinates have distinct residues mod `p`. -/
private def Good (p k : ℕ) {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∃ ι : Fin k → Fin n, Function.Injective ι ∧ DR p (fun i => x (ι i))

private noncomputable instance (p k n : ℕ) : DecidablePred (@Good p k n) := fun _ => Classical.dec _

private lemma good_of_card {n : ℕ} (x : Fin n → ℤ) (h : k ≤ #(univ.image fun i => x i % p)) :
    Good p k x := by
  classical
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq h
  set e : Fin k ≃ R := (R.equivFin.trans (finCongr hRc)).symm
  have hpre : ∀ j : Fin k, ∃ i, x i % p = (e j : ℤ) := by
    intro j
    have := hR (e j).2
    simp only [mem_image, mem_univ, true_and] at this
    exact this
  choose ι hι using hpre
  have hDR : DR p (fun i => x (ι i)) := by
    intro j j' h
    have h' : x (ι j) % p = x (ι j') % p := h
    rw [hι, hι] at h'
    exact e.injective (Subtype.ext h')
  refine ⟨ι, fun j j' h => hDR j j' (by simp only [h]; rfl), hDR⟩

private lemma exists_perm_castAdd {m : ℕ} (ι : Fin k → Fin (k + m)) (hι : Function.Injective ι) :
    ∃ π : Equiv.Perm (Fin (k + m)), ∀ i, π (Fin.castAdd m i) = ι i := by
  classical
  set e1 := Equiv.ofInjective (Fin.castAdd m : Fin k → Fin (k + m)) (Fin.castAdd_injective k m)
  set e2 := Equiv.ofInjective ι hι
  set e := e1.symm.trans e2
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
  simp only [e, Equiv.trans_apply]
  have : e1.symm ⟨Fin.castAdd m i, ⟨i, rfl⟩⟩ = i := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [this]; rfl

/-- The set `G₀` of tuples whose first `k` coordinates have distinct residues. -/
private def G0 (p k P s : ℕ) : Finset (Fin (k + s) → ℤ) :=
  (Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter
    (fun z => DR p (fun i => z (Fin.castAdd s i)))

private lemma good_sub (P s : ℕ) :
    (Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter (Good p k) ⊆
      (univ : Finset (Equiv.Perm (Fin (k + s)))).biUnion
        (fun π => (G0 p k P s).image (fun z i => z (π.symm i))) := by
  classical
  intro x hx
  simp only [mem_filter, Fintype.mem_piFinset] at hx
  obtain ⟨ι, hι, hd⟩ := hx.2
  obtain ⟨π, hπ⟩ := exists_perm_castAdd ι hι
  simp only [mem_biUnion, mem_univ, true_and, mem_image]
  refine ⟨π, fun i => x (π i), ?_, by simp⟩
  simp only [G0, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => hx.1 _, ?_⟩
  intro i i' h
  apply hd i i'
  simpa [hπ] using h

private lemma wc_good (P s : ℕ) :
    wc k ((Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter (Good p k))
      ((Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter (Good p k))
      (ps k) (ps k) ≤ (k + s).factorial * ((k + s).factorial * wc k (G0 p k P s) (G0 p k P s)
        (ps k) (ps k)) := by
  classical
  refine le_trans (wc_mono _ (good_sub P s)) ?_
  refine le_trans (wc_biUnion_le _ _ _) ?_
  simp only [card_univ, Fintype.card_perm, Fintype.card_fin]
  refine Nat.mul_le_mul_left _ (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun π _ => wc_comp_perm (G0 p k P s) π.symm]
  simp [Fintype.card_perm]

private lemma wc_G0 (P s : ℕ) :
    wc k (G0 p k P s) (G0 p k P s) (ps k) (ps k) =
      wc k ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) ×ˢ
          Fintype.piFinset (fun _ : Fin s => Icc (1 : ℤ) P))
        ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) ×ˢ
          Fintype.piFinset (fun _ : Fin s => Icc (1 : ℤ) P))
        (fun q => ps k q.1 + ps k q.2) (fun q => ps k q.1 + ps k q.2) := by
  have hps : ∀ z : Fin (k + s) → ℤ, ps k z =
      ps k (fun i => z (Fin.castAdd s i)) + ps k (fun i => z (Fin.natAdd k i)) := by
    intro z
    rw [← ps_append]
    congr 1
    exact (Fin.append_castAdd_natAdd).symm
  unfold wc
  refine Finset.card_nbij'
    (fun q => ((fun i => q.1 (Fin.castAdd s i), fun i => q.1 (Fin.natAdd k i)),
      (fun i => q.2 (Fin.castAdd s i), fun i => q.2 (Fin.natAdd k i))))
    (fun q => (Fin.append q.1.1 q.1.2, Fin.append q.2.1 q.2.2)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [G0, mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at hq ⊢
    refine ⟨⟨⟨⟨fun i => hq.1.1.1 _, hq.1.1.2⟩, fun i => hq.1.1.1 _⟩,
      ⟨⟨fun i => hq.1.2.1 _, hq.1.2.2⟩, fun i => hq.1.2.1 _⟩⟩, ?_⟩
    rw [← hps, ← hps]; exact hq.2
  · intro q hq
    simp only [G0, mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at hq ⊢
    refine ⟨⟨⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩⟩, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact hq.1.1.1.1 j
      · rw [Fin.append_right]; exact hq.1.1.2 j
    · intro i i' h; apply hq.1.1.1.2 i i'; simpa [Fin.append_left] using h
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact hq.1.2.1.1 j
      · rw [Fin.append_right]; exact hq.1.2.2 j
    · intro i i' h; apply hq.1.2.1.2 i i'; simpa [Fin.append_left] using h
    · rw [ps_append, ps_append]; exact hq.2
  · intro q _
    simp only [Fin.append_castAdd_natAdd]
  · intro q _
    ext i <;> simp [Fin.append_left, Fin.append_right]

end

section

variable {k p : ℕ}

private lemma bad_sub (hp : 0 < p) (hk : 1 ≤ k) (P n : ℕ) (hn : 1 ≤ n) :
    (Fintype.piFinset (fun _ : Fin n => Icc (1 : ℤ) P)).filter (fun x => ¬ Good p k x) ⊆
      (Fintype.piFinset (fun _ : Fin (k - 1) => Ico (0 : ℤ) p)).biUnion
        (fun τ => Fintype.piFinset (fun _ : Fin n => (univ.image τ).biUnion (cls p P))) := by
  classical
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  intro x hx
  simp only [mem_filter, Fintype.mem_piFinset] at hx
  set R := univ.image fun i => x i % p
  have hR : #R ≤ k - 1 := by
    by_contra h
    exact hx.2 (good_of_card x (show k ≤ #R by omega))
  have hRsub : ∀ r ∈ R, 0 ≤ r ∧ r < p := by
    intro r hr
    simp only [R, mem_image, mem_univ, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    exact ⟨Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩
  have hne : R.Nonempty := ⟨x ⟨0, hn⟩ % p, by simp [R]⟩
  obtain ⟨r0, hr0⟩ := hne
  set τ : Fin (k - 1) → ℤ := fun j =>
    if h : j.val < #R then ((R.equivFin.symm ⟨j.val, h⟩ : R) : ℤ) else r0
  have hτR : ∀ j, τ j ∈ R := by
    intro j
    simp only [τ]
    split_ifs with h
    · exact (R.equivFin.symm ⟨j.val, h⟩).2
    · exact hr0
  have hRτ : R ⊆ univ.image τ := by
    intro r hr
    simp only [mem_image, mem_univ, true_and]
    set j0 := R.equivFin ⟨r, hr⟩
    refine ⟨⟨j0.val, by have := j0.2; omega⟩, ?_⟩
    change (if h : j0.val < #R then ((R.equivFin.symm ⟨j0.val, h⟩ : R) : ℤ) else r0) = r
    rw [dite_eq_left j0.2]
    simp only [Fin.eta, j0, Equiv.symm_apply_apply]
  simp only [mem_biUnion, Fintype.mem_piFinset, mem_Ico]
  refine ⟨τ, fun j => hRsub _ (hτR j), fun i => ?_⟩
  refine ⟨x i % p, hRτ (by simp [R]), ?_⟩
  simp only [cls, mem_filter]
  exact ⟨hx.1 i, Int.mod_modEq _ _ |>.symm⟩

private lemma wc_bad (hp : 0 < p) (hk : 1 ≤ k) (P n : ℕ) (hn : 1 ≤ n) :
    (wc k ((Fintype.piFinset (fun _ : Fin n => Icc (1 : ℤ) P)).filter (fun x => ¬ Good p k x))
      ((Fintype.piFinset (fun _ : Fin n => Icc (1 : ℤ) P)).filter (fun x => ¬ Good p k x))
      (ps k) (ps k) : ℝ) ≤
    (p : ℝ) ^ (k - 1) * ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ (2 * n) *
      JJ k n (Icc 1 ((P / p + 1 : ℕ) : ℤ))) := by
  classical
  set V := Fintype.piFinset (fun _ : Fin (k - 1) => Ico (0 : ℤ) p)
  have h1 := wc_mono (ps k) (bad_sub (k := k) hp hk P n hn)
  have h2 := wc_biUnion_le V
    (fun τ => Fintype.piFinset (fun _ : Fin n => (univ.image τ).biUnion (cls p P))) (ps k)
  have hV : #V = p ^ (k - 1) := by simp [V]
  have h3 : ∀ τ ∈ V, (wc k (Fintype.piFinset (fun _ : Fin n => (univ.image τ).biUnion (cls p P)))
      (Fintype.piFinset (fun _ : Fin n => (univ.image τ).biUnion (cls p P))) (ps k) (ps k) : ℝ) ≤
      ((k - 1 : ℕ) : ℝ) ^ (2 * n) * JJ k n (Icc 1 ((P / p + 1 : ℕ) : ℤ)) := by
    intro τ hτ
    have hT : ∀ c ∈ univ.image τ, 0 ≤ c ∧ c < p := by
      intro c hc
      simp only [mem_image, mem_univ, true_and] at hc
      obtain ⟨j, rfl⟩ := hc
      simp only [V, Fintype.mem_piFinset, mem_Ico] at hτ
      exact hτ j
    have hu := JJ_union_le (k := k) (univ.image τ) (cls p P) (cls_disj hp _ hT P) hn
    have hcard : #(univ.image τ) ≤ k - 1 := by
      calc #(univ.image τ) ≤ #(univ : Finset (Fin (k - 1))) := card_image_le
        _ = k - 1 := by simp
    have hsum : ∑ c ∈ univ.image τ, (JJ k n (cls p P c) : ℝ) ≤
        #(univ.image τ) * (JJ k n (Icc 1 ((P / p + 1 : ℕ) : ℤ)) : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun c hc => by exact_mod_cast JJ_cls_le hp n P c (hT c hc)
    calc (wc k _ _ (ps k) (ps k) : ℝ) = JJ k n ((univ.image τ).biUnion (cls p P)) := rfl
      _ ≤ _ := hu
      _ ≤ (#(univ.image τ) : ℝ) ^ (2 * n - 1) *
            (#(univ.image τ) * (JJ k n (Icc 1 ((P / p + 1 : ℕ) : ℤ)) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (#(univ.image τ) : ℝ) ^ (2 * n) * (JJ k n (Icc 1 ((P / p + 1 : ℕ) : ℤ)) : ℝ) := by
          rw [← mul_assoc, ← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard) _) (Nat.cast_nonneg _)
  calc (wc k _ _ (ps k) (ps k) : ℝ) ≤ (wc k (V.biUnion _) (V.biUnion _) (ps k) (ps k) : ℝ) := by
        exact_mod_cast h1
    _ ≤ (#V : ℝ) * ∑ τ ∈ V, (wc k (Fintype.piFinset (fun _ : Fin n =>
          (univ.image τ).biUnion (cls p P)))
          (Fintype.piFinset (fun _ : Fin n => (univ.image τ).biUnion (cls p P)))
          (ps k) (ps k) : ℝ) := by
        exact_mod_cast h2
    _ ≤ (#V : ℝ) * ∑ τ ∈ V, ((k - 1 : ℕ) : ℝ) ^ (2 * n) * JJ k n (Icc 1 ((P / p + 1 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hV]; push_cast; ring

end

section

variable {k p : ℕ}

private lemma wc_split {ι : Type*} [DecidableEq ι] (S : Finset ι) (q : ι → Prop) [DecidablePred q]
    (v : ι → Fin k → ℤ) :
    wc k S S v v ≤ 2 * (wc k (S.filter q) (S.filter q) v v +
      wc k (S.filter fun x => ¬ q x) (S.filter fun x => ¬ q x) v v) := by
  have h := wc_biUnion_le (univ : Finset Bool)
    (fun b => if b then S.filter q else S.filter fun x => ¬ q x) v
  have hU : (univ : Finset Bool).biUnion
      (fun b => if b then S.filter q else S.filter fun x => ¬ q x) = S := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨b, hb⟩; cases b <;> simp_all
    · intro hx
      by_cases hq : q x
      · exact ⟨true, by simp [hx, hq]⟩
      · exact ⟨false, by simp [hx, hq]⟩
  rw [hU] at h
  simpa [add_comm] using h

private lemma J00_bound (hp : p.Prime) (hk : k ≠ 0) (hkp : k < p) (P s : ℕ) (hs : 1 ≤ s)
    (hP : P ≤ p ^ k) :
    (wc k ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) ×ˢ
          Fintype.piFinset (fun _ : Fin s => Icc (1 : ℤ) P))
        ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) ×ˢ
          Fintype.piFinset (fun _ : Fin s => Icc (1 : ℤ) P))
        (fun q => ps k q.1 + ps k q.2) (fun q => ps k q.1 + ps k q.2) : ℝ) ≤
      (p : ℝ) ^ (2 * s) * ((P : ℝ) ^ k * (k.factorial * (p : ℝ) ^ (k * (k - 1) / 2)) *
        JJ k s (Icc 1 ((P / p + 1 : ℕ) : ℤ))) := by
  classical
  have hp0 := hp.pos
  have hT : ∀ c ∈ Ico (0 : ℤ) p, 0 ≤ c ∧ c < p := fun c hc => by simpa using hc
  rw [Icc_eq_biUnion hp0 P]
  have h := wc_union_le (k := k)
    ((Fintype.piFinset (fun _ : Fin k => (Ico (0 : ℤ) p).biUnion (cls p P))).filter (DR p))
    (ps k) (Ico (0 : ℤ) p) (cls p P) (cls_disj hp0 _ hT P) hs
  refine h.trans ?_
  rw [← Icc_eq_biUnion hp0 P]
  have hc : ∀ c ∈ Ico (0 : ℤ) p, (wc k ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter
        (DR p) ×ˢ Fintype.piFinset (fun _ : Fin s => cls p P c))
      ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) ×ˢ
        Fintype.piFinset (fun _ : Fin s => cls p P c))
      (fun q => ps k q.1 + ps k q.2) (fun q => ps k q.1 + ps k q.2) : ℝ) ≤
      (P : ℝ) ^ k * (k.factorial * (p : ℝ) ^ (k * (k - 1) / 2)) *
        JJ k s (Icc 1 ((P / p + 1 : ℕ) : ℤ)) := by
    intro c hc'
    have h1 := class_bound hp hk hkp P s hP c
    have h2 := JJ_cls_le (k := k) hp0 s P c (hT c hc')
    calc _ ≤ ((P ^ k * (k.factorial * p ^ (k * (k - 1) / 2)) * JJ k s (cls p P c) : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := by push_cast; gcongr; exact_mod_cast h2
  calc (#(Ico (0 : ℤ) p) : ℝ) ^ (2 * s - 1) * ∑ c ∈ Ico (0 : ℤ) p, _
      ≤ (#(Ico (0 : ℤ) p) : ℝ) ^ (2 * s - 1) * ∑ c ∈ Ico (0 : ℤ) p,
          (P : ℝ) ^ k * (k.factorial * (p : ℝ) ^ (k * (k - 1) / 2)) *
            JJ k s (Icc 1 ((P / p + 1 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hc) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico, sub_zero, Int.toNat_natCast,
          ← mul_assoc, ← pow_succ, show 2 * s - 1 + 1 = 2 * s by omega]

private lemma recursion (hp : p.Prime) (hk : 2 ≤ k) (hkp : k < p) (P s : ℕ) (hs : 1 ≤ s)
    (hP : P ≤ p ^ k) :
    (JJ k (k + s) (Icc 1 (P : ℤ)) : ℝ) ≤
      2 * (((k + s).factorial : ℝ) ^ 2 * ((p : ℝ) ^ (2 * s) * ((P : ℝ) ^ k *
        (k.factorial * (p : ℝ) ^ (k * (k - 1) / 2)) * JJ k s (Icc 1 ((P / p + 1 : ℕ) : ℤ))))) +
      2 * ((p : ℝ) ^ (k - 1) * ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ (2 * (k + s)) *
        JJ k (k + s) (Icc 1 ((P / p + 1 : ℕ) : ℤ)))) := by
  classical
  have h1 := wc_split (Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)) (Good p k) (ps k)
  have h2 := wc_good (p := p) (k := k) P s
  rw [wc_G0] at h2
  have h3 := J00_bound hp (by omega) hkp P s hs hP
  have h4 := wc_bad (k := k) hp.pos (by omega) P (k + s) (by omega)
  have h1' : (JJ k (k + s) (Icc 1 (P : ℤ)) : ℝ) ≤ 2 * ((wc k
      ((Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter (Good p k))
      ((Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter (Good p k))
      (ps k) (ps k) : ℝ) +
      (wc k ((Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter
        (fun x => ¬ Good p k x))
      ((Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter (fun x => ¬ Good p k x))
      (ps k) (ps k) : ℝ)) := by
    unfold JJ; exact_mod_cast h1
  have h2' : (wc k ((Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter (Good p k))
      ((Fintype.piFinset (fun _ : Fin (k + s) => Icc (1 : ℤ) P)).filter (Good p k))
      (ps k) (ps k) : ℝ) ≤ ((k + s).factorial : ℝ) ^ 2 * (wc k
        ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) ×ˢ
          Fintype.piFinset (fun _ : Fin s => Icc (1 : ℤ) P))
        ((Fintype.piFinset (fun _ : Fin k => Icc (1 : ℤ) P)).filter (DR p) ×ˢ
          Fintype.piFinset (fun _ : Fin s => Icc (1 : ℤ) P))
        (fun q => ps k q.1 + ps k q.2) (fun q => ps k q.1 + ps k q.2) : ℝ) := by
    rw [sq, mul_assoc]; exact_mod_cast h2
  refine h1'.trans ?_
  rw [mul_add]
  gcongr
  exact h2'.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

end

section

variable {k : ℕ}

private lemma JJ_le_card (s : ℕ) (A : Finset ℤ) : JJ k s A ≤ #A ^ (2 * s) := by
  unfold JJ wc
  calc _ ≤ #((Fintype.piFinset fun _ : Fin s => A) ×ˢ (Fintype.piFinset fun _ : Fin s => A)) :=
        card_filter_le _ _
    _ = _ := by rw [card_product, Fintype.card_piFinset]; simp [pow_mul, sq, mul_pow]

private lemma JJ_add_le (t s : ℕ) (A : Finset ℤ) : JJ k (t + s) A ≤ #A ^ (2 * t) * JJ k s A := by
  classical
  set X := Fintype.piFinset fun _ : Fin t => A
  set Y := Fintype.piFinset fun _ : Fin s => A
  have hps : ∀ z : Fin (t + s) → ℤ, ps k z =
      ps k (fun i => z (Fin.castAdd s i)) + ps k (fun i => z (Fin.natAdd t i)) := by
    intro z; rw [← ps_append]; congr 1; exact (Fin.append_castAdd_natAdd).symm
  have e1 : JJ k (t + s) A = wc k (X ×ˢ Y) (X ×ˢ Y) (fun q => ps k q.1 + ps k q.2)
      (fun q => ps k q.1 + ps k q.2) := by
    unfold JJ wc
    refine Finset.card_nbij'
      (fun q => ((fun i => q.1 (Fin.castAdd s i), fun i => q.1 (Fin.natAdd t i)),
        (fun i => q.2 (Fin.castAdd s i), fun i => q.2 (Fin.natAdd t i))))
      (fun q => (Fin.append q.1.1 q.1.2, Fin.append q.2.1 q.2.2)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [X, Y, mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at hq ⊢
      refine ⟨⟨⟨fun i => hq.1.1 _, fun i => hq.1.1 _⟩, ⟨fun i => hq.1.2 _, fun i => hq.1.2 _⟩⟩, ?_⟩
      rw [← hps, ← hps]; exact hq.2
    · intro q hq
      simp only [X, Y, mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at hq ⊢
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]; exact hq.1.1.1 j
        · rw [Fin.append_right]; exact hq.1.1.2 j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]; exact hq.1.2.1 j
        · rw [Fin.append_right]; exact hq.1.2.2 j
      · rw [ps_append, ps_append]; exact hq.2
    · intro q _; simp only [Fin.append_castAdd_natAdd]
    · intro q _
      ext i <;> simp [Fin.append_left, Fin.append_right]
  rw [e1]
  set N : (Fin t → ℤ) → (Fin t → ℤ) → ℕ := fun x' y' =>
    #{q ∈ Y ×ˢ Y | ps k x' + ps k q.1 = ps k y' + ps k q.2}
  have h1 : wc k (X ×ˢ Y) (X ×ˢ Y) (fun q => ps k q.1 + ps k q.2)
      (fun q => ps k q.1 + ps k q.2) = ∑ x' ∈ X, ∑ y' ∈ X, N x' y' := by
    unfold wc
    simp only [N, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
  have h2 : ∀ x' y', N x' y' ≤ JJ k s A := by
    intro x' y'
    refine le_trans (le_of_eq ?_) (wc_add_le Y (ps k) (ps k y' - ps k x'))
    simp only [N, wc]
    refine congrArg _ (Finset.filter_congr fun q _ => ?_)
    constructor
    · intro h; funext j; have := congrFun h j; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
    · intro h; funext j; have := congrFun h j; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
  rw [h1]
  calc ∑ x' ∈ X, ∑ y' ∈ X, N x' y' ≤ ∑ _x' ∈ X, ∑ _y' ∈ X, JJ k s A :=
        Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ => h2 x' y'
    _ = #A ^ (2 * t) * JJ k s A := by
        simp only [Finset.sum_const, smul_eq_mul, X, Fintype.card_piFinset, prod_const, card_univ,
          Fintype.card_fin]
        ring

private lemma choose_prime (P : ℕ) (hk : 2 ≤ k) (hP : (2 * k) ^ k < P) :
    ∃ p, p.Prime ∧ k < p ∧ p ≤ P ∧ P ≤ p ^ k ∧ p ^ k ≤ 2 ^ k * P := by
  classical
  have hex : ∃ m, P ≤ m ^ k := ⟨P, Nat.le_self_pow (by omega) P⟩
  set m := Nat.find hex
  have hm : P ≤ m ^ k := Nat.find_spec hex
  have hlt : ∀ m' < m, m' ^ k < P := fun m' h => by
    have := Nat.find_min hex h; omega
  have hP1 : 1 < P := lt_of_le_of_lt (Nat.one_le_pow _ _ (by omega)) hP
  have hm2 : 2 ≤ m := by
    by_contra h
    push Not at h
    interval_cases hmm : m
    · rw [zero_pow (by omega)] at hm; omega
    · rw [one_pow] at hm; omega
  obtain ⟨p, hp, hlp, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (m - 1) (by omega)
  have hm1 := hlt (m - 1) (by omega)
  have h1 : P ≤ p ^ k := hm.trans (Nat.pow_le_pow_left (by omega) k)
  have h2 : p ^ k ≤ 2 ^ k * P := by
    calc p ^ k ≤ (2 * (m - 1)) ^ k := Nat.pow_le_pow_left hpu k
      _ = 2 ^ k * (m - 1) ^ k := by rw [mul_pow]
      _ ≤ 2 ^ k * P := Nat.mul_le_mul_left _ hm1.le
  have h3 : 2 * k < p := by
    by_contra h
    push Not at h
    have := Nat.pow_le_pow_left h k
    omega
  refine ⟨p, hp, by omega, ?_, h1, h2⟩
  by_contra h
  push Not at h
  -- `p ^ k ≤ 2 ^ k * P < 2 ^ k * p`, impossible since `p ≥ 17`
  have hp17 : 17 ≤ P := by
    have : (2 * 2) ^ 2 ≤ (2 * k) ^ k := by
      calc (2 * 2) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (2 * k) ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have h4 : p ^ k < 2 ^ k * p := lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_left h (by positivity))
  have h5 : 2 ^ k * p ≤ p ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, pow_succ]
    refine Nat.mul_le_mul_right _ ?_
    calc 2 ^ j * 2 ≤ 16 ^ j := by
          have : 1 ≤ j := by omega
          calc 2 ^ j * 2 ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_left _ (by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) this)
            _ = 4 ^ j := by rw [← mul_pow]; norm_num
            _ ≤ 16 ^ j := Nat.pow_le_pow_left (by norm_num) j
      _ ≤ p ^ j := Nat.pow_le_pow_left (by omega) j
  omega

end

section

variable {k : ℕ}

private lemma cast_half (k : ℕ) : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * (k - 1) / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h2 : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  rw [Nat.cast_div h2 (by norm_num)]
  push_cast [Nat.cast_sub hk]
  ring

private lemma step_real (hk : 2 ≤ k) (s : ℕ) (hs : k ^ 2 ≤ s) (η : ℝ) (hη0 : 0 ≤ η)
    (hηK : η ≤ (k : ℝ) * (k + 1) / 2) (x y q : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : x ≤ y ^ k) (hyx : y ^ k ≤ 2 ^ k * x) (hq1 : 1 ≤ q) (hq : q ≤ 2 * x / y) :
    y ^ (2 * s) * x ^ k * y ^ (k * (k - 1) / 2) * q ^ ((2 * s : ℝ) - k * (k + 1) / 2 + η) ≤
      2 ^ (2 * s) * 2 ^ (k ^ 2) * x ^ ((2 * (s + k) : ℝ) - k * (k + 1) / 2 + η * (1 - 1 / k)) ∧
    y ^ (2 * (k - 1)) * q ^ (2 * k) * q ^ ((2 * s : ℝ) - k * (k + 1) / 2 + η) ≤
      2 ^ (2 * k + 2 * s) * x ^ ((2 * (s + k) : ℝ) - k * (k + 1) / 2 + η * (1 - 1 / k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsR : (k : ℝ) ^ 2 ≤ s := by exact_mod_cast hs
  set K : ℝ := (k : ℝ) * (k + 1) / 2 with hK
  set a : ℝ := 2 * s - K + η with ha
  have hKk : K ≤ (k : ℝ) ^ 2 := by rw [hK]; nlinarith
  have ha0 : 0 ≤ a := by rw [ha]; nlinarith
  have ha2 : a ≤ 2 * s := by rw [ha]; linarith
  clear_value a K
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hq0 : 0 < q := by linarith
  -- `q ^ b ≤ 2 ^ b * x ^ b * y ^ (-b)` for `b ≥ 0`
  have hqb : ∀ b : ℝ, 0 ≤ b → q ^ b ≤ 2 ^ b * x ^ b * y ^ (-b) := by
    intro b hb
    calc q ^ b ≤ (2 * x / y) ^ b := Real.rpow_le_rpow hq0.le hq hb
      _ = 2 ^ b * x ^ b * y ^ (-b) := by
          rw [Real.div_rpow (by positivity) hy0.le, Real.mul_rpow (by norm_num) hx0.le,
            Real.rpow_neg hy0.le, div_eq_mul_inv]
  -- `y ^ c = (y ^ k) ^ (c / k)` and the comparison with `x`
  have hyk : ∀ c : ℝ, y ^ c = (y ^ k) ^ (c / k) := by
    intro c
    rw [← Real.rpow_natCast_mul hy0.le]
    congr 1; field_simp
  constructor
  · have e1 : y ^ (2 * s) * x ^ k * y ^ (k * (k - 1) / 2) * q ^ a ≤
        y ^ (2 * s) * x ^ k * y ^ (k * (k - 1) / 2) * (2 ^ a * x ^ a * y ^ (-a)) :=
      mul_le_mul_of_nonneg_left (hqb a ha0) (by positivity)
    have e2 : y ^ (2 * s) * x ^ k * y ^ (k * (k - 1) / 2) * (2 ^ a * x ^ a * y ^ (-a)) =
        2 ^ a * x ^ ((k : ℝ) + a) * y ^ ((k : ℝ) ^ 2 - η) := by
      rw [Real.rpow_add hx0, ← Real.rpow_natCast x k]
      have : y ^ ((k : ℝ) ^ 2 - η) = y ^ (2 * s) * y ^ (k * (k - 1) / 2) * y ^ (-a) := by
        rw [← Real.rpow_natCast y (2 * s), ← Real.rpow_natCast y (k * (k - 1) / 2),
          ← Real.rpow_add hy0, ← Real.rpow_add hy0, cast_half]
        congr 1; rw [ha, hK]; push_cast; ring
      rw [this]; ring
    have e3 : y ^ ((k : ℝ) ^ 2 - η) ≤ 2 ^ ((k : ℝ) ^ 2 - η) * x ^ (((k : ℝ) ^ 2 - η) / k) := by
      have hc : 0 ≤ ((k : ℝ) ^ 2 - η) / k := div_nonneg (by linarith) hk0.le
      rw [hyk]
      calc (y ^ k) ^ (((k : ℝ) ^ 2 - η) / k) ≤ (2 ^ k * x) ^ (((k : ℝ) ^ 2 - η) / k) :=
            Real.rpow_le_rpow (by positivity) hyx hc
        _ = _ := by
            rw [Real.mul_rpow (by positivity) hx0.le, ← Real.rpow_natCast (2 : ℝ) k,
              ← Real.rpow_mul (by norm_num)]
            congr 2; field_simp
    calc _ ≤ _ := e1
      _ = _ := e2
      _ ≤ 2 ^ a * x ^ ((k : ℝ) + a) * (2 ^ ((k : ℝ) ^ 2 - η) * x ^ (((k : ℝ) ^ 2 - η) / k)) :=
          mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = 2 ^ (a + ((k : ℝ) ^ 2 - η)) * x ^ ((k : ℝ) + a + ((k : ℝ) ^ 2 - η) / k) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) a, Real.rpow_add hx0 ((k : ℝ) + a)]; ring
      _ ≤ 2 ^ ((2 * s : ℕ) + (k ^ 2 : ℕ) : ℝ) * x ^ ((k : ℝ) + a + ((k : ℝ) ^ 2 - η) / k) := by
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
            (by positivity)
          push_cast; linarith
      _ = _ := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
          congr 2
          rw [ha, hK]; field_simp; ring
  · have e1 : y ^ (2 * (k - 1)) * q ^ (2 * k) * q ^ a =
        y ^ (2 * (k - 1)) * q ^ ((2 * k : ℕ) + a) := by
      rw [Real.rpow_add hq0, Real.rpow_natCast]; ring
    have e2 : q ^ ((2 * k : ℕ) + a) ≤ 2 ^ ((2 * k : ℕ) + a) * x ^ ((2 * k : ℕ) + a) *
        y ^ (-((2 * k : ℕ) + a)) := hqb _ (by positivity)
    have e3 : y ^ (2 * (k - 1)) * y ^ (-((2 * k : ℕ) + a)) ≤ x ^ (-η / k) := by
      rw [← Real.rpow_natCast y (2 * (k - 1)), ← Real.rpow_add hy0]
      calc y ^ (((2 * (k - 1) : ℕ) : ℝ) + -((2 * k : ℕ) + a)) ≤ y ^ (-η) := by
            refine Real.rpow_le_rpow_of_exponent_le hy ?_
            push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
            rw [ha]; nlinarith
        _ = (y ^ k) ^ (-η / k) := by rw [hyk]
        _ ≤ x ^ (-η / k) := Real.rpow_le_rpow_of_nonpos hx0 hxy
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hk0.le)
    calc _ = _ := e1
      _ ≤ y ^ (2 * (k - 1)) * (2 ^ ((2 * k : ℕ) + a) * x ^ ((2 * k : ℕ) + a) *
            y ^ (-((2 * k : ℕ) + a))) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = 2 ^ ((2 * k : ℕ) + a) * x ^ ((2 * k : ℕ) + a) *
            (y ^ (2 * (k - 1)) * y ^ (-((2 * k : ℕ) + a))) := by ring
      _ ≤ 2 ^ ((2 * k : ℕ) + a) * x ^ ((2 * k : ℕ) + a) * x ^ (-η / k) :=
          mul_le_mul_of_nonneg_left e3 (by positivity)
      _ ≤ 2 ^ ((2 * k + 2 * s : ℕ) : ℝ) * x ^ (((2 * k : ℕ) : ℝ) + a + -η / k) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
            (by positivity)
          push_cast; linarith
      _ = _ := by
          rw [Real.rpow_natCast]
          congr 2
          rw [ha, hK]; push_cast; field_simp; ring

end

section

variable {k : ℕ}

/-- The constant of the mean value theorem. -/
private noncomputable def EE (k r : ℕ) : ℝ :=
  ((2 * k * (k + r) : ℕ) : ℝ) ^ (k ^ 3 + 5 * k * (k + r) * r)

private lemma const_nat (hk : 2 ≤ k) (s : ℕ) (hs : k ^ 2 ≤ s) :
    2 * (k + s).factorial ^ 2 * k.factorial * 2 ^ (2 * s) * 2 ^ (k ^ 2) +
      2 * (k - 1) ^ (2 * (k + s)) * 2 ^ (2 * k + 2 * s) ≤ (2 * (k + s)) ^ (5 * (k + s)) := by
  set n := k + s with hn
  have hn1 : 1 ≤ n := by omega
  have h1 : (k + s).factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h2 : k.factorial ≤ n ^ n :=
    (Nat.factorial_le (by omega : k ≤ n)).trans (Nat.factorial_le_pow n)
  have h3 : 2 ^ (2 * s) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (k ^ 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
  have h6 : (k - 1) ^ (2 * n) ≤ n ^ (2 * n) := Nat.pow_le_pow_left (by omega) _
  have h7 : 2 ^ (2 * k + 2 * s) = 2 ^ (2 * n) := by rw [hn]; ring_nf
  have e1 : 2 * (k + s).factorial ^ 2 * k.factorial * 2 ^ (2 * s) * 2 ^ (k ^ 2) ≤
      2 ^ n * (n ^ n) ^ 2 * n ^ n * 2 ^ (2 * n) * 2 ^ n := by
    gcongr
  have e2 : 2 * (k - 1) ^ (2 * (k + s)) * 2 ^ (2 * k + 2 * s) ≤
      2 ^ n * n ^ (2 * n) * 2 ^ (2 * n) := by
    rw [h7]; gcongr
  have e3 : 2 ^ n * (n ^ n) ^ 2 * n ^ n * 2 ^ (2 * n) * 2 ^ n ≤ (2 * n) ^ (4 * n) := by
    rw [mul_pow]
    have : n ^ (3 * n) ≤ n ^ (4 * n) := Nat.pow_le_pow_right hn1 (by omega)
    calc 2 ^ n * (n ^ n) ^ 2 * n ^ n * 2 ^ (2 * n) * 2 ^ n = 2 ^ (4 * n) * n ^ (3 * n) := by ring
      _ ≤ 2 ^ (4 * n) * n ^ (4 * n) := Nat.mul_le_mul_left _ this
  have e4 : 2 ^ n * n ^ (2 * n) * 2 ^ (2 * n) ≤ (2 * n) ^ (4 * n) := by
    rw [mul_pow]
    have : n ^ (2 * n) ≤ n ^ (4 * n) := Nat.pow_le_pow_right hn1 (by omega)
    have : 2 ^ n * 2 ^ (2 * n) ≤ 2 ^ (4 * n) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [Nat.zero_le (2 ^ n * 2 ^ (2 * n)), Nat.zero_le (n ^ (2 * n))]
  have e5 : 2 * (2 * n) ^ (4 * n) ≤ (2 * n) ^ (5 * n) := by
    have : 2 ≤ (2 * n) ^ n := by
      calc 2 ≤ 2 ^ n := h5
        _ ≤ (2 * n) ^ n := Nat.pow_le_pow_left (by omega) n
    calc 2 * (2 * n) ^ (4 * n) ≤ (2 * n) ^ n * (2 * n) ^ (4 * n) := Nat.mul_le_mul_right _ this
      _ = _ := by rw [← pow_add]; ring_nf
  linarith

private lemma EE_step (hk : 2 ≤ k) (r : ℕ) :
    EE k r * ((2 * (k + k * (k + r)) : ℕ) : ℝ) ^ (5 * (k + k * (k + r))) ≤ EE k (r + 1) := by
  unfold EE
  have hb : (1 : ℝ) ≤ ((2 * k * (k + (r + 1)) : ℕ) : ℝ) := by
    have : 1 ≤ 2 * k * (k + (r + 1)) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega : 1 ≤ k)) (by omega : 1 ≤ k + (r + 1))
      omega
    exact_mod_cast this
  have e1 : 2 * (k + k * (k + r)) = 2 * k * (k + (r + 1)) := by ring
  rw [e1]
  calc ((2 * k * (k + r) : ℕ) : ℝ) ^ (k ^ 3 + 5 * k * (k + r) * r) *
        ((2 * k * (k + (r + 1)) : ℕ) : ℝ) ^ (5 * (k + k * (k + r)))
      ≤ ((2 * k * (k + (r + 1)) : ℕ) : ℝ) ^ (k ^ 3 + 5 * k * (k + r) * r) *
        ((2 * k * (k + (r + 1)) : ℕ) : ℝ) ^ (5 * (k + k * (k + r))) := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
          (by positivity)
        exact_mod_cast Nat.mul_le_mul_left _ (by omega)
    _ = ((2 * k * (k + (r + 1)) : ℕ) : ℝ) ^
          (k ^ 3 + 5 * k * (k + r) * r + 5 * (k + k * (k + r))) := by
        rw [← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hb (by nlinarith)

end

section

variable {k : ℕ}

private lemma card_Icc_one (P : ℕ) : #(Icc (1 : ℤ) P) = P := by simp

private theorem mvt (hk : 2 ≤ k) : ∀ r P : ℕ, 1 ≤ P →
    (JJ k (k * (k + r)) (Icc 1 (P : ℤ)) : ℝ) ≤ EE k r *
      (P : ℝ) ^ ((2 * (k * (k + r)) : ℝ) - k * (k + 1) / 2 +
        k * (k + 1) / 2 * (1 - 1 / k) ^ r) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk0]; linarith
  have hθ1 : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  intro r
  induction r with
  | zero =>
    intro P hP
    rw [Nat.cast_zero]
    have h1 := JJ_le_card (k := k) (k * (k + 0)) (Icc (1 : ℤ) P)
    rw [card_Icc_one] at h1
    have hE : (1 : ℝ) ≤ EE k 0 := by
      unfold EE
      refine one_le_pow₀ ?_
      have : 1 ≤ 2 * k * (k + 0) := by nlinarith
      exact_mod_cast this
    calc (JJ k (k * (k + 0)) (Icc 1 (P : ℤ)) : ℝ) ≤ (P : ℝ) ^ (2 * (k * (k + 0))) := by
          exact_mod_cast h1
      _ = (P : ℝ) ^ ((2 * (k * (k + 0)) : ℝ) - k * (k + 1) / 2 +
            k * (k + 1) / 2 * (1 - 1 / k) ^ 0) := by
          rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hE
  | succ r ih =>
    intro P hP
    set s := k * (k + r) with hs_def
    have hs : k ^ 2 ≤ s := by rw [hs_def]; nlinarith
    have hidx : k * (k + (r + 1)) = k + s := by rw [hs_def]; ring
    set η : ℝ := (k : ℝ) * (k + 1) / 2 * (1 - 1 / k) ^ r with hη
    have hη0 : 0 ≤ η := by rw [hη]; positivity
    have hηK : η ≤ (k : ℝ) * (k + 1) / 2 := by
      rw [hη]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hθ0 hθ1)
    have hexp : (2 * ((k : ℝ) * ((k : ℝ) + ((r + 1 : ℕ) : ℝ))) - k * (k + 1) / 2 +
        k * (k + 1) / 2 * (1 - 1 / k) ^ (r + 1)) =
        (2 * (s + k) : ℝ) - k * (k + 1) / 2 + η * (1 - 1 / k) := by
      rw [hη, hs_def, pow_succ]; push_cast; ring
    rw [hexp, hidx]
    have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
    set a' : ℝ := (2 * (s + k) : ℝ) - k * (k + 1) / 2 + η * (1 - 1 / k) with ha'
    have hEr1 : (1 : ℝ) ≤ EE k r := by
      unfold EE
      refine one_le_pow₀ ?_
      have : 1 ≤ 2 * k * (k + r) := by nlinarith
      exact_mod_cast this
    have hEE : EE k r * ((2 * (k + s) : ℕ) : ℝ) ^ (5 * (k + s)) ≤ EE k (r + 1) := by
      have := EE_step hk r
      rwa [← hs_def] at this
    have hbase : ((2 * k : ℕ) : ℝ) ^ (k ^ 3) ≤ EE k (r + 1) := by
      refine le_trans ?_ (le_trans (le_mul_of_one_le_right (by positivity) ?_) hEE)
      · unfold EE
        calc ((2 * k : ℕ) : ℝ) ^ (k ^ 3) ≤ ((2 * k * (k + r) : ℕ) : ℝ) ^ (k ^ 3) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by
                exact_mod_cast (show 2 * k ≤ 2 * k * (k + r) from
                  Nat.le_mul_of_pos_right _ (by omega))) _
          _ ≤ _ := pow_le_pow_right₀ (by
              have : 1 ≤ 2 * k * (k + r) := by nlinarith
              exact_mod_cast this) (by omega)
      · exact one_le_pow₀ (by
          have : 1 ≤ 2 * (k + s) := by omega
          exact_mod_cast this)
    by_cases hsmall : P ≤ (2 * k) ^ k
    · -- trivial bound
      have h1 := JJ_le_card (k := k) (k + s) (Icc (1 : ℤ) P)
      rw [card_Icc_one] at h1
      have e1 : (P : ℝ) ^ (2 * (k + s)) = (P : ℝ) ^ a' *
          (P : ℝ) ^ ((k : ℝ) * (k + 1) / 2 - η * (1 - 1 / k)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
        congr 1; rw [ha']; push_cast; ring
      have e2 : (P : ℝ) ^ ((k : ℝ) * (k + 1) / 2 - η * (1 - 1 / k)) ≤ EE k (r + 1) := by
        calc (P : ℝ) ^ ((k : ℝ) * (k + 1) / 2 - η * (1 - 1 / k))
            ≤ (P : ℝ) ^ ((k ^ 2 : ℕ) : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le hPR ?_
              have : η * (1 - 1 / k) ≥ 0 := by positivity
              push_cast; nlinarith
          _ = (P : ℝ) ^ (k ^ 2) := Real.rpow_natCast _ _
          _ ≤ (((2 * k) ^ k : ℕ) : ℝ) ^ (k ^ 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsmall) _
          _ = ((2 * k : ℕ) : ℝ) ^ (k ^ 3) := by
              rw [Nat.cast_pow, ← pow_mul]; congr 1; ring
          _ ≤ EE k (r + 1) := hbase
      calc (JJ k (k + s) (Icc 1 (P : ℤ)) : ℝ) ≤ (P : ℝ) ^ (2 * (k + s)) := by exact_mod_cast h1
        _ = _ := e1
        _ ≤ (P : ℝ) ^ a' * EE k (r + 1) := mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = _ := mul_comm _ _
    · push Not at hsmall
      obtain ⟨p, hp, hkp, hpP, hPp, hpP2⟩ := choose_prime P hk hsmall
      set Q := P / p + 1 with hQ
      have hQ1 : 1 ≤ Q := Nat.le_add_left 1 _
      have hrec := recursion hp hk hkp P s (by nlinarith) hPp
      have hJQ := ih Q hQ1
      set a : ℝ := (2 * s : ℝ) - k * (k + 1) / 2 + η with ha
      have hJQ' : (JJ k s (Icc 1 (Q : ℤ)) : ℝ) ≤ EE k r * (Q : ℝ) ^ a := by
        convert hJQ using 3
        rw [ha, hs_def]; push_cast; ring
      have hJQ2 : (JJ k (k + s) (Icc 1 (Q : ℤ)) : ℝ) ≤
          (Q : ℝ) ^ (2 * k) * (EE k r * (Q : ℝ) ^ a) := by
        have := JJ_add_le (k := k) k s (Icc (1 : ℤ) Q)
        rw [card_Icc_one] at this
        calc (JJ k (k + s) (Icc 1 (Q : ℤ)) : ℝ) ≤ (Q : ℝ) ^ (2 * k) * JJ k s (Icc 1 (Q : ℤ)) := by
              exact_mod_cast this
          _ ≤ _ := mul_le_mul_of_nonneg_left hJQ' (by positivity)
      have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hp0 : (0 : ℝ) < p := by linarith
      have hqle : (Q : ℝ) ≤ 2 * P / p := by
        have h1 : 1 ≤ P / p := (Nat.one_le_div_iff hp.pos).2 hpP
        have h2 : ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / p := Nat.cast_div_le
        have h3 : (Q : ℝ) ≤ 2 * ((P / p : ℕ) : ℝ) := by
          rw [hQ]; push_cast
          have : (1 : ℝ) ≤ ((P / p : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        calc (Q : ℝ) ≤ 2 * ((P / p : ℕ) : ℝ) := h3
          _ ≤ 2 * ((P : ℝ) / p) := by linarith
          _ = 2 * P / p := by ring
      obtain ⟨hT1, hT2⟩ := step_real hk s hs η hη0 hηK (P : ℝ) (p : ℝ) (Q : ℝ) hPR hpR
        (by exact_mod_cast hPp) (by exact_mod_cast hpP2) (by exact_mod_cast hQ1) hqle
      have hc := const_nat hk s hs
      have hcR : 2 * ((k + s).factorial : ℝ) ^ 2 * k.factorial * 2 ^ (2 * s) * 2 ^ (k ^ 2) +
          2 * ((k - 1 : ℕ) : ℝ) ^ (2 * (k + s)) * 2 ^ (2 * k + 2 * s) ≤
          ((2 * (k + s) : ℕ) : ℝ) ^ (5 * (k + s)) := by exact_mod_cast hc
      have hX : (0 : ℝ) ≤ (P : ℝ) ^ a' := by positivity
      have hEr0 : (0 : ℝ) ≤ EE k r := by linarith
      refine hrec.trans ?_
      calc 2 * (((k + s).factorial : ℝ) ^ 2 * ((p : ℝ) ^ (2 * s) * ((P : ℝ) ^ k *
              (k.factorial * (p : ℝ) ^ (k * (k - 1) / 2)) *
                JJ k s (Icc 1 ((P / p + 1 : ℕ) : ℤ))))) +
            2 * ((p : ℝ) ^ (k - 1) * ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ (2 * (k + s)) *
              JJ k (k + s) (Icc 1 ((P / p + 1 : ℕ) : ℤ))))
          ≤ 2 * (((k + s).factorial : ℝ) ^ 2 * ((p : ℝ) ^ (2 * s) * ((P : ℝ) ^ k *
              (k.factorial * (p : ℝ) ^ (k * (k - 1) / 2)) * (EE k r * (Q : ℝ) ^ a)))) +
            2 * ((p : ℝ) ^ (k - 1) * ((p : ℝ) ^ (k - 1) * ((k - 1 : ℕ) : ℝ) ^ (2 * (k + s)) *
              ((Q : ℝ) ^ (2 * k) * (EE k r * (Q : ℝ) ^ a)))) := by
            gcongr
        _ = 2 * ((k + s).factorial : ℝ) ^ 2 * k.factorial * EE k r *
              ((p : ℝ) ^ (2 * s) * (P : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (Q : ℝ) ^ a) +
            2 * ((k - 1 : ℕ) : ℝ) ^ (2 * (k + s)) * EE k r *
              ((p : ℝ) ^ (2 * (k - 1)) * (Q : ℝ) ^ (2 * k) * (Q : ℝ) ^ a) := by
            rw [show 2 * (k - 1) = (k - 1) + (k - 1) by ring, pow_add]; ring
        _ ≤ 2 * ((k + s).factorial : ℝ) ^ 2 * k.factorial * EE k r *
              (2 ^ (2 * s) * 2 ^ (k ^ 2) * (P : ℝ) ^ a') +
            2 * ((k - 1 : ℕ) : ℝ) ^ (2 * (k + s)) * EE k r *
              (2 ^ (2 * k + 2 * s) * (P : ℝ) ^ a') := by
            gcongr
        _ = EE k r * (P : ℝ) ^ a' * (2 * ((k + s).factorial : ℝ) ^ 2 * k.factorial * 2 ^ (2 * s) *
              2 ^ (k ^ 2) + 2 * ((k - 1 : ℕ) : ℝ) ^ (2 * (k + s)) * 2 ^ (2 * k + 2 * s)) := by ring
        _ ≤ EE k r * (P : ℝ) ^ a' * ((2 * (k + s) : ℕ) : ℝ) ^ (5 * (k + s)) :=
            mul_le_mul_of_nonneg_left hcR (by positivity)
        _ = EE k r * ((2 * (k + s) : ℕ) : ℝ) ^ (5 * (k + s)) * (P : ℝ) ^ a' := by ring
        _ ≤ EE k (r + 1) * (P : ℝ) ^ a' := mul_le_mul_of_nonneg_right hEE hX

end

end

/-! ### Step 2: the exponential sum bound -/

section

open Finset Complex ComplexConjugate

/-- `ee x` is `e(x) = exp(2πix)`, the value in `ℂ` of Mathlib's character `Real.fourierChar`. -/
local notation:max "ee " x:max => ((Real.fourierChar x : Circle) : ℂ)

private lemma ee_eq (x : ℝ) : ee x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  rw [Real.fourierChar_apply, mul_comm]

private lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

private lemma ee_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, ee_add, Finset.prod_insert ha, ih]

private lemma ee_neg (x : ℝ) : ee (-x) = (starRingEnd ℂ) (ee x) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Distance to the nearest integer. -/
private noncomputable def nd (x : ℝ) : ℝ := |x - round x|

private lemma nd_nonneg (x : ℝ) : 0 ≤ nd x := abs_nonneg _

private lemma nd_le_half (x : ℝ) : nd x ≤ 1 / 2 := abs_sub_round x

private lemma nd_le (x : ℝ) (m : ℤ) : nd x ≤ |x - m| := round_le x m

private lemma nd_neg (x : ℝ) : nd (-x) = nd x := by
  apply le_antisymm
  · calc nd (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := nd_le _ _
      _ = nd x := by unfold nd; push_cast; rw [← abs_neg]; ring_nf
  · calc nd x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := nd_le _ _
      _ = nd (-x) := by unfold nd; push_cast; rw [← abs_neg]; ring_nf

/-- `|sin (π x)| ≥ 2 * nd x`, where `nd x` is the distance from `x` to the nearest integer. -/
private lemma two_nd_le_abs_sin (x : ℝ) : 2 * nd x ≤ |Real.sin (Real.pi * x)| := by
  set y := x - round x with hy
  have h1 : Real.sin (Real.pi * y) = (-1) ^ (round x) * Real.sin (Real.pi * x) := by
    rw [hy, mul_sub, mul_comm Real.pi (round x : ℝ), Real.sin_sub_int_mul_pi]
  have h2 : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    rw [h1, abs_mul]
    rcases Int.even_or_odd (round x) with he | ho
    · rw [he.neg_one_zpow]; simp
    · rw [ho.neg_one_zpow]; simp
  rw [h2]
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  have hpi := Real.pi_pos
  have key : 2 * |y| ≤ Real.sin (Real.pi * |y|) := by
    have := Real.mul_le_sin (x := Real.pi * |y|) (by positivity) (by nlinarith [abs_nonneg y])
    have e : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
    linarith
  have hs : 0 ≤ Real.sin (Real.pi * |y|) := le_trans (by positivity) key
  have h3 : |Real.sin (Real.pi * y)| = |Real.sin (Real.pi * |y|)| := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, abs_neg]
  rw [h3, abs_of_nonneg hs]
  exact key

private lemma ee_nat_mul (θ : ℝ) (n : ℕ) : ee (θ * n) = ee θ ^ n := by
  rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow]

private lemma sum_Icc_one_eq (X : ℕ) (f : ℤ → ℂ) :
    ∑ c ∈ Icc (1 : ℤ) X, f c = ∑ i ∈ range X, f ((i : ℤ) + 1) := by
  symm
  refine Finset.sum_nbij' (fun i => (i : ℤ) + 1) (fun c => (c - 1).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
  · intro c hc; simp only [mem_range, mem_Icc] at hc ⊢; omega
  · intro i _; simp
  · intro c hc; simp only [mem_Icc] at hc; omega
  · intro i _; rfl

private lemma norm_geom_le_card (X : ℕ) (θ : ℝ) : ‖∑ c ∈ Icc (1 : ℤ) X, ee (θ * c)‖ ≤ X := by
  calc _ ≤ ∑ c ∈ Icc (1 : ℤ) X, ‖ee (θ * c)‖ := norm_sum_le _ _
    _ = X := by simp

private lemma norm_geom_le (X : ℕ) (θ : ℝ) (h : 0 < nd θ) :
    ‖∑ c ∈ Icc (1 : ℤ) X, ee (θ * c)‖ ≤ 1 / (2 * nd θ) := by
  set w := ee θ
  have hw1 : ‖w - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    rw [show w = _ from ee_eq θ]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * θ / 2 = Real.pi * θ by ring,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
  have hw2 : 4 * nd θ ≤ ‖w - 1‖ := by rw [hw1]; linarith [two_nd_le_abs_sin θ]
  have hw0 : w ≠ 1 := by
    intro h'; rw [h', sub_self, norm_zero] at hw2; linarith
  have hsum : ∑ c ∈ Icc (1 : ℤ) X, ee (θ * c) = w * ((w ^ X - 1) / (w - 1)) := by
    rw [sum_Icc_one_eq, ← geom_sum_eq hw0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ee_nat_mul, show θ * ((i : ℤ) + 1 : ℤ) = θ + θ * (i : ℕ) by push_cast; ring, ee_add]
  rw [hsum, norm_mul, Circle.norm_coe, one_mul, norm_div]
  have hnum : ‖w ^ X - 1‖ ≤ 2 := by
    calc ‖w ^ X - 1‖ ≤ ‖w ^ X‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, Circle.norm_coe]; norm_num
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [norm_nonneg (w ^ X - 1)]

private lemma card_Icc_ceil_floor_le (x y : ℝ) (hxy : x ≤ y) :
    (#(Icc ⌈x⌉ ⌊y⌋) : ℝ) ≤ y - x + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le y
  have h2 := Int.le_ceil x
  rcases le_or_gt 0 (⌊y⌋ + 1 - ⌈x⌉) with h | h
  · have e : (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℕ) : ℝ) = ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    rw [e]; push_cast; linarith
  · have e : (⌊y⌋ + 1 - ⌈x⌉).toNat = 0 := Int.toNat_of_nonpos h.le
    rw [e]; push_cast; linarith

private lemma count_nd (K : ℕ) (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    (#((Icc (-(K : ℤ)) (K : ℤ)).filter (fun d : ℤ => nd (γ * d) < δ)) : ℝ) ≤
      4 * K * δ + 2 * K * γ + 4 * δ / γ + 2 := by
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  rcases le_or_gt (1 / 2) δ with hδ2 | hδ2
  · calc (#((Icc (-(K : ℤ)) (K : ℤ)).filter (fun d : ℤ => nd (γ * d) < δ)) : ℝ) ≤
          #(Icc (-(K : ℤ)) K) := by
          exact_mod_cast card_filter_le _ _
      _ = 2 * K + 1 := by
          rw [Int.card_Icc, show (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
          push_cast; ring
      _ ≤ _ := by
          have : 0 ≤ 2 * K * γ := by positivity
          have : 0 ≤ 4 * δ / γ := by positivity
          nlinarith
  set S := (Icc (-(K : ℤ)) (K : ℤ)).filter (fun d : ℤ => nd (γ * d) < δ)
  set f : ℤ → ℤ := fun d => round (γ * d)
  set I := Icc ⌈-(γ * K + 1 / 2)⌉ ⌊γ * K + 1 / 2⌋
  have hmaps : ∀ d ∈ S, f d ∈ I := by
    intro d hd
    simp only [S, mem_filter, mem_Icc] at hd
    have h1 := abs_sub_round (γ * d)
    have h2 : |γ * (d : ℝ)| ≤ γ * K := by
      rw [abs_mul, abs_of_pos hγ]
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      rw [abs_le]; constructor <;> [exact_mod_cast hd.1.1; exact_mod_cast hd.1.2]
    simp only [I, f, mem_Icc]
    rw [abs_le] at h1 h2
    constructor
    · rw [Int.ceil_le]; linarith
    · rw [Int.le_floor]; linarith
  have hfib : ∀ m ∈ I, (#{d ∈ S | f d = m} : ℝ) ≤ 2 * δ / γ + 1 := by
    intro m _
    have hsub : {d ∈ S | f d = m} ⊆ Icc ⌈(m - δ) / γ⌉ ⌊(m + δ) / γ⌋ := by
      intro d hd
      simp only [S, f, mem_filter] at hd
      have h1 : |γ * d - m| < δ := by rw [← hd.2]; exact hd.1.2
      rw [abs_lt] at h1
      simp only [mem_Icc]
      constructor
      · rw [Int.ceil_le, div_le_iff₀ hγ]; linarith
      · rw [Int.le_floor, le_div_iff₀ hγ]; linarith
    calc (#{d ∈ S | f d = m} : ℝ) ≤ #(Icc ⌈(m - δ) / γ⌉ ⌊(m + δ) / γ⌋) := by
          exact_mod_cast card_le_card hsub
      _ ≤ (m + δ) / γ - (m - δ) / γ + 1 :=
          card_Icc_ceil_floor_le _ _ (div_le_div_of_nonneg_right (by linarith) hγ.le)
      _ = 2 * δ / γ + 1 := by ring
  have hI : (#I : ℝ) ≤ 2 * γ * K + 2 := by
    calc (#I : ℝ) ≤ (γ * K + 1 / 2) - (-(γ * K + 1 / 2)) + 1 :=
          card_Icc_ceil_floor_le _ _ (by nlinarith)
      _ = 2 * γ * K + 2 := by ring
  calc (#S : ℝ) = ∑ m ∈ I, (#{d ∈ S | f d = m} : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ _m ∈ I, (2 * δ / γ + 1) := Finset.sum_le_sum hfib
    _ = #I * (2 * δ / γ + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * γ * K + 2) * (2 * δ / γ + 1) :=
        mul_le_mul_of_nonneg_right hI (by positivity)
    _ = _ := by field_simp; ring

private lemma dyadic_point (X M : ℕ) (hX : 1 ≤ X) (hM : X < 2 ^ M) (x G : ℝ) (hG1 : G ≤ X)
    (hG2 : 0 < nd x → G ≤ 1 / (2 * nd x)) :
    G ≤ ∑ m ∈ range (M + 1), (if nd x < 2 ^ m / (2 * X) then 2 * (X : ℝ) / 2 ^ m else (0 : ℝ)) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hnn : ∀ m ∈ range (M + 1),
      (0 : ℝ) ≤ (if nd x < 2 ^ m / (2 * X) then 2 * (X : ℝ) / 2 ^ m else 0) := by
    intro m _; split_ifs <;> positivity
  by_cases h0 : nd x < 1 / (2 * X)
  · have := Finset.single_le_sum hnn (mem_range.2 (Nat.succ_pos M))
    simp only [pow_zero] at this
    rw [ite_eq_left (by simpa using h0)] at this
    linarith
  · push Not at h0
    have hpos : 0 < nd x := lt_of_lt_of_le (by positivity) h0
    have hex : ∃ m, nd x < 2 ^ m / (2 * X) := by
      refine ⟨M, lt_of_le_of_lt (nd_le_half x) ?_⟩
      rw [lt_div_iff₀ (by positivity)]
      have : (X : ℝ) < 2 ^ M := by exact_mod_cast hM
      linarith
    classical
    set m0 := Nat.find hex
    have hm0 : nd x < 2 ^ m0 / (2 * X) := Nat.find_spec hex
    have hm0M : m0 ≤ M := Nat.find_min' hex (by
      rw [lt_div_iff₀ (by positivity)]
      have : (X : ℝ) < 2 ^ M := by exact_mod_cast hM
      nlinarith [nd_le_half x, nd_nonneg x])
    have hm00 : m0 ≠ 0 := by
      intro h; rw [h, pow_zero] at hm0; linarith
    have hprev : ¬ nd x < 2 ^ (m0 - 1) / (2 * X) := Nat.find_min hex (by omega)
    push Not at hprev
    have := Finset.single_le_sum hnn (mem_range.2 (show m0 < M + 1 by omega))
    rw [ite_eq_left hm0] at this
    refine le_trans (hG2 hpos) (le_trans ?_ this)
    have e : (2 : ℝ) ^ m0 = 2 * 2 ^ (m0 - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hprev
    nlinarith

private lemma sum_geom_dyadic (K X : ℕ) (γ : ℝ) (hγ : 0 < γ) (hX : 1 ≤ X) :
    ∑ d ∈ Icc (-(K : ℤ)) (K : ℤ), ‖∑ c ∈ Icc (1 : ℤ) X, ee ((γ * d) * c)‖ ≤
      (Nat.log 2 X + 2) * (4 * K + 4 / γ) + 8 * X * (K * γ + 1) := by
  classical
  set M := Nat.log 2 X + 1
  have hM : X < 2 ^ M := Nat.lt_pow_succ_log_self (by norm_num) X
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hpt : ∀ d ∈ Icc (-(K : ℤ)) (K : ℤ), ‖∑ c ∈ Icc (1 : ℤ) X, ee ((γ * d) * c)‖ ≤
      ∑ m ∈ range (M + 1),
        (if nd (γ * d) < 2 ^ m / (2 * X) then 2 * (X : ℝ) / 2 ^ m else (0 : ℝ)) :=
    fun d _ => dyadic_point X M hX hM _ _ (norm_geom_le_card X _) (norm_geom_le X _)
  refine le_trans (Finset.sum_le_sum hpt) ?_
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ range (M + 1), ∑ d ∈ Icc (-(K : ℤ)) (K : ℤ),
      (if nd (γ * d) < 2 ^ m / (2 * X) then 2 * (X : ℝ) / 2 ^ m else (0 : ℝ)) ≤
      (4 * K + 4 / γ) + (2 * K * γ + 2) * (2 * X * (1 / 2) ^ m) := by
    intro m _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := count_nd K γ (2 ^ m / (2 * X)) hγ (by positivity)
    calc (#((Icc (-(K : ℤ)) (K : ℤ)).filter (fun d : ℤ => nd (γ * d) < 2 ^ m / (2 * X))) : ℝ) *
          (2 * X / 2 ^ m) ≤
          (4 * K * (2 ^ m / (2 * X)) + 2 * K * γ + 4 * (2 ^ m / (2 * X)) / γ + 2) *
          (2 * X / 2 ^ m) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [one_div_pow]; field_simp; ring
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hg := sum_geometric_two_le (M + 1)
  have e : ((M + 1 : ℕ) : ℝ) = Nat.log 2 X + 2 := by simp [M]; ring
  rw [e]
  have : (2 * K * γ + 2) * (2 * X * ∑ i ∈ range (M + 1), (1 / 2 : ℝ) ^ i) ≤
      (2 * K * γ + 2) * (2 * X * 2) := by gcongr
  nlinarith

section

variable {k : ℕ}

/-- Bilinear phase `e(Σ γ_j d_j c_j)`. -/
private noncomputable def psi (γ : Fin k → ℝ) (d c : Fin k → ℤ) : ℂ := ee (∑ j, γ j * d j * c j)

private lemma psi_add_right (γ : Fin k → ℝ) (d c c' : Fin k → ℤ) :
    psi γ d (c + c') = psi γ d c * psi γ d c' := by
  unfold psi; rw [← ee_add]; congr 2
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Int.cast_add]; ring

private lemma psi_add_left (γ : Fin k → ℝ) (d d' c : Fin k → ℤ) :
    psi γ (d + d') c = psi γ d c * psi γ d' c := by
  unfold psi; rw [← ee_add]; congr 2
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Int.cast_add]; ring

private lemma psi_zero_left (γ : Fin k → ℝ) (c : Fin k → ℤ) : psi γ 0 c = 1 := by
  simp [psi]

private lemma psi_zero_right (γ : Fin k → ℝ) (d : Fin k → ℤ) : psi γ d 0 = 1 := by
  simp [psi]

private lemma norm_psi (γ : Fin k → ℝ) (d c : Fin k → ℤ) : ‖psi γ d c‖ = 1 := Circle.norm_coe _

private lemma psi_sum_right {ι : Type*} (γ : Fin k → ℝ) (d : Fin k → ℤ) (t : Finset ι)
    (f : ι → Fin k → ℤ) : psi γ d (∑ i ∈ t, f i) = ∏ i ∈ t, psi γ d (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [psi_zero_right]
  | insert a t ha ih => rw [Finset.sum_insert ha, psi_add_right, Finset.prod_insert ha, ih]

private lemma psi_sum_left {ι : Type*} (γ : Fin k → ℝ) (c : Fin k → ℤ) (t : Finset ι)
    (f : ι → Fin k → ℤ) : psi γ (∑ i ∈ t, f i) c = ∏ i ∈ t, psi γ (f i) c := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [psi_zero_left]
  | insert a t ha ih => rw [Finset.sum_insert ha, psi_add_left, Finset.prod_insert ha, ih]

private lemma psi_mul_conj (γ : Fin k → ℝ) (d d' c : Fin k → ℤ) :
    psi γ d c * conj (psi γ d' c) = psi γ (d - d') c := by
  unfold psi
  rw [← ee_neg, ← ee_add]; congr 2
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply, Int.cast_sub]; ring

private lemma psi_prod (γ : Fin k → ℝ) (d c : Fin k → ℤ) :
    psi γ d c = ∏ j, ee ((γ j * d j) * c j) := by
  unfold psi; rw [ee_sum]

/-- The box sum of the bilinear phase factors over coordinates. -/
private lemma sum_box_psi (γ : Fin k → ℝ) (X : Fin k → ℕ) (d : Fin k → ℤ) :
    ∑ c ∈ Fintype.piFinset (fun j => Icc (1 : ℤ) (X j)), psi γ d c =
      ∏ j, ∑ c ∈ Icc (1 : ℤ) (X j), ee ((γ j * d j) * c) := by
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun c _ => psi_prod γ d c

end

section

variable {k : ℕ}

private lemma group_diff {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → Fin k → ℤ)
    (F : (Fin k → ℤ) → ℝ) (hF : ∀ d, 0 ≤ F d) (D : Finset (Fin k → ℤ))
    (hD : ∀ x ∈ S, ∀ y ∈ S, v x - v y ∈ D) :
    ∑ x ∈ S, ∑ y ∈ S, F (v x - v y) ≤ (wc k S S v v : ℝ) * ∑ d ∈ D, F d := by
  classical
  rw [← Finset.sum_product']
  have hmaps : ∀ q ∈ S ×ˢ S, v q.1 - v q.2 ∈ D := fun q hq => by
    rw [mem_product] at hq; exact hD _ hq.1 _ hq.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have hc : (#((S ×ˢ S).filter fun q => v q.1 - v q.2 = d) : ℝ) ≤ wc k S S v v := by
    have := wc_add_le S v d
    have e : #((S ×ˢ S).filter fun q => v q.1 - v q.2 = d) = wc k S S v (fun x => v x + d) := by
      unfold wc
      congr 1
      refine Finset.filter_congr fun q _ => ?_
      constructor
      · intro h; rw [← h]; abel_nf
      · intro h; simp only at h; rw [h]; exact add_sub_cancel_left _ _
    rw [e]; exact_mod_cast this
  calc ∑ q ∈ S ×ˢ S with v q.1 - v q.2 = d, F (v q.1 - v q.2)
      = ∑ q ∈ S ×ˢ S with v q.1 - v q.2 = d, F d :=
        Finset.sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2]
    _ = (#((S ×ˢ S).filter fun q => v q.1 - v q.2 = d) : ℝ) * F d := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (wc k S S v v : ℝ) * F d := mul_le_mul_of_nonneg_right hc (hF d)

private lemma Vpow_eq (γ : Fin k → ℝ) (B : Finset ℤ) (ε : ℤ → ℂ) (s : ℕ) (c : Fin k → ℤ) :
    (∑ b ∈ B, ε b * psi γ (pv k b) c) ^ s =
      ∑ b ∈ Fintype.piFinset (fun _ : Fin s => B), (∏ i, ε (b i)) * psi γ (ps k b) c := by
  rw [show (∑ b ∈ B, ε b * psi γ (pv k b) c) ^ s =
      ∏ _i : Fin s, ∑ b ∈ B, ε b * psi γ (pv k b) c by simp, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib, ps, psi_sum_left]

private lemma box_bound (γ : Fin k → ℝ) (X K : Fin k → ℕ) (s M2 : ℕ) (ε : ℤ → ℂ)
    (hε : ∀ b, ‖ε b‖ ≤ 1) (hK : ∀ j : Fin k, s * M2 ^ (j.val + 1) ≤ K j) :
    ∑ c ∈ Fintype.piFinset (fun j => Icc (1 : ℤ) (X j)),
        ‖∑ b ∈ Icc (1 : ℤ) M2, ε b * psi γ (pv k b) c‖ ^ (2 * s) ≤
      (JJ k s (Icc 1 (M2 : ℤ)) : ℝ) * ∏ j, ∑ d ∈ Icc (-(K j : ℤ)) (K j),
        ‖∑ c ∈ Icc (1 : ℤ) (X j), ee ((γ j * d) * c)‖ := by
  classical
  set B := Icc (1 : ℤ) M2
  set Bs := Fintype.piFinset (fun _ : Fin s => B)
  set Box := Fintype.piFinset (fun j => Icc (1 : ℤ) (X j))
  set G : Fin k → ℤ → ℂ := fun j d => ∑ c ∈ Icc (1 : ℤ) (X j), ee ((γ j * d) * c)
  set E : (Fin s → ℤ) → ℂ := fun b => ∏ i, ε (b i)
  have hE : ∀ b, ‖E b‖ ≤ 1 := by
    intro b; simp only [E, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hε _)
  -- complex identity for the box sum of `‖V c‖ ^ (2 s)`
  have hid : ((∑ c ∈ Box, ‖∑ b ∈ B, ε b * psi γ (pv k b) c‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ b ∈ Bs, ∑ b' ∈ Bs, E b * conj (E b') * ∏ j, G j ((ps k b - ps k b') j) := by
    push_cast
    have h1 : ∀ c, (‖∑ b ∈ B, ε b * psi γ (pv k b) c‖ : ℂ) ^ (2 * s) =
        ∑ b ∈ Bs, ∑ b' ∈ Bs, E b * conj (E b') * psi γ (ps k b - ps k b') c := by
      intro c
      rw [pow_mul, ← Complex.mul_conj', mul_pow, ← map_pow, Vpow_eq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [map_mul, ← psi_mul_conj]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.mul_sum, sum_box_psi]
  have hnorm : (∑ c ∈ Box, ‖∑ b ∈ B, ε b * psi γ (pv k b) c‖ ^ (2 * s) : ℝ) ≤
      ∑ b ∈ Bs, ∑ b' ∈ Bs, ∏ j, ‖G j ((ps k b - ps k b') j)‖ := by
    have h0 : (0 : ℝ) ≤ ∑ c ∈ Box, ‖∑ b ∈ B, ε b * psi γ (pv k b) c‖ ^ (2 * s) := by positivity
    have e0 : (∑ c ∈ Box, ‖∑ b ∈ B, ε b * psi γ (pv k b) c‖ ^ (2 * s) : ℝ) =
        ‖((∑ c ∈ Box, ‖∑ b ∈ B, ε b * psi γ (pv k b) c‖ ^ (2 * s) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg h0]
    rw [e0, hid]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b' _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖E b‖ * ‖E b'‖ * ‖∏ j, G j ((ps k b - ps k b') j)‖ ≤
          1 * 1 * ‖∏ j, G j ((ps k b - ps k b') j)‖ := by
          gcongr
          · exact hE b
          · exact hE b'
      _ = _ := by rw [norm_prod]; ring
  refine hnorm.trans ?_
  set D := Fintype.piFinset (fun j => Icc (-(K j : ℤ)) (K j))
  have hD : ∀ x ∈ Bs, ∀ y ∈ Bs, ps k x - ps k y ∈ D := by
    intro x hx y hy
    simp only [D, Fintype.mem_piFinset, mem_Icc]
    intro j
    have hb : ∀ z ∈ Bs, 0 ≤ ps k z j ∧ ps k z j ≤ s * M2 ^ (j.val + 1) := by
      intro z hz
      simp only [Bs, B, Fintype.mem_piFinset, mem_Icc] at hz
      rw [ps_apply]
      unfold P
      constructor
      · exact Finset.sum_nonneg fun i _ => pow_nonneg (by linarith [(hz i).1]) _
      · calc ∑ i, z i ^ (j.val + 1) ≤ ∑ _i : Fin s, (M2 : ℤ) ^ (j.val + 1) :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith [(hz i).1]) (hz i).2 _
          _ = s * M2 ^ (j.val + 1) := by simp
    have h1 := hb x hx
    have h2 := hb y hy
    have h3 : (s : ℤ) * M2 ^ (j.val + 1) ≤ K j := by exact_mod_cast hK j
    simp only [Pi.sub_apply]
    constructor <;> linarith
  have hg := group_diff Bs (ps k) (fun d => ∏ j, ‖G j (d j)‖)
    (fun d => Finset.prod_nonneg fun j _ => norm_nonneg _) D hD
  refine le_trans (le_of_eq ?_) (hg.trans (le_of_eq ?_))
  · rfl
  · rw [Finset.prod_univ_sum]; rfl

end

section

variable {k : ℕ}

private lemma norm_pow_sum_le' {κ : Type*} (T : Finset κ) (z : κ → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    ‖∑ c ∈ T, z c‖ ^ m ≤ (#T : ℝ) ^ (m - 1) * ∑ c ∈ T, ‖z c‖ ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [show n + 1 - 1 = n by omega]
  calc ‖∑ c ∈ T, z c‖ ^ (n + 1) ≤ (∑ c ∈ T, ‖z c‖) ^ (n + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ _ := pow_sum_le_card_mul_sum_pow (fun _ _ => norm_nonneg _) n

private lemma exists_phase (w : ℂ) : ∃ ε : ℂ, ‖ε‖ ≤ 1 ∧ ε * w = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · exact ⟨0, by simp, by simp [hw]⟩
  · refine ⟨conj w / (‖w‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 hw)]
    · have h0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj', sq, mul_div_assoc, div_self h0, mul_one]

private lemma core (γ : Fin k → ℝ) (M1 M2 r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ‖∑ a ∈ Icc (1 : ℤ) M1, ∑ b ∈ Icc (1 : ℤ) M2,
        ee (∑ j : Fin k, γ j * (((a * b : ℤ) : ℝ) ^ (j.val + 1)))‖ ^ (2 * r * s) ≤
      (M2 : ℝ) ^ (2 * s * (r - 1)) * (M1 : ℝ) ^ (r * (2 * s - 2)) *
        JJ k r (Icc 1 (M1 : ℤ)) * JJ k s (Icc 1 (M2 : ℤ)) *
        ∏ j : Fin k, ∑ d ∈ Icc (-((s * M2 ^ (j.val + 1) : ℕ) : ℤ)) ((s * M2 ^ (j.val + 1) : ℕ) : ℤ),
          ‖∑ c ∈ Icc (1 : ℤ) ((r * M1 ^ (j.val + 1) : ℕ) : ℤ), ee ((γ j * d) * c)‖ := by
  classical
  set A := Icc (1 : ℤ) M1
  set B := Icc (1 : ℤ) M2
  set As := Fintype.piFinset (fun _ : Fin r => A)
  set z : ℤ → ℂ := fun b => ∑ a ∈ A, psi γ (pv k b) (pv k a)
  have hU : ∑ a ∈ A, ∑ b ∈ B, ee (∑ j : Fin k, γ j * (((a * b : ℤ) : ℝ) ^ (j.val + 1))) =
      ∑ b ∈ B, z b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    unfold psi pv
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hU]
  -- the phases
  have hph : ∀ b, ∃ ε : ℂ, ‖ε‖ ≤ 1 ∧ ε * z b ^ r = (‖z b ^ r‖ : ℂ) := fun b => exists_phase _
  choose ε hε1 hε2 using hph
  set V : (Fin k → ℤ) → ℂ := fun c => ∑ b ∈ B, ε b * psi γ (pv k b) c
  have hzr : ∀ b, z b ^ r = ∑ a ∈ As, psi γ (pv k b) (ps k a) := by
    intro b
    rw [show z b ^ r = ∏ _i : Fin r, ∑ a ∈ A, psi γ (pv k b) (pv k a) by simp [z],
      Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ps, psi_sum_right]
  -- step 2
  have h2 : ‖∑ b ∈ B, z b‖ ^ r ≤ (M2 : ℝ) ^ (r - 1) * ∑ b ∈ B, ‖z b‖ ^ r := by
    have := norm_pow_sum_le' B z hr
    rwa [show (#B : ℝ) = M2 by simp [B]] at this
  -- step 3
  have h3 : ∑ b ∈ B, ‖z b‖ ^ r ≤ ∑ a ∈ As, ‖V (ps k a)‖ := by
    have e1 : ((∑ b ∈ B, ‖z b‖ ^ r : ℝ) : ℂ) = ∑ a ∈ As, V (ps k a) := by
      rw [Complex.ofReal_sum]
      simp_rw [← norm_pow]
      simp_rw [← hε2, hzr, Finset.mul_sum]
      rw [Finset.sum_comm]
    have e2 : (∑ b ∈ B, ‖z b‖ ^ r : ℝ) = ‖∑ a ∈ As, V (ps k a)‖ := by
      rw [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e2]
    exact norm_sum_le _ _
  -- step 4 (Hölder)
  set Img := As.image (ps k)
  set x : (Fin k → ℤ) → ℝ := fun c => ‖V c‖
  have hAs : (#As : ℝ) = (M1 : ℝ) ^ r := by simp [As, A]
  have h4 : (∑ a ∈ As, x (ps k a)) ^ (2 * s) ≤ (M1 : ℝ) ^ (r * (2 * s - 2)) *
      JJ k r A * ∑ c ∈ Img, x c ^ (2 * s) := by
    have j1 : (∑ a ∈ As, x (ps k a)) ^ s ≤ (#As : ℝ) ^ (s - 1) * ∑ a ∈ As, x (ps k a) ^ s := by
      obtain ⟨n, hn⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
      rw [hn, show n + 1 - 1 = n by omega]
      exact pow_sum_le_card_mul_sum_pow (fun _ _ => norm_nonneg _) n
    have j2 : ∑ a ∈ As, x (ps k a) ^ s = ∑ c ∈ Img, (fib As (ps k) c : ℝ) * x c ^ s := by
      have := Finset.sum_comp (s := As) (fun c => x c ^ s) (ps k)
      rw [this]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [nsmul_eq_mul]; rfl
    have j3 : (∑ c ∈ Img, (fib As (ps k) c : ℝ) * x c ^ s) ^ 2 ≤
        (∑ c ∈ Img, (fib As (ps k) c : ℝ) ^ 2) * ∑ c ∈ Img, (x c ^ s) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have j4 : (∑ c ∈ Img, (fib As (ps k) c : ℝ) ^ 2) = JJ k r A := by
      have := wc_eq_sum (k := k) As As (ps k) (ps k) Img (fun a ha => mem_image_of_mem _ ha)
      unfold JJ
      rw [this]; push_cast; simp [sq]
    have hx0 : 0 ≤ ∑ a ∈ As, x (ps k a) := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc (∑ a ∈ As, x (ps k a)) ^ (2 * s) = ((∑ a ∈ As, x (ps k a)) ^ s) ^ 2 := by ring
      _ ≤ ((#As : ℝ) ^ (s - 1) * ∑ a ∈ As, x (ps k a) ^ s) ^ 2 :=
          pow_le_pow_left₀ (by positivity) j1 2
      _ = (#As : ℝ) ^ (2 * (s - 1)) * (∑ c ∈ Img, (fib As (ps k) c : ℝ) * x c ^ s) ^ 2 := by
          rw [j2]; ring
      _ ≤ (#As : ℝ) ^ (2 * (s - 1)) * ((∑ c ∈ Img, (fib As (ps k) c : ℝ) ^ 2) *
            ∑ c ∈ Img, (x c ^ s) ^ 2) := mul_le_mul_of_nonneg_left j3 (by positivity)
      _ = _ := by
          rw [j4, hAs, ← pow_mul]
          rw [show 2 * (s - 1) = 2 * s - 2 by omega]
          simp_rw [← pow_mul]; ring_nf
  -- step 5
  set Box := Fintype.piFinset (fun j : Fin k => Icc (1 : ℤ) ((r * M1 ^ (j.val + 1) : ℕ) : ℤ))
  have h5 : ∑ c ∈ Img, x c ^ (2 * s) ≤ ∑ c ∈ Box, x c ^ (2 * s) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro c hc
    simp only [Img, mem_image] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    simp only [As, A, Fintype.mem_piFinset, mem_Icc] at ha
    simp only [Box, Fintype.mem_piFinset, mem_Icc]
    intro j
    rw [ps_apply]; unfold P
    constructor
    · calc (1 : ℤ) ≤ ∑ _i : Fin r, (1 : ℤ) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            exact_mod_cast hr
        _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_pow₀ (ha i).1
    · calc ∑ i, a i ^ (j.val + 1) ≤ ∑ _i : Fin r, (M1 : ℤ) ^ (j.val + 1) :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith [(ha i).1]) (ha i).2 _
        _ = _ := by simp
  -- step 6
  have h6 := box_bound γ (fun j => r * M1 ^ (j.val + 1)) (fun j => s * M2 ^ (j.val + 1)) s M2 ε
    hε1 (fun j => le_rfl)
  -- combine
  have hz0 : 0 ≤ ∑ b ∈ B, ‖z b‖ ^ r := by positivity
  calc ‖∑ b ∈ B, z b‖ ^ (2 * r * s) = (‖∑ b ∈ B, z b‖ ^ r) ^ (2 * s) := by ring
    _ ≤ ((M2 : ℝ) ^ (r - 1) * ∑ b ∈ B, ‖z b‖ ^ r) ^ (2 * s) :=
        pow_le_pow_left₀ (by positivity) h2 _
    _ ≤ ((M2 : ℝ) ^ (r - 1) * ∑ a ∈ As, x (ps k a)) ^ (2 * s) := by gcongr
    _ = (M2 : ℝ) ^ (2 * s * (r - 1)) * (∑ a ∈ As, x (ps k a)) ^ (2 * s) := by
        rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ (M2 : ℝ) ^ (2 * s * (r - 1)) * ((M1 : ℝ) ^ (r * (2 * s - 2)) *
          JJ k r A * ∑ c ∈ Img, x c ^ (2 * s)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ (M2 : ℝ) ^ (2 * s * (r - 1)) * ((M1 : ℝ) ^ (r * (2 * s - 2)) *
          JJ k r A * ∑ c ∈ Box, x c ^ (2 * s)) := by gcongr
    _ ≤ (M2 : ℝ) ^ (2 * s * (r - 1)) * ((M1 : ℝ) ^ (r * (2 * s - 2)) *
          JJ k r A * ((JJ k s B : ℝ) * ∏ j : Fin k, ∑ d ∈ Icc (-((s * M2 ^ (j.val + 1) : ℕ) : ℤ))
            ((s * M2 ^ (j.val + 1) : ℕ) : ℤ),
            ‖∑ c ∈ Icc (1 : ℤ) ((r * M1 ^ (j.val + 1) : ℕ) : ℤ), ee ((γ j * d) * c)‖)) := by
        gcongr
    _ = _ := by ring

end

private lemma shift_le (N R h : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ Ioc N R, f n - ∑ n ∈ Ioc N R, f (n + h)‖ ≤ 2 * h := by
  classical
  have e : ∑ n ∈ Ioc N R, f (n + h) = ∑ m ∈ Ioc (N + h) (R + h), f m := by
    refine Finset.sum_nbij' (fun n => n + h) (fun m => m - h) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Ioc] at hn ⊢; omega
    · intro m hm; simp only [mem_Ioc] at hm ⊢; omega
    · intro n _; simp
    · intro m hm; simp only [mem_Ioc] at hm; show m - h + h = m; omega
    · intro n _; rfl
  rw [e, ← Finset.sum_sdiff_sub_sum_sdiff]
  have h1 : Ioc N R \ Ioc (N + h) (R + h) ⊆ Ioc N (N + h) := by
    intro n hn; simp only [mem_sdiff, mem_Ioc] at hn ⊢; omega
  have h2 : Ioc (N + h) (R + h) \ Ioc N R ⊆ Ioc R (R + h) := by
    intro n hn; simp only [mem_sdiff, mem_Ioc] at hn ⊢; omega
  have hb : ∀ s : Finset ℕ, ‖∑ n ∈ s, f n‖ ≤ #s := fun s => by
    calc ‖∑ n ∈ s, f n‖ ≤ ∑ n ∈ s, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ s, (1 : ℝ) := Finset.sum_le_sum fun n _ => hf n
      _ = #s := by simp
  calc ‖∑ n ∈ Ioc N R \ Ioc (N + h) (R + h), f n - ∑ n ∈ Ioc (N + h) (R + h) \ Ioc N R, f n‖
      ≤ ‖∑ n ∈ Ioc N R \ Ioc (N + h) (R + h), f n‖ +
          ‖∑ n ∈ Ioc (N + h) (R + h) \ Ioc N R, f n‖ := norm_sub_le _ _
    _ ≤ #(Ioc N (N + h)) + #(Ioc R (R + h)) := by
        gcongr
        · exact (hb _).trans (by exact_mod_cast card_le_card h1)
        · exact (hb _).trans (by exact_mod_cast card_le_card h2)
    _ = 2 * h := by simp; ring

private lemma shift_avg (N R M1 M2 : ℕ) (hM1 : 1 ≤ M1) (hM2 : 1 ≤ M2) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ Ioc N R, f n‖ ≤ (1 / ((M1 : ℝ) * M2)) *
      ∑ n ∈ Ioc N R, ‖∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, f (n + a * b)‖ + 2 * M1 * M2 := by
  set S := ∑ n ∈ Ioc N R, f n
  have hM : (0 : ℝ) < (M1 : ℝ) * M2 := by positivity
  have key : ((M1 : ℂ) * M2) * S = ∑ n ∈ Ioc N R, ∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, f (n + a * b) +
      ∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, (S - ∑ n ∈ Ioc N R, f (n + a * b)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [Finset.sum_comm (s := Ioc N R)]
    simp_rw [Finset.sum_comm (s := Ioc N R) (t := Icc 1 M2)]
    push_cast; ring
  have hb2 : ‖∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, (S - ∑ n ∈ Ioc N R, f (n + a * b))‖ ≤
      (M1 : ℝ) * M2 * (2 * M1 * M2) := by
    calc _ ≤ ∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, ‖S - ∑ n ∈ Ioc N R, f (n + a * b)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ _a ∈ Icc 1 M1, ∑ _b ∈ Icc 1 M2, (2 * M1 * M2 : ℝ) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          refine (shift_le N R (a * b) f hf).trans ?_
          simp only [mem_Icc] at ha hb
          have : (a * b : ℕ) ≤ M1 * M2 := Nat.mul_le_mul ha.2 hb.2
          have h' : (a : ℝ) * b ≤ M1 * M2 := by exact_mod_cast this
          push_cast
          linarith
      _ = _ := by simp; ring
  have hnorm : (M1 : ℝ) * M2 * ‖S‖ ≤ ∑ n ∈ Ioc N R,
      ‖∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, f (n + a * b)‖ + (M1 : ℝ) * M2 * (2 * M1 * M2) := by
    have := congrArg norm key
    rw [norm_mul] at this
    have e : ‖((M1 : ℂ) * M2)‖ = (M1 : ℝ) * M2 := by
      rw [norm_mul]; simp
    rw [e] at this
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) hb2)
  rw [div_mul_eq_mul_div, one_mul, div_add' _ _ _ hM.ne', le_div_iff₀ hM]
  linarith

/-- For `n > 0`, the `h ^ (j + 1)` Taylor coefficient of `-(t / (2 * π)) * log (n + h)` at
`h = 0` (returns `0` at `n = 0` by totalized division). -/
private noncomputable def gam (t : ℝ) (n : ℕ) (j : ℕ) : ℝ :=
  (-1) ^ (j + 1) * t / (2 * Real.pi * (j + 1) * (n : ℝ) ^ (j + 1))

private lemma natCast_cpow_eq (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * I) = Complex.exp (I * ((-t * Real.log n : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
    ← Complex.ofReal_log (by positivity)]
  congr 1; push_cast; ring

private lemma norm_exp_I_sub_exp_I (θ φ : ℝ) :
    ‖Complex.exp (I * θ) - Complex.exp (I * φ)‖ ≤ |θ - φ| := by
  have e : Complex.exp (I * θ) - Complex.exp (I * φ) =
      Complex.exp (I * φ) * (Complex.exp (I * ((θ - φ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

private lemma taylor_step (t : ℝ) (ht : 0 ≤ t) (n h k : ℕ) (hn : 0 < n) (hh : 2 * h ≤ n) :
    ‖((n + h : ℕ) : ℂ) ^ (-(t : ℂ) * I) - (n : ℂ) ^ (-(t : ℂ) * I) *
        ee (∑ j : Fin k, gam t n j.val * (h : ℝ) ^ (j.val + 1))‖ ≤
      2 * t * ((h : ℝ) / n) ^ (k + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := (h : ℝ) / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hn0]; have : (2 * h : ℝ) ≤ n := by exact_mod_cast hh
    linarith
  set Px : ℝ := ∑ i ∈ range k, (-1) ^ i * x ^ (i + 1) / (i + 1)
  -- the phase of `ee`
  have hphase : 2 * Real.pi * ∑ j : Fin k, gam t n j.val * (h : ℝ) ^ (j.val + 1) = -t * Px := by
    rw [Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => 2 * Real.pi * (gam t n j * (h : ℝ) ^ (j + 1))) k,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold gam
    rw [hx, div_pow]
    field_simp
    ring
  have hlog : Real.log ((n + h : ℕ) : ℝ) = Real.log n + Real.log (1 + x) := by
    rw [← Real.log_mul hn0.ne' (by linarith)]
    congr 1; rw [hx]; push_cast; field_simp
  have hT : |Real.log (1 + x) - Px| ≤ 2 * x ^ (k + 1) := by
    have h1 := Real.abs_log_sub_add_sum_range_le (x := -x)
      (by rw [abs_neg, abs_of_nonneg hx0]; linarith) k
    rw [abs_neg, abs_of_nonneg hx0, sub_neg_eq_add] at h1
    have e : ∑ i ∈ range k, (-x) ^ (i + 1) / (i + 1) = -Px := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_pow, pow_succ (-1 : ℝ)]; ring
    rw [e, add_comm, ← sub_eq_add_neg] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx0 (k + 1)]
  rw [natCast_cpow_eq (n + h) (by omega), natCast_cpow_eq n hn, ee_eq]
  rw [← Complex.exp_add]
  have e1 : I * ((-t * Real.log n : ℝ) : ℂ) + I * ((2 * Real.pi * ∑ j : Fin k,
      gam t n j.val * (h : ℝ) ^ (j.val + 1) : ℝ) : ℂ) =
        I * ((-t * Real.log n + -t * Px : ℝ) : ℂ) := by
    rw [hphase]; push_cast; ring
  rw [e1]
  refine (norm_exp_I_sub_exp_I _ _).trans ?_
  rw [hlog]
  calc |-t * (Real.log n + Real.log (1 + x)) - (-t * Real.log n + -t * Px)|
      = t * |Real.log (1 + x) - Px| := by
        rw [show -t * (Real.log n + Real.log (1 + x)) - (-t * Real.log n + -t * Px) =
          -t * (Real.log (1 + x) - Px) by ring, abs_mul, abs_neg, abs_of_nonneg ht]
    _ ≤ t * (2 * x ^ (k + 1)) := mul_le_mul_of_nonneg_left hT ht
    _ = _ := by ring

private lemma sum_Icc_natCast (M : ℕ) (F : ℤ → ℂ) :
    ∑ a ∈ Icc 1 M, F (a : ℤ) = ∑ a ∈ Icc (1 : ℤ) M, F a := by
  refine Finset.sum_nbij' (fun a => (a : ℤ)) (fun a => a.toNat) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_Icc] at ha ⊢; omega
  · intro a ha; simp only [mem_Icc] at ha ⊢; omega
  · intro a _; simp
  · intro a ha; simp only [mem_Icc] at ha; show ((a.toNat : ℕ) : ℤ) = a; omega
  · intro a _; rfl

private lemma per_n (t : ℝ) (ht : 0 ≤ t) (N n M1 M2 k : ℕ) (hN1 : 1 ≤ N) (hN : N < n)
    (hMN : 2 * (M1 * M2) ≤ N) :
    ‖∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, ((n + a * b : ℕ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤
      ‖∑ a ∈ Icc (1 : ℤ) M1, ∑ b ∈ Icc (1 : ℤ) M2,
          ee (∑ j : Fin k, gam t n j.val * (((a * b : ℤ) : ℝ) ^ (j.val + 1)))‖ +
        (M1 : ℝ) * M2 * (2 * t * (((M1 * M2 : ℕ) : ℝ) / N) ^ (k + 1)) := by
  have hn : 0 < n := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set E := (n : ℂ) ^ (-(t : ℂ) * I)
  have hE : ‖E‖ = 1 := by
    simp only [E]; rw [natCast_cpow_eq n hn]; exact Complex.norm_exp_I_mul_ofReal _
  set G : ℕ → ℕ → ℂ := fun a b =>
    ee (∑ j : Fin k, gam t n j.val * (((a * b : ℕ) : ℝ) ^ (j.val + 1)))
  have herr : ∀ a ∈ Icc 1 M1, ∀ b ∈ Icc 1 M2,
      ‖((n + a * b : ℕ) : ℂ) ^ (-(t : ℂ) * I) - E * G a b‖ ≤
        2 * t * (((M1 * M2 : ℕ) : ℝ) / N) ^ (k + 1) := by
    intro a ha b hb
    simp only [mem_Icc] at ha hb
    have hab : a * b ≤ M1 * M2 := Nat.mul_le_mul ha.2 hb.2
    have h1 := taylor_step t ht n (a * b) k hn (by omega)
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    rw [div_le_div_iff₀ (by exact_mod_cast hn) hN0]
    have e1 : ((a * b : ℕ) : ℝ) ≤ ((M1 * M2 : ℕ) : ℝ) := by exact_mod_cast hab
    have e2 : (N : ℝ) ≤ n := by exact_mod_cast hN.le
    nlinarith [Nat.cast_nonneg (α := ℝ) (a * b)]
  have hsplit : ∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, ((n + a * b : ℕ) : ℂ) ^ (-(t : ℂ) * I) =
      E * (∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, G a b) +
        ∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, (((n + a * b : ℕ) : ℂ) ^ (-(t : ℂ) * I) - E * G a b) := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]; ring
  have hZ : ∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2, G a b = ∑ a ∈ Icc (1 : ℤ) M1, ∑ b ∈ Icc (1 : ℤ) M2,
      ee (∑ j : Fin k, gam t n j.val * (((a * b : ℤ) : ℝ) ^ (j.val + 1))) := by
    rw [← sum_Icc_natCast M1 (fun a => ∑ b ∈ Icc (1 : ℤ) M2,
      ee (∑ j : Fin k, gam t n j.val * (((a * b : ℤ) : ℝ) ^ (j.val + 1))))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_Icc_natCast M2 (fun b => ee (∑ j : Fin k, gam t n j.val *
      ((((a : ℕ) : ℤ) * b : ℤ) : ℝ) ^ (j.val + 1)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [G]; push_cast; rfl
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, hE, one_mul, hZ]
  · calc _ ≤ ∑ a ∈ Icc 1 M1, ∑ b ∈ Icc 1 M2,
          ‖((n + a * b : ℕ) : ℂ) ^ (-(t : ℂ) * I) - E * G a b‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ _a ∈ Icc 1 M1, ∑ _b ∈ Icc 1 M2, 2 * t * (((M1 * M2 : ℕ) : ℝ) / N) ^ (k + 1) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => herr a ha b hb
      _ = _ := by simp; ring

private lemma norm_geom_neg (X : ℕ) (θ : ℝ) :
    ‖∑ c ∈ Icc (1 : ℤ) X, ee ((-θ) * c)‖ = ‖∑ c ∈ Icc (1 : ℤ) X, ee (θ * c)‖ := by
  have : ∑ c ∈ Icc (1 : ℤ) X, ee ((-θ) * c) =
      (starRingEnd ℂ) (∑ c ∈ Icc (1 : ℤ) X, ee (θ * c)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ee_neg]; congr 2; ring
  rw [this, Complex.norm_conj]

private lemma w_le (K X : ℕ) (γ : ℝ) (hγ : γ ≠ 0) (hX : 1 ≤ X) :
    ∑ d ∈ Icc (-(K : ℤ)) (K : ℤ), ‖∑ c ∈ Icc (1 : ℤ) X, ee ((γ * d) * c)‖ ≤
      (Nat.log 2 X + 2) * (4 * K + 4 / |γ|) + 8 * X * (K * |γ| + 1) := by
  rcases lt_or_gt_of_ne hγ with h | h
  · have e : ∀ d : ℤ, ‖∑ c ∈ Icc (1 : ℤ) X, ee ((γ * d) * c)‖ =
        ‖∑ c ∈ Icc (1 : ℤ) X, ee ((|γ| * d) * c)‖ := by
      intro d
      rw [abs_of_neg h, ← norm_geom_neg]; congr 2; ext c; congr 2; ring
    simp_rw [e]
    exact sum_geom_dyadic K X |γ| (abs_pos.2 hγ) hX
  · rw [abs_of_pos h]; exact sum_geom_dyadic K X γ h hX

private lemma w_le_triv (K X : ℕ) (γ : ℝ) :
    ∑ d ∈ Icc (-(K : ℤ)) (K : ℤ), ‖∑ c ∈ Icc (1 : ℤ) X, ee ((γ * d) * c)‖ ≤ (2 * K + 1) * X := by
  calc _ ≤ ∑ _d ∈ Icc (-(K : ℤ)) (K : ℤ), (X : ℝ) :=
        Finset.sum_le_sum fun d _ => norm_geom_le_card X _
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc,
          show (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        push_cast; ring

private lemma abs_gam (t : ℝ) (ht : 0 < t) (n j : ℕ) (hn : 0 < n) :
    |gam t n j| = t / (2 * Real.pi * (j + 1) * (n : ℝ) ^ (j + 1)) := by
  unfold gam
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos ht,
    abs_of_pos (by positivity)]

private lemma gam_ne_zero (t : ℝ) (ht : 0 < t) (n j : ℕ) (hn : 0 < n) : gam t n j ≠ 0 := by
  intro h
  have := abs_gam t ht n j hn
  rw [h, abs_zero] at this
  have : 0 < t / (2 * Real.pi * (j + 1) * (n : ℝ) ^ (j + 1)) := by positivity
  linarith

private lemma natLog_le (X : ℕ) (hX : 1 ≤ X) : (Nat.log 2 X : ℝ) ≤ 2 * Real.log X := by
  have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 X) ≤ X := by exact_mod_cast h1
  have h3 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]

private lemma log_factor (N s M e : ℕ) (hN0 : (1 : ℝ) < N) (hs : 1 ≤ s) (he : 1 ≤ e) (hM1 : 1 ≤ M)
    (hMN : (M : ℝ) ≤ N) :
    (Nat.log 2 (s * M ^ e) : ℝ) + 2 ≤ 4 * s * e * (1 + Real.log N) := by
  have hX1 : 1 ≤ s * M ^ e := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hlogN : 0 < Real.log N := Real.log_pos hN0
  have h1 := natLog_le (s * M ^ e) hX1
  have hXle : ((s * M ^ e : ℕ) : ℝ) ≤ s * (N : ℝ) ^ e := by
    push_cast
    have : (M : ℝ) ^ e ≤ (N : ℝ) ^ e := pow_le_pow_left₀ (by positivity) hMN e
    gcongr
  have h2 : Real.log ((s * M ^ e : ℕ) : ℝ) ≤ Real.log s + e * Real.log N := by
    calc Real.log ((s * M ^ e : ℕ) : ℝ) ≤ Real.log (s * (N : ℝ) ^ e) :=
          Real.log_le_log (by exact_mod_cast hX1) hXle
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h3 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h4 : 2 * (s : ℝ) + 2 ≤ 4 * s * e := by nlinarith
  have h5 : 2 * (e : ℝ) * Real.log N ≤ 4 * s * e * Real.log N := by
    have : 0 ≤ (e : ℝ) * Real.log N := by positivity
    nlinarith
  linarith

private lemma rho_alg (L2 s e g a b P L E2 E8 : ℝ) (hs : 1 ≤ s) (he : 1 ≤ e) (hL : 0 ≤ L)
    (hP : 0 ≤ P) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hE2 : E2 ≤ E8)
    (hE8 : 1 ≤ E8) (hLL : L2 + 2 ≤ 4 * s * e * (1 + L)) (ha : a ≤ E2 * P)
    (hb : b ≤ 2 * Real.pi * e * E8 * P) (hg : g ≤ P) :
    (L2 + 2) * (4 * s * a + 4 * b) + 8 * s ^ 2 * g + 8 * s * a ≤
      256 * s ^ 2 * e ^ 2 * E8 * (1 + L) * P := by
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hb' : b ≤ 8 * e * E8 * P := by
    have : 2 * Real.pi * e * E8 * P ≤ 8 * e * E8 * P := by
      have h1 : 0 ≤ e * E8 * P := by positivity
      nlinarith
    linarith
  have ha' : a ≤ E8 * P := ha.trans (mul_le_mul_of_nonneg_right hE2 hP)
  set Q := (1 + L) * P * E8
  have hQ0 : 0 ≤ Q := by positivity
  have hPQ : P ≤ Q := by
    have : 1 * P * 1 ≤ (1 + L) * P * E8 := by gcongr; linarith
    simpa [Q] using this
  have h8PQ : E8 * P ≤ Q := by
    have : 1 * P * E8 ≤ (1 + L) * P * E8 := by gcongr; linarith
    simp only [Q]; linarith
  have hse : 0 ≤ s * e := by positivity
  -- term by term
  have t1 : (L2 + 2) * (4 * s * a + 4 * b) ≤
      (4 * s * e * (1 + L)) * (4 * s * (E8 * P) + 4 * (8 * e * E8 * P)) := by
    gcongr
  have t2 : 8 * s ^ 2 * g ≤ 8 * s ^ 2 * e ^ 2 * Q := by
    have h1 : (1 : ℝ) ≤ e ^ 2 := one_le_pow₀ he
    calc 8 * s ^ 2 * g ≤ 8 * s ^ 2 * 1 * P := by nlinarith
      _ ≤ 8 * s ^ 2 * e ^ 2 * Q := by gcongr
  have t3 : 8 * s * a ≤ 8 * s ^ 2 * e ^ 2 * Q := by
    have h1 : s ≤ s ^ 2 * e ^ 2 := by
      have h2 : s ≤ s ^ 2 := by nlinarith
      have h3 : (1 : ℝ) ≤ e ^ 2 := one_le_pow₀ he
      nlinarith
    calc 8 * s * a ≤ 8 * s * (E8 * P) := by gcongr
      _ ≤ 8 * (s ^ 2 * e ^ 2) * Q := by gcongr
      _ = _ := by ring
  have t4 : (4 * s * e * (1 + L)) * (4 * s * (E8 * P) + 4 * (8 * e * E8 * P)) =
      Q * (16 * s ^ 2 * e + 128 * s * e ^ 2) := by simp only [Q]; ring
  have t5 : Q * (16 * s ^ 2 * e + 128 * s * e ^ 2) ≤ Q * (240 * s ^ 2 * e ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hQ0
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ s ^ 2) (by linarith : (0 : ℝ) ≤ e - 1),
      mul_nonneg (by positivity : (0 : ℝ) ≤ e ^ 2) (by linarith : (0 : ℝ) ≤ s - 1)]
  have t6 : 256 * s ^ 2 * e ^ 2 * E8 * (1 + L) * P = Q * (256 * s ^ 2 * e ^ 2) := by
    simp only [Q]; ring
  rw [t6]
  nlinarith

private lemma rho_bound (t : ℝ) (N n s M e : ℕ) (hN : 1024 ≤ N) (ht : 1 < t) (hn1 : N < n)
    (hn2 : n ≤ 2 * N) (hs : 1 ≤ s) (he : 1 ≤ e) (hM1 : 1 ≤ M)
    (hMlo : (N : ℝ) ^ ((9 : ℝ) / 20) ≤ 2 * M) (hMhi : (M : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 20)) :
    (∑ d ∈ Icc (-((s * M ^ e : ℕ) : ℤ)) ((s * M ^ e : ℕ) : ℤ),
        ‖∑ c ∈ Icc (1 : ℤ) ((s * M ^ e : ℕ) : ℤ), ee ((gam t n (e - 1) * d) * c)‖) /
        (M : ℝ) ^ (2 * e) ≤
      256 * s ^ 2 * e ^ 2 * 8 ^ e * (1 + Real.log N) *
        (N : ℝ) ^ (-(min (min ((9 / 20 : ℝ) * e) (e - Real.log t / Real.log N))
          (Real.log t / Real.log N - (1 / 10 : ℝ) * e))) := by
  have hN0 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN0
  have ht0 : 0 < t := by linarith
  have hn0 : 0 < n := by omega
  have hnR : (N : ℝ) < n := by exact_mod_cast hn1
  have hnR2 : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  set lam := Real.log t / Real.log N with hlam
  have htN : (N : ℝ) ^ lam = t := by
    rw [Real.rpow_def_of_pos hNpos, hlam, mul_div_cancel₀ _ hlogN.ne', Real.exp_log ht0]
  set m := min (min ((9 / 20 : ℝ) * e) (e - lam)) (lam - (1 / 10 : ℝ) * e) with hm
  set X : ℕ := s * M ^ e with hX
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  set γ := gam t n (e - 1)
  have hg : |γ| = t / (2 * Real.pi * e * (n : ℝ) ^ e) := by
    rw [abs_gam t ht0 n (e - 1) hn0]
    have : ((e - 1 : ℕ) : ℝ) + 1 = e := by
      rw [Nat.cast_sub he]; push_cast; ring
    rw [this, show e - 1 + 1 = e by omega]
  have hγ0 : γ ≠ 0 := gam_ne_zero t ht0 n (e - 1) hn0
  have hgpos : 0 < |γ| := abs_pos.2 hγ0
  have hw := w_le X X γ hγ0 hX1
  -- basic powers
  have hMe : (N : ℝ) ^ ((9 / 20 : ℝ) * e) ≤ 2 ^ e * (M : ℝ) ^ e := by
    rw [Real.rpow_mul hNpos.le, Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hMlo e
  have hMe' : (M : ℝ) ^ e ≤ (N : ℝ) ^ ((9 / 20 : ℝ) * e) := by
    rw [Real.rpow_mul hNpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hMhi e
  have hm1 : m ≤ (9 / 20 : ℝ) * e := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ e - lam := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ lam - (1 / 10 : ℝ) * e := min_le_right _ _
  have hNm : ∀ x : ℝ, x ≤ -m → (N : ℝ) ^ x ≤ (N : ℝ) ^ (-m) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hN0.le hx
  -- (a) `1 / M ^ e ≤ 2 ^ e N ^ (-m)`
  have ha : 1 / (M : ℝ) ^ e ≤ 2 ^ e * (N : ℝ) ^ (-m) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (N : ℝ) ^ (-((9 / 20 : ℝ) * e)) ≤ (N : ℝ) ^ (-m) := hNm _ (by linarith)
    calc (1 : ℝ) = (N : ℝ) ^ ((9 / 20 : ℝ) * e) * (N : ℝ) ^ (-((9 / 20 : ℝ) * e)) := by
          rw [← Real.rpow_add hNpos]; simp
      _ ≤ (2 ^ e * (M : ℝ) ^ e) * (N : ℝ) ^ (-m) :=
          mul_le_mul hMe h1 (by positivity) (by positivity)
      _ = _ := by ring
  -- (b) `|γ| ≤ N ^ (-m)`
  have hb : |γ| ≤ (N : ℝ) ^ (-m) := by
    rw [hg]
    calc t / (2 * Real.pi * e * (n : ℝ) ^ e) ≤ t / (N : ℝ) ^ e := by
          apply div_le_div_of_nonneg_left ht0.le (by positivity)
          have : (N : ℝ) ^ e ≤ (n : ℝ) ^ e := pow_le_pow_left₀ hNpos.le hnR.le e
          have h2 : (1 : ℝ) ≤ 2 * Real.pi * e := by nlinarith [Real.two_le_pi]
          nlinarith [pow_pos hNpos e]
      _ = (N : ℝ) ^ (lam - e) := by
          rw [Real.rpow_sub hNpos, htN, Real.rpow_natCast]
      _ ≤ _ := hNm _ (by linarith)
  -- (c) `1 / (|γ| M ^ (2e)) ≤ 2π e 8 ^ e N ^ (-m)`
  have hc : 1 / (|γ| * (M : ℝ) ^ (2 * e)) ≤ 2 * Real.pi * e * 8 ^ e * (N : ℝ) ^ (-m) := by
    rw [hg, div_le_iff₀ (by positivity)]
    have h1 : (N : ℝ) ^ ((1 / 10 : ℝ) * e - lam) ≤ (N : ℝ) ^ (-m) := hNm _ (by linarith)
    have h2 : (n : ℝ) ^ e ≤ 2 ^ e * (N : ℝ) ^ e := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnR2 e
    have h3 : (N : ℝ) ^ ((9 / 10 : ℝ) * e) ≤ 4 ^ e * (M : ℝ) ^ (2 * e) := by
      have : (N : ℝ) ^ ((9 / 10 : ℝ) * e) = ((N : ℝ) ^ ((9 / 20 : ℝ) * e)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      rw [this]
      calc ((N : ℝ) ^ ((9 / 20 : ℝ) * e)) ^ 2 ≤ (2 ^ e * (M : ℝ) ^ e) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hMe 2
        _ = 4 ^ e * (M : ℝ) ^ (2 * e) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
            ring_nf
    have h4 : (N : ℝ) ^ (e : ℝ) =
        (N : ℝ) ^ ((1 / 10 : ℝ) * e - lam) * t * (N : ℝ) ^ ((9 / 10 : ℝ) * e) := by
      rw [← htN, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    rw [Real.rpow_natCast] at h4
    calc (1 : ℝ) = (2 * Real.pi * e * (n : ℝ) ^ e) / (2 * Real.pi * e * (n : ℝ) ^ e) := by
          rw [div_self (by positivity)]
      _ ≤ (2 * Real.pi * e * (2 ^ e * (N : ℝ) ^ e)) / (2 * Real.pi * e * (n : ℝ) ^ e) := by
          gcongr
      _ = 2 * Real.pi * e * 2 ^ e * ((N : ℝ) ^ ((1 / 10 : ℝ) * e - lam) * t *
            (N : ℝ) ^ ((9 / 10 : ℝ) * e)) / (2 * Real.pi * e * (n : ℝ) ^ e) := by rw [h4]; ring
      _ ≤ 2 * Real.pi * e * 2 ^ e * ((N : ℝ) ^ (-m) * t * (4 ^ e * (M : ℝ) ^ (2 * e))) /
            (2 * Real.pi * e * (n : ℝ) ^ e) := by gcongr
      _ = _ := by
          rw [show (8 : ℝ) ^ e = 2 ^ e * 4 ^ e by rw [← mul_pow]; norm_num]
          field_simp
  have hL : (Nat.log 2 X : ℝ) + 2 ≤ 4 * s * e * (1 + Real.log N) :=
    log_factor N s M e hN0 hs he hM1 (hMhi.trans (by
        calc (N : ℝ) ^ ((9 : ℝ) / 20) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN0.le (by norm_num)
          _ = N := Real.rpow_one _))
  have hXR : (X : ℝ) = s * (M : ℝ) ^ e := by rw [hX]; push_cast; ring
  have hMpos : (0 : ℝ) < (M : ℝ) ^ e := by positivity
  have hdiv : (∑ d ∈ Icc (-((s * M ^ e : ℕ) : ℤ)) ((s * M ^ e : ℕ) : ℤ),
      ‖∑ c ∈ Icc (1 : ℤ) ((s * M ^ e : ℕ) : ℤ), ee ((γ * d) * c)‖) / (M : ℝ) ^ (2 * e) ≤
      ((Nat.log 2 X : ℝ) + 2) * (4 * s * (1 / (M : ℝ) ^ e) + 4 * (1 / (|γ| * (M : ℝ) ^ (2 * e)))) +
        8 * s ^ 2 * |γ| + 8 * s * (1 / (M : ℝ) ^ e) := by
    rw [div_le_iff₀ (by positivity)]
    refine hw.trans (le_of_eq ?_)
    rw [hXR, pow_mul]
    field_simp
    ring
  refine hdiv.trans ?_
  have hlog1 : 1 ≤ 1 + Real.log N := by linarith
  have hNm0 : 0 ≤ (N : ℝ) ^ (-m) := by positivity
  have h2e : (2 : ℝ) ^ e ≤ 8 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  exact rho_alg (Nat.log 2 X : ℝ) s e |γ| (1 / (M : ℝ) ^ e) (1 / (|γ| * (M : ℝ) ^ (2 * e)))
    ((N : ℝ) ^ (-m)) (Real.log N) (2 ^ e) (8 ^ e) hsR heR hlogN.le (by positivity)
    (by positivity) (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) e) (one_le_pow₀ (by norm_num)) hL ha hc hb

private lemma eighteen_le_four_pow (k : ℕ) (hk : 8 ≤ k) : 18 * k ^ 2 ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 4 n]
    nlinarith [ih]

private lemma poly_le_eight_pow (k : ℕ) (hk : 15 ≤ k) : 20736 * k ^ 6 ≤ 8 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 8 n]
    have h1 : 20736 * (n + 1) ^ 6 ≤ 20736 * n ^ 6 * 8 := by
      have : (n + 1) ^ 6 ≤ 8 * n ^ 6 := by
        have h2 : 15 * (n + 1) ≤ 16 * n := by omega
        have h3 : (15 * (n + 1)) ^ 6 ≤ (16 * n) ^ 6 := Nat.pow_le_pow_left h2 6
        rw [mul_pow, mul_pow] at h3
        nlinarith [pow_pos (show 0 < n by omega) 6]
      nlinarith
    nlinarith

private lemma EE_le (k : ℕ) (hk : 15 ≤ k) :
    EE k (8 * k) ^ 2 ≤ (512 : ℝ) ^ (2 * (k * (k + 8 * k)) ^ 2) := by
  unfold EE
  have h1 : 18 * k ^ 2 ≤ 4 ^ k := eighteen_le_four_pow k (by omega)
  have e1 : 2 * k * (k + 8 * k) = 18 * k ^ 2 := by ring
  rw [e1, ← pow_mul]
  have h2 : ((18 * k ^ 2 : ℕ) : ℝ) ≤ 4 ^ k := by exact_mod_cast h1
  calc ((18 * k ^ 2 : ℕ) : ℝ) ^ ((k ^ 3 + 5 * k * (k + 8 * k) * (8 * k)) * 2)
      ≤ ((4 : ℝ) ^ k) ^ ((k ^ 3 + 5 * k * (k + 8 * k) * (8 * k)) * 2) :=
        pow_le_pow_left₀ (by positivity) h2 _
    _ = (2 : ℝ) ^ (1444 * k ^ 4) := by
        rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    _ ≤ (2 : ℝ) ^ (1458 * k ^ 4) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith [pow_pos (show 0 < k by omega) 4])
    _ = _ := by rw [show (512 : ℝ) = 2 ^ 9 by norm_num, ← pow_mul]; ring_nf

private lemma D_le (k : ℕ) (hk : 15 ≤ k) :
    ((256 * (k * (k + 8 * k)) ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) ^ k ≤
      (2 : ℝ) ^ (2 * (k * (k + 8 * k)) ^ 2) := by
  have h1 := poly_le_eight_pow k hk
  have h2 : 256 * (k * (k + 8 * k)) ^ 2 * k ^ 2 * 8 ^ k ≤ 64 ^ k := by
    have : 256 * (k * (k + 8 * k)) ^ 2 * k ^ 2 = 20736 * k ^ 6 := by ring
    rw [this, show (64 : ℕ) = 8 * 8 by norm_num, mul_pow]
    exact Nat.mul_le_mul_right _ h1
  have h3 : ((256 * (k * (k + 8 * k)) ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) ≤ (64 : ℝ) ^ k := by
    exact_mod_cast h2
  calc ((256 * (k * (k + 8 * k)) ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) ^ k ≤ ((64 : ℝ) ^ k) ^ k :=
        pow_le_pow_left₀ (by positivity) h3 _
    _ = (2 : ℝ) ^ (6 * k ^ 2) := by
        rw [← pow_mul, show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul]; ring_nf
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith [pow_pos (show 0 < k by omega) 2])

private lemma eta_le (k : ℕ) (hk : 2 ≤ k) (lam : ℝ) (hkl : (k : ℝ) ≤ 32 * lam) :
    (k : ℝ) * (k + 1) / 2 * (1 - 1 / k) ^ (8 * k) ≤ 0.35 * lam ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 - 1 / (k : ℝ)) ^ (8 * k) ≤ Real.exp (-8) := by
    have h2 : 1 - 1 / (k : ℝ) ≤ Real.exp (-1 / k) := by
      have := Real.add_one_le_exp (-1 / (k : ℝ))
      have e : (-1 : ℝ) / k = -(1 / k) := by ring
      linarith
    have h3 : 0 ≤ 1 - 1 / (k : ℝ) := by rw [sub_nonneg, div_le_one hk0]; linarith
    calc (1 - 1 / (k : ℝ)) ^ (8 * k) ≤ (Real.exp (-1 / k)) ^ (8 * k) := pow_le_pow_left₀ h3 h2 _
      _ = Real.exp (-8) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have h4 : Real.exp (-8) ≤ 1 / 2980 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 8) (by norm_num)]
    have := Real.exp_one_gt_d9
    calc (1 / 2980 : ℝ)⁻¹ = 2980 := by norm_num
      _ ≤ 2.7182818283 ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) this.le 8
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : (k : ℝ) * (k + 1) / 2 ≤ k ^ 2 := by nlinarith
  have h6 : (0 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ (8 * k) := by
    apply pow_nonneg; rw [sub_nonneg, div_le_one hk0]; linarith
  calc (k : ℝ) * (k + 1) / 2 * (1 - 1 / k) ^ (8 * k) ≤ k ^ 2 * (1 / 2980) := by
        gcongr; exact h1.trans h4
    _ ≤ (32 * lam) ^ 2 * (1 / 2980) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg lam]

private lemma good_count (k : ℕ) (lam : ℝ) (hlam : 1 / 2 ≤ lam) (hk : 6 * lam ≤ k) :
    2.75 * lam ≤ (#((univ : Finset (Fin k)).filter
      (fun j : Fin k => 1.25 * lam ≤ (j.val : ℝ) + 1 ∧ (j.val : ℝ) + 1 ≤ 6 * lam)) : ℝ) := by
  classical
  set E := Icc ⌈1.25 * lam⌉₊ ⌊6 * lam⌋₊
  have hc1 : 1 ≤ ⌈1.25 * lam⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
  have hfk : ⌊6 * lam⌋₊ ≤ k := Nat.floor_le_of_le hk
  have hmaps : ∀ e ∈ E, e - 1 < k := by
    intro e he; simp only [E, mem_Icc] at he; omega
  have hsub : E.attach.image (fun e => (⟨e.1 - 1, hmaps e.1 e.2⟩ : Fin k)) ⊆
      (univ : Finset (Fin k)).filter
        (fun j : Fin k => 1.25 * lam ≤ (j.val : ℝ) + 1 ∧ (j.val : ℝ) + 1 ≤ 6 * lam) := by
    intro j hj
    simp only [mem_image, mem_attach, true_and] at hj
    obtain ⟨⟨e, he⟩, rfl⟩ := hj
    simp only [mem_filter, mem_univ, true_and]
    simp only [E, mem_Icc] at he
    have h1 : ((e - 1 : ℕ) : ℝ) + 1 = e := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1]
    constructor
    · exact (Nat.le_ceil _).trans (by exact_mod_cast he.1)
    · exact (by exact_mod_cast he.2 : (e : ℝ) ≤ ⌊6 * lam⌋₊).trans (Nat.floor_le (by linarith))
  have hcard : (#(E.attach.image (fun e => (⟨e.1 - 1, hmaps e.1 e.2⟩ : Fin k))) : ℝ) = #E := by
    rw [card_image_of_injective _ (by
      intro a b h; simp only [Fin.mk.injEq] at h
      have ha := a.2; have hb := b.2; simp only [E, mem_Icc] at ha hb
      exact Subtype.ext (by omega)), card_attach]
  have hE : 2.75 * lam ≤ (#E : ℝ) := by
    simp only [E, Nat.card_Icc]
    have h1 : 6 * lam - 1 < ⌊6 * lam⌋₊ := Nat.sub_one_lt_floor _
    have h2 : (⌈1.25 * lam⌉₊ : ℝ) < 1.25 * lam + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : ⌈1.25 * lam⌉₊ ≤ ⌊6 * lam⌋₊ + 1 := by
      have : (⌈1.25 * lam⌉₊ : ℝ) ≤ ⌊6 * lam⌋₊ + 1 := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub h3]; push_cast; linarith
  calc 2.75 * lam ≤ (#E : ℝ) := hE
    _ = _ := hcard.symm
    _ ≤ _ := by exact_mod_cast card_le_card hsub

private lemma combine1 (U J W Mr EEv Q η : ℝ) (k s : ℕ) (hs : 1 ≤ s)
    (hJ0 : 0 ≤ J) (hW0 : 0 ≤ W) (hMr : 1 ≤ Mr) (hEE0 : 0 ≤ EEv)
    (hcore : U ^ (2 * s * s) ≤ Mr ^ (2 * s * (s - 1)) * Mr ^ (s * (2 * s - 2)) * J * J * W)
    (hJ : J ≤ EEv * Mr ^ ((2 * s : ℝ) - k * (k + 1) / 2 + η))
    (hW : W ≤ Mr ^ (k * (k + 1)) * Q) :
    U ^ (2 * s * s) ≤ EEv ^ 2 * Mr ^ ((4 * s * s : ℕ) : ℝ) * Mr ^ (2 * η) * Q := by
  have hMr0 : 0 < Mr := by linarith
  set a : ℝ := (2 * s : ℝ) - k * (k + 1) / 2 + η with ha
  refine hcore.trans ?_
  calc Mr ^ (2 * s * (s - 1)) * Mr ^ (s * (2 * s - 2)) * J * J * W
      ≤ Mr ^ (2 * s * (s - 1)) * Mr ^ (s * (2 * s - 2)) * (EEv * Mr ^ a) * (EEv * Mr ^ a) *
          (Mr ^ (k * (k + 1)) * Q) := by gcongr
    _ = EEv ^ 2 * (Mr ^ ((2 * s * (s - 1) : ℕ) : ℝ) * Mr ^ ((s * (2 * s - 2) : ℕ) : ℝ) *
          Mr ^ a * Mr ^ a * Mr ^ ((k * (k + 1) : ℕ) : ℝ)) * Q := by
        simp only [Real.rpow_natCast]; ring
    _ = EEv ^ 2 * Mr ^ (((4 * s * s : ℕ) : ℝ) + 2 * η) * Q := by
        rw [← Real.rpow_add hMr0, ← Real.rpow_add hMr0, ← Real.rpow_add hMr0,
          ← Real.rpow_add hMr0]
        congr 2
        rw [ha]
        have e1 : ((2 * s * (s - 1) : ℕ) : ℝ) = 2 * s * (s - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hs]; push_cast; ring
        have e2 : ((s * (2 * s - 2) : ℕ) : ℝ) = s * (2 * s - 2) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
        rw [e1, e2]; push_cast; ring_nf
    _ = EEv ^ 2 * Mr ^ ((4 * s * s : ℕ) : ℝ) * Mr ^ (2 * η) * Q := by
        rw [Real.rpow_add hMr0]; ring

private lemma combine2 (U Mr EEv Dv L Nr η lam c G : ℝ) (k s : ℕ) (hk : 1 ≤ k) (hks : k ≤ s)
    (hU : 0 ≤ U) (hMr : 1 ≤ Mr) (hNr : 1 ≤ Nr) (hL : 0 ≤ L)
    (hD0 : 0 ≤ Dv) (hlam : 0 < lam)
    (h1 : U ^ (2 * s * s) ≤ EEv ^ 2 * Mr ^ ((4 * s * s : ℕ) : ℝ) * Mr ^ (2 * η) *
      ((Dv * (1 + L)) ^ k * Nr ^ (-(lam / 4 * G))))
    (hMN : Mr ≤ Nr ^ ((9 : ℝ) / 20)) (hη0 : 0 ≤ η) (hη : η ≤ 7 / 20 * lam ^ 2)
    (hG : 11 / 4 * lam ≤ G) (hEE : EEv ^ 2 ≤ 512 ^ (2 * s * s)) (hD : Dv ^ k ≤ 2 ^ (2 * s * s))
    (hcs : 2 * s * s * c ≤ 149 / 400 * lam ^ 4) :
    U ≤ Mr ^ 2 * (1024 * (1 + L) * Nr ^ (-(c / lam ^ 2))) := by
  have hMr0 : 0 < Mr := by linarith
  have hNr0 : 0 < Nr := by linarith
  have hs : 1 ≤ s := hk.trans hks
  have h2 : Mr ^ (2 * η) ≤ Nr ^ (63 / 200 * lam ^ 2) := by
    calc Mr ^ (2 * η) ≤ (Nr ^ ((9 : ℝ) / 20)) ^ (2 * η) :=
          Real.rpow_le_rpow (by linarith) hMN (by linarith)
      _ = Nr ^ ((9 : ℝ) / 20 * (2 * η)) := by rw [← Real.rpow_mul hNr0.le]
      _ ≤ Nr ^ (63 / 200 * lam ^ 2) := Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have h3 : Nr ^ (-(lam / 4 * G)) ≤ Nr ^ (-(11 / 16 * lam ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by nlinarith)
  have h4 : (Dv * (1 + L)) ^ k ≤ 2 ^ (2 * s * s) * (1 + L) ^ (2 * s * s) := by
    rw [mul_pow]
    have hk2 : k ≤ 2 * s * s := hks.trans (Nat.le_mul_of_pos_left s (by omega))
    have i1 : (1 + L) ^ k ≤ (1 + L) ^ (2 * s * s) :=
      pow_le_pow_right₀ (by linarith) hk2
    exact mul_le_mul hD i1 (by positivity) (by positivity)
  have h5 : Nr ^ (63 / 200 * lam ^ 2) * Nr ^ (-(11 / 16 * lam ^ 2)) ≤
      Nr ^ (-((2 * s * s : ℕ) : ℝ) * (c / lam ^ 2)) := by
    rw [← Real.rpow_add hNr0]
    refine Real.rpow_le_rpow_of_exponent_le hNr ?_
    have hl2 : 0 < lam ^ 2 := by positivity
    have e : ((2 * s * s : ℕ) : ℝ) * (c / lam ^ 2) ≤ 149 / 400 * lam ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hl2]
      have e4 : 149 / 400 * lam ^ 2 * lam ^ 2 = 149 / 400 * lam ^ 4 := by ring
      rw [e4]; push_cast; linarith
    rw [neg_mul]; linarith
  have h6 : U ^ (2 * s * s) ≤
      (Mr ^ 2 * (1024 * (1 + L) * Nr ^ (-(c / lam ^ 2)))) ^ (2 * s * s) := by
    refine h1.trans ?_
    calc EEv ^ 2 * Mr ^ ((4 * s * s : ℕ) : ℝ) * Mr ^ (2 * η) *
          ((Dv * (1 + L)) ^ k * Nr ^ (-(lam / 4 * G)))
        ≤ 512 ^ (2 * s * s) * Mr ^ ((4 * s * s : ℕ) : ℝ) * Nr ^ (63 / 200 * lam ^ 2) *
            (2 ^ (2 * s * s) * (1 + L) ^ (2 * s * s) * Nr ^ (-(11 / 16 * lam ^ 2))) := by
          gcongr
      _ = (512 * 2) ^ (2 * s * s) * Mr ^ ((4 * s * s : ℕ) : ℝ) * (1 + L) ^ (2 * s * s) *
            (Nr ^ (63 / 200 * lam ^ 2) * Nr ^ (-(11 / 16 * lam ^ 2))) := by rw [mul_pow]; ring
      _ ≤ (512 * 2) ^ (2 * s * s) * Mr ^ ((4 * s * s : ℕ) : ℝ) * (1 + L) ^ (2 * s * s) *
            Nr ^ (-((2 * s * s : ℕ) : ℝ) * (c / lam ^ 2)) := by gcongr
      _ = _ := by
          rw [show Nr ^ (-((2 * s * s : ℕ) : ℝ) * (c / lam ^ 2)) =
              (Nr ^ (-(c / lam ^ 2))) ^ (2 * s * s) by
            rw [show -((2 * s * s : ℕ) : ℝ) * (c / lam ^ 2) =
                (-(c / lam ^ 2)) * ((2 * s * s : ℕ) : ℝ)
              by ring, Real.rpow_mul_natCast hNr0.le],
            show Mr ^ ((4 * s * s : ℕ) : ℝ) = (Mr ^ 2) ^ (2 * s * s) by
            rw [Real.rpow_natCast, ← pow_mul]; ring_nf]
          rw [show (512 : ℝ) * 2 = 1024 by norm_num, mul_pow, mul_pow, mul_pow]; ring
  have hR : 0 ≤ Mr ^ 2 * (1024 * (1 + L) * Nr ^ (-(c / lam ^ 2))) := by positivity
  exact (pow_le_pow_iff_left₀ hU hR (by positivity)).1 h6

/-- The per-coordinate weights. -/
private noncomputable def wj (t : ℝ) (n s M k : ℕ) (j : Fin k) : ℝ :=
  ∑ d ∈ Icc (-((s * M ^ (j.val + 1) : ℕ) : ℤ)) ((s * M ^ (j.val + 1) : ℕ) : ℤ),
    ‖∑ c ∈ Icc (1 : ℤ) ((s * M ^ (j.val + 1) : ℕ) : ℤ), ee ((gam t n j.val * d) * c)‖

private lemma wj_nonneg (t : ℝ) (n s M k : ℕ) (j : Fin k) : 0 ≤ wj t n s M k j :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma wj_le (t : ℝ) (N n s M k : ℕ) (lam : ℝ) (hlam : lam = Real.log t / Real.log N)
    (hN : 1024 ≤ N) (ht : 1 < t) (hn1 : N < n) (hn2 : n ≤ 2 * N) (hs : 1 ≤ s) (hM1 : 1 ≤ M)
    (hMlo : (N : ℝ) ^ ((9 : ℝ) / 20) ≤ 2 * M) (hMhi : (M : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 20))
    (j : Fin k) :
    wj t n s M k j ≤ (M : ℝ) ^ (2 * (j.val + 1)) *
      (((256 * s ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) * (1 + Real.log N) *
        (if 1.25 * lam ≤ (j.val : ℝ) + 1 ∧ (j.val : ℝ) + 1 ≤ 6 * lam then
          (N : ℝ) ^ (-(lam / 4)) else 1)) := by
  have hN0 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log N := Real.log_pos hN0
  have hMpos : (0 : ℝ) < (M : ℝ) ^ (2 * (j.val + 1)) := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    positivity
  have hjk : j.val + 1 ≤ k := j.2
  have hD : (256 * (s : ℝ) ^ 2 * ((j.val + 1 : ℕ) : ℝ) ^ 2 * 8 ^ (j.val + 1)) ≤
      ((256 * s ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) := by
    push_cast
    have h1 : ((j.val : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      exact pow_le_pow_left₀ (by positivity) this 2
    have h2 : (8 : ℝ) ^ (j.val + 1) ≤ 8 ^ k := pow_le_pow_right₀ (by norm_num) hjk
    gcongr
  rw [← div_le_iff₀' hMpos]
  split_ifs with hg
  · -- good coordinate
    have hρ := rho_bound t N n s M (j.val + 1) hN ht hn1 hn2 hs (by omega) hM1 hMlo hMhi
    simp only [Nat.add_sub_cancel] at hρ
    rw [← hlam] at hρ
    have hm : lam / 4 ≤ min (min ((9 / 20 : ℝ) * ((j.val + 1 : ℕ) : ℝ))
        (((j.val + 1 : ℕ) : ℝ) - lam)) (lam - (1 / 10 : ℝ) * ((j.val + 1 : ℕ) : ℝ)) := by
      push_cast
      refine le_min (le_min ?_ ?_) ?_ <;> nlinarith [hg.1, hg.2]
    calc wj t n s M k j / (M : ℝ) ^ (2 * (j.val + 1)) ≤ _ := hρ
      _ ≤ ((256 * s ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) * (1 + Real.log N) * (N : ℝ) ^ (-(lam / 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hD (by linarith))
            (Real.rpow_le_rpow_of_exponent_le hN0.le (by linarith)) (by positivity) (by positivity)
  · -- trivial bound
    have h1 := w_le_triv (s * M ^ (j.val + 1)) (s * M ^ (j.val + 1)) (gam t n j.val)
    have hX : (1 : ℝ) ≤ ((s * M ^ (j.val + 1) : ℕ) : ℝ) := by
      have : 1 ≤ s * M ^ (j.val + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast this
    have h2 : (wj t n s M k j) ≤ (M : ℝ) ^ (2 * (j.val + 1)) * (3 * (s : ℝ) ^ 2) := by
      refine h1.trans ?_
      have e : (M : ℝ) ^ (2 * (j.val + 1)) * (3 * (s : ℝ) ^ 2) =
          3 * (((s * M ^ (j.val + 1) : ℕ) : ℝ)) ^ 2 := by push_cast; ring
      rw [e]; nlinarith
    rw [div_le_iff₀ hMpos]
    refine h2.trans ?_
    have h3 : 3 * (s : ℝ) ^ 2 ≤ ((256 * s ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) * (1 + Real.log N) * 1 := by
      push_cast
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * 8 ^ k := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 8 by norm_num) (n := k)]
      have hs2 : (0 : ℝ) ≤ (s : ℝ) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hk1 hs2]
    calc (M : ℝ) ^ (2 * (j.val + 1)) * (3 * (s : ℝ) ^ 2) ≤
        (M : ℝ) ^ (2 * (j.val + 1)) *
          (((256 * s ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) * (1 + Real.log N) * 1) :=
          mul_le_mul_of_nonneg_left h3 hMpos.le
      _ = _ := by ring

private lemma sum_two_succ (k : ℕ) : ∑ j : Fin k, 2 * (j.val + 1) = k * (k + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 * (j + 1)) k]
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma prod_wj_le (t : ℝ) (N n s M k : ℕ) (lam : ℝ) (hlam : lam = Real.log t / Real.log N)
    (hN : 1024 ≤ N) (ht : 1 < t) (hn1 : N < n) (hn2 : n ≤ 2 * N) (hs : 1 ≤ s) (hM1 : 1 ≤ M)
    (hMlo : (N : ℝ) ^ ((9 : ℝ) / 20) ≤ 2 * M) (hMhi : (M : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 20)) :
    ∏ j : Fin k, wj t n s M k j ≤ (M : ℝ) ^ (k * (k + 1)) *
      ((((256 * s ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) * (1 + Real.log N)) ^ k *
        (N : ℝ) ^ (-(lam / 4 * (#((univ : Finset (Fin k)).filter
          (fun j : Fin k => 1.25 * lam ≤ (j.val : ℝ) + 1 ∧ (j.val : ℝ) + 1 ≤ 6 * lam)) : ℝ)))) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set D : ℝ := ((256 * s ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ) * (1 + Real.log N)
  set p : Fin k → Prop := fun j => 1.25 * lam ≤ (j.val : ℝ) + 1 ∧ (j.val : ℝ) + 1 ≤ 6 * lam
  calc ∏ j : Fin k, wj t n s M k j ≤ ∏ j : Fin k, ((M : ℝ) ^ (2 * (j.val + 1)) *
        (D * (if p j then (N : ℝ) ^ (-(lam / 4)) else 1))) :=
        Finset.prod_le_prod₀ (fun j _ => wj_nonneg _ _ _ _ _ _) (fun j _ => by
          have := wj_le t N n s M k lam hlam hN ht hn1 hn2 hs hM1 hMlo hMhi j
          simpa [D, mul_assoc] using this)
    _ = (∏ j : Fin k, (M : ℝ) ^ (2 * (j.val + 1))) *
          (D ^ k * ∏ j : Fin k, (if p j then (N : ℝ) ^ (-(lam / 4)) else 1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        simp
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, sum_two_succ, Finset.prod_ite, Finset.prod_const_one,
          mul_one, Finset.prod_const, ← Real.rpow_mul_natCast hN0.le]
        congr 3
        ring

private lemma floor_facts (N : ℕ) (hN : 1024 ≤ N) :
    1 ≤ ⌊(N : ℝ) ^ ((9 : ℝ) / 20)⌋₊ ∧
    (⌊(N : ℝ) ^ ((9 : ℝ) / 20)⌋₊ : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 20) ∧
    (N : ℝ) ^ ((9 : ℝ) / 20) ≤ 2 * ⌊(N : ℝ) ^ ((9 : ℝ) / 20)⌋₊ ∧
    2 * (⌊(N : ℝ) ^ ((9 : ℝ) / 20)⌋₊ * ⌊(N : ℝ) ^ ((9 : ℝ) / 20)⌋₊) ≤ N := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  set x := (N : ℝ) ^ ((9 : ℝ) / 20)
  have hx1 : 1 ≤ x := Real.one_le_rpow hN0 (by norm_num)
  have hM1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.floor_eq_zero, not_lt]; exact hx1)
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  refine ⟨hM1, hle, ?_, ?_⟩
  · have := Nat.lt_floor_add_one x
    have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hM1
    linarith
  · have h1 : ((⌊x⌋₊ * ⌊x⌋₊ : ℕ) : ℝ) ≤ x * x := by
      push_cast; exact mul_le_mul hle hle (by positivity) (by linarith)
    have h2 : x * x = (N : ℝ) ^ ((9 : ℝ) / 10) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h3 : 2 * (N : ℝ) ^ ((9 : ℝ) / 10) ≤ N := by
      have h4 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
        have : (1024 : ℝ) ≤ N := by exact_mod_cast hN
        calc (2 : ℝ) = (1024 : ℝ) ^ ((1 : ℝ) / 10) := by
              rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) this (by norm_num)
      calc 2 * (N : ℝ) ^ ((9 : ℝ) / 10) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ ((9 : ℝ) / 10) := by
            gcongr
        _ = N := by rw [← Real.rpow_add (by linarith)]; norm_num
    have : ((2 * (⌊x⌋₊ * ⌊x⌋₊) : ℕ) : ℝ) ≤ N := by push_cast at h1 ⊢; nlinarith
    exact_mod_cast this

private lemma Un_aux (t : ℝ) (N n k s M : ℕ) (lam : ℝ) (hlam : lam = Real.log t / Real.log N)
    (ht : 1 < t) (hN : 1024 ≤ N) (hn1 : N < n) (hn2 : n ≤ 2 * N) (hlam2 : 1 / 2 ≤ lam)
    (hk15 : 15 ≤ k) (hkR : (k : ℝ) ≤ 32 * lam) (hk6 : 6 * lam ≤ k) (hs : s = k * (k + 8 * k))
    (hM1 : 1 ≤ M) (hMhi : (M : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 20))
    (hMlo : (N : ℝ) ^ ((9 : ℝ) / 20) ≤ 2 * M) :
    ‖∑ a ∈ Icc (1 : ℤ) M, ∑ b ∈ Icc (1 : ℤ) M,
        ee (∑ j : Fin k, gam t n j.val * (((a * b : ℤ) : ℝ) ^ (j.val + 1)))‖ ≤
      (M : ℝ) ^ 2 * (1024 * (1 + Real.log N) * (N : ℝ) ^ (-((1 / 10 ^ 9 : ℝ) / lam ^ 2))) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hs1 : 1 ≤ s := by rw [hs]; nlinarith
  have hks : k ≤ s := by rw [hs]; nlinarith
  have hcore := core (k := k) (fun j => gam t n j.val) M M s s hs1 hs1
  have hJ := mvt (k := k) (by omega) (8 * k) M hM1
  have hJ' : (JJ k s (Icc 1 (M : ℤ)) : ℝ) ≤ EE k (8 * k) *
      (M : ℝ) ^ ((2 * s : ℝ) - k * (k + 1) / 2 +
        (k : ℝ) * (k + 1) / 2 * (1 - 1 / k) ^ (8 * k)) := by
    rw [hs]; convert hJ using 3; push_cast; ring
  have hW := prod_wj_le t N n s M k lam hlam hN ht hn1 hn2 hs1 hM1 hMlo hMhi
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hEE0 : 0 ≤ EE k (8 * k) := by unfold EE; positivity
  have hQ0 : 0 ≤ ((((256 * s ^ 2 * k ^ 2 * 8 ^ k : ℕ) : ℝ)) * (1 + Real.log N)) ^ k *
      (N : ℝ) ^ (-(lam / 4 * (#((univ : Finset (Fin k)).filter
        (fun j : Fin k => 1.25 * lam ≤ (j.val : ℝ) + 1 ∧ (j.val : ℝ) + 1 ≤ 6 * lam)) : ℝ))) :=
    mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) _) (by positivity)
  have h1 := combine1 _ _ _ (M : ℝ) (EE k (8 * k)) _ _ k s hs1 (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun j _ => wj_nonneg _ _ _ _ _ _) hMR hEE0 hcore hJ' hW
  have hη0 : 0 ≤ (k : ℝ) * (k + 1) / 2 * (1 - 1 / k) ^ (8 * k) := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : 0 ≤ 1 - 1 / (k : ℝ) := by
      rw [sub_nonneg, div_le_one hk0]; exact_mod_cast (show 1 ≤ k by omega)
    positivity
  refine combine2 _ (M : ℝ) (EE k (8 * k)) _ (Real.log N) N _ lam (1 / 10 ^ 9) _ k s
    (by omega) hks (norm_nonneg _) hMR hN1.le hlogN.le (Nat.cast_nonneg _) (by linarith) h1
    hMhi hη0 ?_ ?_ ?_ ?_ ?_
  · have := eta_le k (by omega) lam hkR; norm_num at this ⊢; linarith
  · have := good_count k lam hlam2 hk6; norm_num at this ⊢; linarith
  · have := EE_le k hk15; rw [← hs] at this; rwa [show 2 * s * s = 2 * s ^ 2 by ring]
  · have := D_le k hk15; rw [← hs] at this; rwa [show 2 * s * s = 2 * s ^ 2 by ring]
  · have hsR : (s : ℝ) ≤ 9216 * lam ^ 2 := by
      have : (s : ℝ) = 9 * (k : ℝ) ^ 2 := by rw [hs]; push_cast; ring
      rw [this]
      have : (k : ℝ) ^ 2 ≤ (32 * lam) ^ 2 := pow_le_pow_left₀ (by positivity) hkR 2
      nlinarith
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have : (s : ℝ) * s ≤ (9216 * lam ^ 2) * (9216 * lam ^ 2) :=
      mul_le_mul hsR hsR hs0 (by positivity)
    nlinarith [sq_nonneg lam]

private lemma taylor_err (t : ℝ) (N M k : ℕ) (lam : ℝ) (hlam : lam = Real.log t / Real.log N)
    (ht : 1 < t) (hN : 1024 ≤ N) (hk : 10 * lam + 10 ≤ k)
    (hMhi : (M : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 20)) :
    2 * t * (((M * M : ℕ) : ℝ) / N) ^ (k + 1) ≤ 2 / N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have htN : (N : ℝ) ^ lam = t := by
    rw [Real.rpow_def_of_pos hN0, hlam, mul_div_cancel₀ _ hlogN.ne', Real.exp_log (by linarith)]
  have h1 : ((M * M : ℕ) : ℝ) / N ≤ (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [div_le_iff₀ hN0]
    have : ((M * M : ℕ) : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
      push_cast
      calc (M : ℝ) * M ≤ (N : ℝ) ^ ((9 : ℝ) / 20) * (N : ℝ) ^ ((9 : ℝ) / 20) :=
            mul_le_mul hMhi hMhi (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add hN0]; norm_num
    calc ((M * M : ℕ) : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := this
      _ = (N : ℝ) ^ (-(1 / 10 : ℝ)) * N := by
          rw [show (N : ℝ) ^ ((9 : ℝ) / 10) = (N : ℝ) ^ (-(1 / 10 : ℝ) + 1) by norm_num,
            Real.rpow_add hN0, Real.rpow_one]
  have h2 : (((M * M : ℕ) : ℝ) / N) ^ (k + 1) ≤ (N : ℝ) ^ (-(1 / 10 : ℝ) * (k + 1 : ℕ)) := by
    rw [Real.rpow_mul_natCast hN0.le]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have h3 : t * (N : ℝ) ^ (-(1 / 10 : ℝ) * (k + 1 : ℕ)) ≤ 1 / N := by
    calc t * (N : ℝ) ^ (-(1 / 10 : ℝ) * (k + 1 : ℕ)) =
          (N : ℝ) ^ (lam + -(1 / 10 : ℝ) * (k + 1 : ℕ)) := by rw [← htN, ← Real.rpow_add hN0]
      _ ≤ (N : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; nlinarith)
      _ = 1 / N := by rw [Real.rpow_neg_one, one_div]
  calc 2 * t * (((M * M : ℕ) : ℝ) / N) ^ (k + 1) ≤
      2 * t * (N : ℝ) ^ (-(1 / 10 : ℝ) * (k + 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ 2 * (1 / N) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 2 / N := by ring

private lemma norm_cpow_le_one (t : ℝ) (ht : t ≠ 0) (n : ℕ) : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Complex.zero_cpow (by simp [ht])]; simp
  · rw [natCast_cpow_eq n hn, Complex.norm_exp_I_mul_ofReal]

private theorem vk_sum (t : ℝ) (N R : ℕ) (ht : 1 < t) (hN : 1024 ≤ N) (hNt : (N : ℝ) ≤ t ^ 2)
    (hNR : N < R) (hR : R ≤ 2 * N) :
    ‖∑ n ∈ Ioc N R, (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤
      1028 * (1 + Real.log N) *
        (N : ℝ) ^ (1 - (1 / 10 ^ 9 : ℝ) * (Real.log N / Real.log t) ^ 2) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hlogt : 0 < Real.log t := Real.log_pos ht
  have ht0 : 0 < t := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Real.log t / Real.log N := ⟨_, rfl⟩
  have hlam2 : 1 / 2 ≤ lam := by
    have : Real.log N ≤ 2 * Real.log t := by
      have := Real.log_le_log hN0 hNt
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    rw [hlam, le_div_iff₀ hlogN]; linarith
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈10 * lam⌉₊ + 10 := ⟨_, rfl⟩
  have hk15 : 15 ≤ k := by
    have h : (5 : ℝ) ≤ (⌈10 * lam⌉₊ : ℝ) := by linarith [Nat.le_ceil (10 * lam)]
    have : 5 ≤ ⌈10 * lam⌉₊ := by exact_mod_cast h
    omega
  have hkR : (k : ℝ) ≤ 32 * lam := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 10 * lam by linarith)
    rw [hk]; push_cast; linarith
  have hk10 : 10 * lam + 10 ≤ k := by rw [hk]; push_cast; linarith [Nat.le_ceil (10 * lam)]
  have hk6 : 6 * lam ≤ k := by linarith
  obtain ⟨hM1, hMhi, hMlo, h2MM⟩ := floor_facts N hN
  obtain ⟨M, hM⟩ : ∃ M, M = ⌊(N : ℝ) ^ ((9 : ℝ) / 20)⌋₊ := ⟨_, rfl⟩
  rw [← hM] at hM1 hMhi hMlo h2MM
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set c : ℝ := 1 / 10 ^ 9 with hc
  set Z : ℝ := 1024 * (1 + Real.log N) * (N : ℝ) ^ (-(c / lam ^ 2))
  have hf := norm_cpow_le_one t ht0.ne'
  have hshift := shift_avg N R M M hM1 hM1 (fun n => (n : ℂ) ^ (-(t : ℂ) * I)) hf
  have hper : ∀ n ∈ Ioc N R, ‖∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M,
      ((n + a * b : ℕ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤ (M : ℝ) ^ 2 * (Z + 2 / N) := by
    intro n hn
    simp only [mem_Ioc] at hn
    have h1 := per_n t ht0.le N n M M k (by omega) hn.1 h2MM
    have h2 := Un_aux t N n k (k * (k + 8 * k)) M lam hlam ht hN hn.1 (by omega) hlam2 hk15 hkR hk6
      rfl hM1 hMhi hMlo
    have h3 := taylor_err t N M k lam hlam ht hN hk10 hMhi
    calc _ ≤ _ := h1
      _ ≤ (M : ℝ) ^ 2 * Z + (M : ℝ) * M * (2 / N) := by
          gcongr
      _ = _ := by ring
  have hcard : (#(Ioc N R) : ℝ) ≤ N := by
    rw [Nat.card_Ioc]; push_cast [Nat.cast_sub hNR.le]
    have : (R : ℝ) ≤ 2 * N := by exact_mod_cast hR
    linarith
  have hZ0 : 0 ≤ Z := by positivity
  have hsum : ∑ n ∈ Ioc N R, ‖∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M,
      ((n + a * b : ℕ) : ℂ) ^ (-(t : ℂ) * I)‖ ≤ N * ((M : ℝ) ^ 2 * (Z + 2 / N)) := by
    calc _ ≤ ∑ _n ∈ Ioc N R, (M : ℝ) ^ 2 * (Z + 2 / N) := Finset.sum_le_sum hper
      _ = (#(Ioc N R) : ℝ) * ((M : ℝ) ^ 2 * (Z + 2 / N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hexp : (1 : ℝ) - c * (Real.log N / Real.log t) ^ 2 = 1 - c / lam ^ 2 := by
    rw [hlam, div_pow, div_pow]; field_simp
  rw [hexp]
  have hcl : c / lam ^ 2 ≤ 1 / 10 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / 4 : ℝ) ≤ lam ^ 2 := by nlinarith
    rw [hc]; nlinarith
  have hP : (N : ℝ) ^ ((9 : ℝ) / 10) ≤ (N : ℝ) ^ (1 - c / lam ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  have hP1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - c / lam ^ 2) :=
    Real.one_le_rpow hN1.le (by linarith)
  have hNZ : (N : ℝ) * Z = 1024 * (1 + Real.log N) * (N : ℝ) ^ (1 - c / lam ^ 2) := by
    simp only [Z]
    rw [show (1 - c / lam ^ 2) = 1 + (-(c / lam ^ 2)) by ring, Real.rpow_add hN0, Real.rpow_one]
    ring
  have hMM : (M : ℝ) * M ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
    calc (M : ℝ) * M ≤ (N : ℝ) ^ ((9 : ℝ) / 20) * (N : ℝ) ^ ((9 : ℝ) / 20) :=
          mul_le_mul hMhi hMhi (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num
  have hlog1 : (1 : ℝ) ≤ 1 + Real.log N := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) * M := by positivity
  calc ‖∑ n ∈ Ioc N R, (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ _ := hshift
    _ ≤ (1 / ((M : ℝ) * M)) * (N * ((M : ℝ) ^ 2 * (Z + 2 / N))) + 2 * M * M := by
        gcongr
    _ = (N : ℝ) * Z + 2 + 2 * ((M : ℝ) * M) := by field_simp
    _ ≤ 1024 * (1 + Real.log N) * (N : ℝ) ^ (1 - c / lam ^ 2) +
          2 * (1 + Real.log N) * (N : ℝ) ^ (1 - c / lam ^ 2) +
          2 * (1 + Real.log N) * (N : ℝ) ^ (1 - c / lam ^ 2) := by
        rw [hNZ]
        have e1 : (2 : ℝ) ≤ 2 * (1 + Real.log N) * (N : ℝ) ^ (1 - c / lam ^ 2) := by
          nlinarith
        have e2 : 2 * ((M : ℝ) * M) ≤ 2 * (1 + Real.log N) * (N : ℝ) ^ (1 - c / lam ^ 2) := by
          have : 0 ≤ (N : ℝ) ^ (1 - c / lam ^ 2) := by positivity
          nlinarith
        linarith
    _ = _ := by ring

/-- Abel's summation identity on `(N, R]`. -/
private lemma abel_id (N : ℕ) (w : ℕ → ℝ) (f : ℕ → ℂ) : ∀ R, N ≤ R →
    ∑ k ∈ Ioc N R, (w k : ℂ) * f k = (w (R + 1) : ℂ) * (∑ j ∈ Ioc N R, f j) +
      ∑ k ∈ Ioc N R, ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Ioc N k, f j) := by
  intro R hR
  induction R, hR using Nat.le_induction with
  | base => simp
  | succ R hNR ih =>
    have h : N ≤ R := hNR
    simp only [Finset.sum_Ioc_succ_top h, ih]
    push_cast; ring

private lemma telescope (N : ℕ) (w : ℕ → ℝ) : ∀ R, N ≤ R →
    ∑ k ∈ Ioc N R, (w k - w (k + 1)) = w (N + 1) - w (R + 1) := by
  intro R hR
  induction R, hR using Nat.le_induction with
  | base => simp
  | succ R hNR ih => rw [Finset.sum_Ioc_succ_top (by omega), ih]; ring

private lemma abel_le (N R : ℕ) (hNR : N ≤ R) (w : ℕ → ℝ) (f : ℕ → ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hw0 : ∀ k, N < k → 0 ≤ w k) (hw : ∀ k, N < k → w (k + 1) ≤ w k)
    (hB : ∀ R', N < R' → R' ≤ R → ‖∑ j ∈ Ioc N R', f j‖ ≤ B) :
    ‖∑ k ∈ Ioc N R, (w k : ℂ) * f k‖ ≤ w (N + 1) * B := by
  have hF : ∀ R', N ≤ R' → R' ≤ R → ‖∑ j ∈ Ioc N R', f j‖ ≤ B := by
    intro R' h1 h2
    rcases eq_or_lt_of_le h1 with h | h
    · subst h; simpa using hB0
    · exact hB R' h h2
  rw [abel_id N w f R hNR]
  have hwR : 0 ≤ w (R + 1) := hw0 _ (by omega)
  calc ‖(w (R + 1) : ℂ) * (∑ j ∈ Ioc N R, f j) +
        ∑ k ∈ Ioc N R, ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Ioc N k, f j)‖
      ≤ w (R + 1) * B + ∑ k ∈ Ioc N R, (w k - w (k + 1)) * B := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwR]
          exact mul_le_mul_of_nonneg_left (hF R hNR le_rfl) hwR
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          simp only [mem_Ioc] at hk
          have h0 : 0 ≤ w k - w (k + 1) := by linarith [hw k hk.1]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
          exact mul_le_mul_of_nonneg_left (hF k hk.1.le hk.2) h0
    _ = w (N + 1) * B := by
        rw [← Finset.sum_mul, telescope N w R hNR]; ring

private lemma cpow_split (k : ℕ) (hk : 0 < k) (σ t : ℝ) :
    (k : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      (((k : ℝ) ^ (-σ) : ℝ) : ℂ) * (k : ℂ) ^ (-(t : ℂ) * I) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show -((σ : ℂ) + (t : ℂ) * I) = ((-σ : ℝ) : ℂ) + (-(t : ℂ) * I) by push_cast; ring,
    Complex.cpow_add _ _ hk0, Complex.ofReal_cpow (by positivity)]
  simp

private lemma block_bound (t σ : ℝ) (N R : ℕ) (ht : 1 < t) (hσ : 0 < σ) (hN : 1024 ≤ N)
    (hNt : (N : ℝ) ≤ t ^ 2) (hNR : N ≤ R) (hR : R ≤ 2 * N) :
    ‖∑ k ∈ Ioc N R, (k : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      1028 * (1 + Real.log N) *
        (N : ℝ) ^ (1 - σ - (1 / 10 ^ 9 : ℝ) * (Real.log N / Real.log t) ^ 2) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  set B := 1028 * (1 + Real.log N) *
    (N : ℝ) ^ (1 - (1 / 10 ^ 9 : ℝ) * (Real.log N / Real.log t) ^ 2)
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log N := Real.log_nonneg hN1.le
    positivity
  have hsplit : ∑ k ∈ Ioc N R, (k : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      ∑ k ∈ Ioc N R, (((k : ℝ) ^ (-σ) : ℝ) : ℂ) * (k : ℂ) ^ (-(t : ℂ) * I) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [mem_Ioc] at hk
    exact cpow_split k (by omega) σ t
  rw [hsplit]
  have h := abel_le N R hNR (fun k => (k : ℝ) ^ (-σ)) (fun k => (k : ℂ) ^ (-(t : ℂ) * I)) B hB0
    (fun k _ => by positivity)
    (fun k hk => by
      have h1 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      exact Real.rpow_le_rpow_of_nonpos h1 (by push_cast; linarith) (by linarith))
    (fun R' h1 h2 => vk_sum t N R' ht hN hNt h1 (by omega))
  refine h.trans ?_
  have e1 : ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos hN0 (by push_cast; linarith) (by linarith)
  calc ((N + 1 : ℕ) : ℝ) ^ (-σ) * B ≤ (N : ℝ) ^ (-σ) * B := mul_le_mul_of_nonneg_right e1 hB0
    _ = _ := by
        simp only [B]
        rw [show (1 - σ - (1 / 10 ^ 9 : ℝ) * (Real.log N / Real.log t) ^ 2) =
          -σ + (1 - (1 / 10 ^ 9 : ℝ) * (Real.log N / Real.log t) ^ 2) by ring, Real.rpow_add hN0]
        ring

private lemma sum_blocks (f : ℕ → ℂ) (a b : ℕ) (hab : a ≤ b) : ∀ I : ℕ,
    ∑ i ∈ range I, ∑ k ∈ Ioc (min (a * 2 ^ i) b) (min (a * 2 ^ (i + 1)) b), f k =
      ∑ k ∈ Ioc a (min (a * 2 ^ I) b), f k := by
  intro I
  induction I with
  | zero => simp
  | succ I ih =>
    rw [Finset.sum_range_succ, ih]
    refine Finset.sum_Ioc_consecutive f ?_ ?_
    · refine le_min ?_ hab
      exact Nat.le_mul_of_pos_right _ (by positivity)
    · exact min_le_min_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))

end

/-! ### Step 3: growth of the zeta function -/

section

open Finset Complex MeasureTheory
open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum
open MetaMathlibExt (bernoulliKernel bernoulliKernel_norm_le)
open MathlibExt.NumberTheory.ZetaClassicalZeroFreeRegionWanted (norm_chapter7NatCpow)

private lemma norm_tail_le {C : ℝ} (hC : ∀ x, ‖bernoulliKernel (2 * 1 + 1) x‖ ≤ C) {s : ℂ}
    (hs : 0 ≤ s.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖powerSumTail 1 (-s) n‖ ≤ C * ((n : ℝ) ^ (-s.re - 2) / (s.re + 2)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set a : ℝ := -s.re - 3 with ha_def
  have ha : a < -1 := by linarith
  have hg : IntegrableOn (fun x : ℝ => C * x ^ a) (Set.Ioi (n : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt ha hn0).const_mul C
  have hexp : (-s - ((2 * 1 + 1 : ℕ) : ℂ)).re = a := by simp [ha_def]
  have hpoint : ∀ x ∈ Set.Ioi (n : ℝ), ‖(x : ℂ) ^ (-s - ((2 * 1 + 1 : ℕ) : ℂ)) *
      (bernoulliKernel (2 * 1 + 1) x : ℂ)‖ ≤ C * x ^ a := by
    intro x hx
    have hxpos : 0 < x := hn0.trans hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, hexp, Complex.norm_real]
    calc x ^ a * ‖bernoulliKernel (2 * 1 + 1) x‖ ≤ x ^ a * C :=
          mul_le_mul_of_nonneg_left (hC x) (Real.rpow_nonneg hxpos.le a)
      _ = C * x ^ a := by ring
  have hnorm := norm_integral_le_of_norm_le hg ((ae_restrict_mem measurableSet_Ioi).mono hpoint)
  have hint : ∫ x in Set.Ioi (n : ℝ), C * x ^ a = C * (-(n : ℝ) ^ (a + 1) / (a + 1)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hn0]
  have hT : powerSumTail 1 (-s) n = ∫ x in Set.Ioi (n : ℝ),
      (x : ℂ) ^ (-s - ((2 * 1 + 1 : ℕ) : ℂ)) * (bernoulliKernel (2 * 1 + 1) x : ℂ) := by
    rw [powerSumTail_eq_integral]
  rw [hT]
  calc _ ≤ ∫ x in Set.Ioi (n : ℝ), C * x ^ a := hnorm
    _ = C * (-(n : ℝ) ^ (a + 1) / (a + 1)) := hint
    _ = C * ((n : ℝ) ^ (-s.re - 2) / (s.re + 2)) := by
        rw [ha_def]; congr 1; rw [show -s.re - 3 + 1 = -s.re - 2 by ring, neg_div, ← div_neg]
        congr 1; ring

private lemma zeta_approx {C : ℝ} (hC : ∀ x, ‖bernoulliKernel (2 * 1 + 1) x‖ ≤ C) (s : ℂ)
    (ht : 4 ≤ s.im) (hσ1 : 1 / 2 ≤ s.re) (hσ2 : s.re ≤ 3) (n0 : ℕ) (hn0 : s.im ^ 2 ≤ n0)
    (hn0' : (n0 : ℝ) ≤ s.im ^ 2 + 1) :
    ‖riemannZeta s - chapter7PowerSum (-s) n0‖ ≤ 4 + C := by
  set σ := s.re
  set t := s.im
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have ht0 : 0 < t := by linarith
  have hn0R : (16 : ℝ) ≤ n0 := by nlinarith
  have hn0pos : 0 < n0 := by
    have : (0 : ℝ) < n0 := by linarith
    exact_mod_cast this
  have hn1 : 1 < n0 := by
    have : (1 : ℝ) < n0 := by linarith
    exact_mod_cast this
  have hs1 : -s ≠ -1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hexp := chapter7PowerSum_exact_expansion (-s) 1 n0 hs1 one_pos (by simp; linarith) hn1
  rw [neg_neg, Finset.sum_range_one] at hexp
  have hdiff : riemannZeta s - chapter7PowerSum (-s) n0 =
      -(chapter7NatCpow n0 (-s + 1) / (-s + 1)) - chapter7NatCpow n0 (-s) / 2 -
        chapter7Entry1Term (-s) n0 0 + powerSumRemainderFactor 1 (-s) * powerSumTail 1 (-s) n0 := by
    rw [hexp]; ring
  rw [hdiff]
  have hns : ‖s‖ ≤ t + 3 := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 3 + t := by rw [abs_of_pos (by linarith), abs_of_pos ht0]; linarith
      _ = t + 3 := by ring
  -- term 1
  have e1 : ‖chapter7NatCpow n0 (-s + 1) / (-s + 1)‖ ≤ 2 := by
    rw [norm_div, norm_chapter7NatCpow hn0pos]
    have hden : t ≤ ‖-s + 1‖ := by
      calc t = |(-s + 1).im| := by simp [abs_of_pos ht0, t]
        _ ≤ ‖-s + 1‖ := Complex.abs_im_le_norm _
    have hnum : (n0 : ℝ) ^ (-s + 1).re ≤ 2 * t := by
      have hre : (-s + 1).re = 1 - σ := by simp [σ]; ring
      rw [hre]
      calc (n0 : ℝ) ^ (1 - σ) ≤ (n0 : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Real.sqrt n0 := (Real.sqrt_eq_rpow _).symm
        _ ≤ 2 * t := by
            rw [Real.sqrt_le_left (by linarith)]
            nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- term 2
  have e2 : ‖chapter7NatCpow n0 (-s) / 2‖ ≤ 1 / 2 := by
    rw [norm_div, norm_chapter7NatCpow hn0pos]
    have : (n0 : ℝ) ^ (-s).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp [σ] at *; linarith)
    simp only [Complex.norm_ofNat]; linarith
  -- term 3
  have e3 : ‖chapter7Entry1Term (-s) n0 0‖ ≤ 1 := by
    simp only [chapter7Entry1Term, chapter7FallingGammaRatio]
    rw [norm_mul, norm_mul, norm_chapter7NatCpow hn0pos]
    norm_num [bernoulli_two, Finset.prod_range_one]
    have hp : (n0 : ℝ) ^ (-s.re - 2 + 1) ≤ 1 / t ^ 2 := by
      calc (n0 : ℝ) ^ (-s.re - 2 + 1) ≤ (n0 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 / n0 := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / t ^ 2 := one_div_le_one_div_of_le (by positivity) hn0
    have h0 : 0 ≤ (n0 : ℝ) ^ (-s.re - 2 + 1) := by positivity
    calc 1 / 12 * ‖s‖ * (n0 : ℝ) ^ (-s.re - 2 + 1) ≤ 1 / 12 * (t + 3) * (1 / t ^ 2) := by
          gcongr
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, mul_one_div, div_le_one (by positivity)]
          nlinarith
  -- term 4
  have e4 : ‖powerSumRemainderFactor 1 (-s) * powerSumTail 1 (-s) n0‖ ≤ C := by
    rw [norm_mul]
    have hR : ‖powerSumRemainderFactor 1 (-s)‖ ≤ (t + 5) ^ 3 / 6 := by
      rw [powerSumRemainderFactor_eq]
      simp only [chapter7FallingGammaRatio, Finset.prod_range_succ, Finset.prod_range_zero]
      rw [norm_div]
      norm_num
      have h1 : ‖-s - 1‖ ≤ ‖s‖ + 1 := by
        calc ‖-s - 1‖ ≤ ‖-s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖s‖ + 1 := by simp
      have h2 : ‖-s - 2‖ ≤ ‖s‖ + 2 := by
        calc ‖-s - 2‖ ≤ ‖-s‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
          _ = ‖s‖ + 2 := by simp
      have : ‖s‖ * ‖-s - 1‖ * ‖-s - 2‖ ≤ (t + 5) ^ 3 := by
        calc ‖s‖ * ‖-s - 1‖ * ‖-s - 2‖ ≤ (t + 5) * (t + 5) * (t + 5) := by
              gcongr
              · linarith
              · linarith
              · linarith
          _ = (t + 5) ^ 3 := by ring
      linarith
    have hT := norm_tail_le hC (s := s) (by linarith) n0 (by omega)
    have hT' : ‖powerSumTail 1 (-s) n0‖ ≤ C / (2 * t ^ 4) := by
      refine hT.trans ?_
      have hp : (n0 : ℝ) ^ (-s.re - 2) ≤ 1 / t ^ 4 := by
        calc (n0 : ℝ) ^ (-s.re - 2) ≤ (n0 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 1 / (n0 : ℝ) ^ 2 := by
              rw [Real.rpow_neg (by linarith), one_div]; norm_num
          _ ≤ 1 / t ^ 4 := by
              apply one_div_le_one_div_of_le (by positivity)
              calc t ^ 4 = (t ^ 2) ^ 2 := by ring
                _ ≤ (n0 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn0 2
      have h0 : 0 ≤ (n0 : ℝ) ^ (-s.re - 2) := by positivity
      rw [mul_div_assoc']
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have : (n0 : ℝ) ^ (-s.re - 2) * t ^ 4 ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hp; linarith
      nlinarith
    calc ‖powerSumRemainderFactor 1 (-s)‖ * ‖powerSumTail 1 (-s) n0‖ ≤
        (t + 5) ^ 3 / 6 * (C / (2 * t ^ 4)) := by gcongr
      _ ≤ C := by
          rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
          have : (t + 5) ^ 3 ≤ 12 * t ^ 4 := by nlinarith [sq_nonneg (t - 4), sq_nonneg t]
          nlinarith
  calc ‖-(chapter7NatCpow n0 (-s + 1) / (-s + 1)) - chapter7NatCpow n0 (-s) / 2 -
        chapter7Entry1Term (-s) n0 0 + powerSumRemainderFactor 1 (-s) * powerSumTail 1 (-s) n0‖
      ≤ ‖chapter7NatCpow n0 (-s + 1) / (-s + 1)‖ + ‖chapter7NatCpow n0 (-s) / 2‖ +
          ‖chapter7Entry1Term (-s) n0 0‖ +
          ‖powerSumRemainderFactor 1 (-s) * powerSumTail 1 (-s) n0‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_neg]
    _ ≤ 2 + 1 / 2 + 1 + C := by linarith
    _ ≤ 4 + C := by linarith

private lemma sum_inv_le (X : ℕ) : ∑ k ∈ Icc 1 X, (1 / (k : ℝ)) ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

private lemma trivial_range (X : ℕ) (hX : 1 ≤ X) (s : ℂ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hσ : 1 - θ ≤ s.re) :
    ‖∑ k ∈ Icc 1 X, (k : ℂ) ^ (-s)‖ ≤ (X : ℝ) ^ θ * (1 + Real.log X) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  calc ‖∑ k ∈ Icc 1 X, (k : ℂ) ^ (-s)‖ ≤ ∑ k ∈ Icc 1 X, ‖(k : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc 1 X, (X : ℝ) ^ θ * (1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [mem_Icc] at hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
        calc (k : ℝ) ^ (-s.re) ≤ (k : ℝ) ^ (θ - 1) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk.1) (by linarith)
          _ = (k : ℝ) ^ θ * (1 / k) := by
              rw [Real.rpow_sub hk0, Real.rpow_one, div_eq_mul_one_div]
          _ ≤ (X : ℝ) ^ θ * (1 / k) := by
              gcongr
              exact_mod_cast hk.2
    _ = (X : ℝ) ^ θ * ∑ k ∈ Icc 1 X, (1 / (k : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_le X) (by positivity)

private lemma vk_range (t σ : ℝ) (X0 n0 : ℕ) (ht : 1 < t) (hσ : 0 < σ) (hX0 : 1024 ≤ X0)
    (hn0 : ∀ N : ℕ, N < n0 → (N : ℝ) ≤ t ^ 2)
    (hcond : ∀ N : ℕ, X0 ≤ N → N < n0 → 1 - σ ≤ (1 / 10 ^ 9 : ℝ) * (Real.log N / Real.log t) ^ 2)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ N : ℕ, X0 ≤ N → N < n0 → 1028 * (1 + Real.log N) ≤ B) :
    ‖∑ k ∈ Ioc X0 n0, (k : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ (Nat.log 2 n0 + 1 : ℕ) * B := by
  rcases le_or_gt n0 X0 with h | h
  · rw [Finset.Ioc_eq_empty (by omega)]; simp only [sum_empty, norm_zero]; positivity
  set f : ℕ → ℂ := fun k => (k : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))
  set I := Nat.log 2 n0 + 1
  have hI : n0 ≤ X0 * 2 ^ I := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n0
    calc n0 ≤ 2 ^ I := this.le
      _ ≤ X0 * 2 ^ I := Nat.le_mul_of_pos_left _ (by omega)
  have hdec := sum_blocks f X0 n0 h.le I
  rw [min_eq_right hI] at hdec
  rw [← hdec]
  calc ‖∑ i ∈ range I, ∑ k ∈ Ioc (min (X0 * 2 ^ i) n0) (min (X0 * 2 ^ (i + 1)) n0), f k‖
      ≤ ∑ i ∈ range I, ‖∑ k ∈ Ioc (min (X0 * 2 ^ i) n0) (min (X0 * 2 ^ (i + 1)) n0), f k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ range I, B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases le_or_gt n0 (X0 * 2 ^ i) with hi | hi
        · rw [min_eq_right hi, min_eq_right (hi.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (by omega)))), Finset.Ioc_self]
          simpa using hB0
        · rw [min_eq_left hi.le]
          set N := X0 * 2 ^ i
          have hXN : X0 ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
          have hNt := hn0 N hi
          have hbb := block_bound t σ N (min (X0 * 2 ^ (i + 1)) n0) ht hσ (hXN.trans' hX0) hNt
            (le_min (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) hi.le)
            ((min_le_left _ _).trans (by rw [pow_succ]; simp only [N]; ring_nf; omega))
          refine hbb.trans ?_
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
          have hexp : (N : ℝ) ^ (1 - σ - (1 / 10 ^ 9 : ℝ) * (Real.log N / Real.log t) ^ 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hcond N hXN hi])
          have hl : 0 ≤ Real.log N := Real.log_nonneg hN1
          calc 1028 * (1 + Real.log N) *
                (N : ℝ) ^ (1 - σ - (1 / 10 ^ 9 : ℝ) * (Real.log N / Real.log t) ^ 2)
              ≤ 1028 * (1 + Real.log N) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
            _ ≤ B := by rw [mul_one]; exact hB N hXN hi
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]

/-- The trivial-range estimate in terms of `L = log t`. -/
private lemma X0_bounds (L : ℝ) (hL : Real.exp 1 ≤ L) :
    let u := Real.log L / L
    let θ := (1 / 1000 : ℝ) * u ^ ((2 : ℝ) / 3)
    let ℓ0 := 1000 * L * u ^ ((1 : ℝ) / 3)
    0 < u ∧ u ≤ 1 ∧ 0 ≤ θ ∧ θ ≤ 1 / 1000 ∧ θ * ℓ0 = Real.log L ∧ ℓ0 ≤ 1000 * L ∧ 0 ≤ ℓ0 ∧
      θ = (1 / 10 ^ 9 : ℝ) * (ℓ0 / L) ^ 2 := by
  intro u θ ℓ0
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hlogL : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hL
  have hu0 : 0 < u := div_pos (by linarith) hL0
  have hu1 : u ≤ 1 := by
    rw [div_le_one hL0]; linarith [Real.log_le_sub_one_of_pos hL0]
  have h23 : u ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hu0.le hu1 (by norm_num)
  have h13 : u ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hu0.le hu1 (by norm_num)
  refine ⟨hu0, hu1, by positivity, by simp only [θ]; linarith, ?_, ?_, by positivity, ?_⟩
  · simp only [θ, ℓ0]
    have : u ^ ((2 : ℝ) / 3) * u ^ ((1 : ℝ) / 3) = u := by
      rw [← Real.rpow_add hu0]; norm_num
    calc 1 / 1000 * u ^ ((2 : ℝ) / 3) * (1000 * L * u ^ ((1 : ℝ) / 3)) =
        L * (u ^ ((2 : ℝ) / 3) * u ^ ((1 : ℝ) / 3)) := by ring
      _ = Real.log L := by rw [this]; simp only [u]; field_simp
  · simp only [ℓ0]; nlinarith
  · simp only [θ, ℓ0]
    have : (u ^ ((1 : ℝ) / 3)) ^ 2 = u ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
    rw [show 1000 * L * u ^ ((1 : ℝ) / 3) / L = 1000 * u ^ ((1 : ℝ) / 3) by field_simp, mul_pow,
      this]
    ring

private lemma zeta_bound_core {C : ℝ} (hC : ∀ x, ‖bernoulliKernel (2 * 1 + 1) x‖ ≤ C) (s : ℂ)
    (ht4 : 4 ≤ s.im) (hL : Real.exp 1 ≤ Real.log s.im)
    (hσ : 1 - (1 / 1000 : ℝ) * (Real.log (Real.log s.im) / Real.log s.im) ^ ((2 : ℝ) / 3) ≤ s.re)
    (hσ3 : s.re ≤ 3) :
    ‖riemannZeta s‖ ≤ 4 + C + 2048 * Real.log s.im * (9 + 1000 * Real.log s.im) +
      (3 + 4 * Real.log s.im) * (1028 * (1 + 2 * Real.log s.im)) := by
  obtain ⟨hu0, hu1, hθ0, hθ1, hθℓ, hℓ0L, hℓ00, hθc⟩ := X0_bounds (Real.log s.im) hL
  set t := s.im with ht_def
  set σ := s.re with hσ_def
  set L := Real.log t with hL_def
  set u := Real.log L / L
  set θ := (1 / 1000 : ℝ) * u ^ ((2 : ℝ) / 3) with hθ
  set ℓ0 := 1000 * L * u ^ ((1 : ℝ) / 3) with hℓ0
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hσ0 : 1 / 2 ≤ σ := by linarith
  have hs : s = (σ : ℂ) + (t : ℂ) * I := (Complex.re_add_im s).symm
  -- the cutoff `n0`
  set n0 := ⌈t ^ 2⌉₊ with hn0
  have hn0a : t ^ 2 ≤ n0 := Nat.le_ceil _
  have hn0b : (n0 : ℝ) ≤ t ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have happrox := zeta_approx hC s ht4 hσ0 hσ3 n0 hn0a hn0b
  -- the cutoff `X0`
  set X0 := max 1024 ⌈Real.exp ℓ0⌉₊ with hX0
  have hX01 : 1024 ≤ X0 := le_max_left _ _
  have hX0e : Real.exp ℓ0 ≤ X0 := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hX0u : (X0 : ℝ) ≤ 2048 * Real.exp ℓ0 := by
    have he1 : 1 ≤ Real.exp ℓ0 := Real.one_le_exp hℓ00
    rcases le_total 1024 ⌈Real.exp ℓ0⌉₊ with h | h
    · rw [hX0, max_eq_right h]
      have := Nat.ceil_lt_add_one (Real.exp_pos ℓ0).le
      linarith
    · rw [hX0, max_eq_left h]; push_cast; linarith
  have hlogX0 : ℓ0 ≤ Real.log X0 := by
    rw [← Real.log_exp ℓ0]; exact Real.log_le_log (Real.exp_pos _) hX0e
  -- split the power sum
  set X1 := min X0 n0 with hX1
  have hX1n : X1 ≤ n0 := min_le_right _ _
  have hn01 : 1 ≤ n0 := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [h] at hn0a; simp at hn0a; nlinarith)
  have hX11 : 1 ≤ X1 := le_min (by omega) hn01
  have hsplit : chapter7PowerSum (-s) n0 = ∑ k ∈ Icc 1 X1, (k : ℂ) ^ (-s) +
      ∑ k ∈ Ioc X1 n0, (k : ℂ) ^ (-s) := by
    have hI : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n => by ext; simp only [mem_Icc, mem_Ioc]; omega
    unfold chapter7PowerSum chapter7NatCpow
    rw [hI n0, hI X1, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le X1) hX1n]
    rfl
  have hfirst : ‖∑ k ∈ Icc 1 X1, (k : ℂ) ^ (-s)‖ ≤ 2048 * L * (9 + 1000 * L) := by
    refine (trivial_range X1 hX11 s θ hθ0 hσ).trans ?_
    have hX1R : (1 : ℝ) ≤ X1 := by exact_mod_cast hX11
    have hX1X0 : (X1 : ℝ) ≤ X0 := by exact_mod_cast min_le_left X0 n0
    have hp : (X1 : ℝ) ^ θ ≤ 2048 * L := by
      calc (X1 : ℝ) ^ θ ≤ (2048 * Real.exp ℓ0) ^ θ :=
            Real.rpow_le_rpow (by linarith) (hX1X0.trans hX0u) hθ0
        _ = (2048 : ℝ) ^ θ * Real.exp (θ * ℓ0) := by
            rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm ℓ0]
        _ ≤ 2048 * L := by
            rw [hθℓ, Real.exp_log hL0]
            refine mul_le_mul_of_nonneg_right ?_ hL0.le
            calc (2048 : ℝ) ^ θ ≤ (2048 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2048 := Real.rpow_one _
    have hl : 1 + Real.log X1 ≤ 9 + 1000 * L := by
      have h1 : Real.log X1 ≤ Real.log (2048 * Real.exp ℓ0) :=
        Real.log_le_log (by linarith) (hX1X0.trans hX0u)
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log 2048 ≤ 8 := by
        rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith
      linarith
    have hl0 : 0 ≤ 1 + Real.log X1 := by have := Real.log_nonneg hX1R; linarith
    exact mul_le_mul hp hl hl0 (by positivity)
  have hsecond : ‖∑ k ∈ Ioc X1 n0, (k : ℂ) ^ (-s)‖ ≤
      (3 + 4 * L) * (1028 * (1 + 2 * L)) := by
    have hB0 : (0 : ℝ) ≤ 1028 * (1 + 2 * L) := by positivity
    have hcount : ((Nat.log 2 n0 + 1 : ℕ) : ℝ) ≤ 3 + 4 * L := by
      have h1 := natLog_le n0 hn01
      have h2 : Real.log n0 ≤ 1 + 2 * L := by
        have : (n0 : ℝ) ≤ 2 * t ^ 2 := by nlinarith
        calc Real.log n0 ≤ Real.log (2 * t ^ 2) := Real.log_le_log (by positivity) this
          _ = Real.log 2 + 2 * L := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
          _ ≤ 1 + 2 * L := by have := Real.log_two_lt_d9; linarith
      push_cast; linarith
    rcases le_total n0 X0 with h | h
    · have : X1 = n0 := min_eq_right h
      rw [this, Finset.Ioc_self, Finset.sum_empty, norm_zero]
      positivity
    · have hX1e : X1 = X0 := min_eq_left h
      rw [hX1e]
      have hv := vk_range t σ X0 n0 (by linarith) (by linarith) hX01
        (fun N hN => le_of_lt (Nat.lt_ceil.1 hN))
        (fun N hXN hNn => by
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
          have hlN : ℓ0 ≤ Real.log N :=
            hlogX0.trans (Real.log_le_log (by positivity) (by exact_mod_cast hXN))
          have : (ℓ0 / L) ^ 2 ≤ (Real.log N / L) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hℓ00 hL0.le) (div_le_div_of_nonneg_right hlN hL0.le) 2
          rw [← hL_def]
          nlinarith)
        (1028 * (1 + 2 * L)) hB0
        (fun N hXN hNn => by
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
          have : Real.log N ≤ 2 * L := by
            have hNt : (N : ℝ) ≤ t ^ 2 := le_of_lt (Nat.lt_ceil.1 hNn)
            calc Real.log N ≤ Real.log (t ^ 2) := Real.log_le_log (by positivity) hNt
              _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
          linarith)
      rw [hs]
      refine hv.trans ?_
      exact mul_le_mul_of_nonneg_right hcount hB0
  calc ‖riemannZeta s‖ = ‖(riemannZeta s - chapter7PowerSum (-s) n0) +
        (∑ k ∈ Icc 1 X1, (k : ℂ) ^ (-s) + ∑ k ∈ Ioc X1 n0, (k : ℂ) ^ (-s))‖ := by
        rw [← hsplit]; ring_nf
    _ ≤ ‖riemannZeta s - chapter7PowerSum (-s) n0‖ + (‖∑ k ∈ Icc 1 X1, (k : ℂ) ^ (-s)‖ +
        ‖∑ k ∈ Ioc X1 n0, (k : ℂ) ^ (-s)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (4 + C) + (2048 * L * (9 + 1000 * L) + (3 + 4 * L) * (1028 * (1 + 2 * L))) :=
        add_le_add happrox (add_le_add hfirst hsecond)
    _ = _ := by ring

private theorem zeta_bound : ∃ t1 : ℝ, 4 ≤ t1 ∧ ∀ s : ℂ, t1 ≤ s.im →
    1 - (1 / 1000 : ℝ) * (Real.log (Real.log s.im) / Real.log s.im) ^ ((2 : ℝ) / 3) ≤ s.re →
    s.re ≤ 3 → ‖riemannZeta s‖ ≤ Real.log s.im ^ 3 := by
  obtain ⟨C, hC⟩ := bernoulliKernel_norm_le 1 one_pos
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set B := 10 ^ 7 + C
  refine ⟨Real.exp B, ?_, fun s hs hσ hσ3 => ?_⟩
  · have : (4 : ℝ) ≤ B := by simp only [B]; linarith
    calc (4 : ℝ) ≤ B := this
      _ ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  have ht4 : 4 ≤ s.im := by
    have : (4 : ℝ) ≤ Real.exp B := by
      have : (4 : ℝ) ≤ B := by simp only [B]; linarith
      linarith [Real.add_one_le_exp B]
    linarith
  have hL : B ≤ Real.log s.im := by
    rw [← Real.log_exp B]; exact Real.log_le_log (Real.exp_pos _) hs
  have he : Real.exp 1 ≤ Real.log s.im := by
    have : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    simp only [B] at hL; linarith
  refine (zeta_bound_core hC s ht4 he hσ hσ3).trans ?_
  set L := Real.log s.im
  have hL7 : 10 ^ 7 ≤ L := by simp only [B] at hL; linarith
  have hCL : C ≤ L := by simp only [B] at hL; linarith
  nlinarith [sq_nonneg L, mul_le_mul_of_nonneg_left hL7 (sq_nonneg L)]

end

/-! ### Step 4: the zero-free region -/

section

open Complex Metric Set

/-- **Landau's lemma for `ζ`.** Suppose `R > 0`, `M > 0`, `|ζ| ≤ |ζ(c)| exp M` on the closed disc
of radius `4R` about `c` (with `4R < Im c`), and `ζ(c) ≠ 0`. If `|s - c| ≤ R / 4` and `Re s > 1`,
then `-Re (ζ'/ζ)(s) ≤ 8M/R - ∑ Re (1 / (s - ρ))` for every finite set `T` of zeros `ρ` with
`|ρ - c| ≤ R`. In `MetaMathlibExt.zero_count_and_norm_logDeriv_sub_le` every zero in the disc of
radius `R` contributes a term with positive real part, so the zeros outside `T` can be dropped. -/
private lemma zeta_landau {c s : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M) (him : 4 * R < c.im)
    (hc : riemannZeta c ≠ 0)
    (hb : ∀ z ∈ closedBall c (4 * R), ‖riemannZeta z‖ ≤ ‖riemannZeta c‖ * Real.exp M)
    (hs : s ∈ closedBall c (R / 4)) (hs1 : 1 < s.re) (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, ρ ∈ closedBall c R ∧ riemannZeta ρ = 0) :
    -(logDeriv riemannZeta s).re ≤ 8 * M / R - ∑ ρ ∈ T, (1 / (s - ρ)).re := by
  have han : AnalyticOnNhd ℂ riemannZeta (closedBall c (4 * R)) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      rintro rfl
      have h := (Complex.abs_im_le_norm (1 - c)).trans (mem_closedBall_iff_norm.mp hz)
      rw [sub_im, one_im, zero_sub, abs_neg] at h
      linarith [le_abs_self c.im]
    exact DifferentiableOn.analyticAt
      (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds hz1)
  have hsub : closedBall c R ⊆ closedBall c (4 * R) := closedBall_subset_closedBall (by linarith)
  have hfin := (isCompact_closedBall c R).inter_riemannZetaZeros_finite
  have hS : ∀ z, z ∈ hfin.toFinset ↔ z ∈ closedBall c R ∧ riemannZeta z = 0 := by
    simp [mem_riemannZetaZeros]
  have h := (abs_re_le_norm _).trans ((zero_count_and_norm_logDeriv_sub_le hR hM han hc hb hS).2 s
    hs (riemannZeta_ne_zero_of_one_le_re hs1.le))
  rw [sub_re, re_sum] at h
  -- a zero of order `m ≥ 1` contributes `m Re (1 / (s - ρ)) ≥ Re (1 / (s - ρ)) ≥ 0`
  have hpos : ∀ ρ ∈ hfin.toFinset, 0 ≤ (1 / (s - ρ)).re ∧
      (1 / (s - ρ)).re ≤ ((analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)).re := by
    intro ρ hρ
    obtain ⟨hρc, hρ0⟩ := (hS ρ).mp hρ
    have hre : ρ.re < 1 := not_le.mp fun h1 => riemannZeta_ne_zero_of_one_le_re h1 hρ0
    have h0 : 0 ≤ (1 / (s - ρ)).re := by
      rw [one_div, inv_re, sub_re]
      exact div_nonneg (by linarith) (normSq_nonneg _)
    have hm : 1 ≤ analyticOrderNatAt riemannZeta ρ := by
      rw [Nat.one_le_iff_ne_zero, analyticOrderNatAt, Ne, ENat.toNat_eq_zero, not_or]
      refine ⟨fun e => (han ρ (hsub hρc)).analyticOrderAt_eq_zero.mp e hρ0, fun e => hc ?_⟩
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall _ _).isPreconnected (hsub hρc) (analyticOrderAt_eq_top.mp e)
        (mem_closedBall_self (by positivity))
    refine ⟨h0, ?_⟩
    rw [div_eq_mul_one_div (analyticOrderNatAt riemannZeta ρ : ℂ), ← ofReal_natCast, re_ofReal_mul]
    exact le_mul_of_one_le_left h0 (by exact_mod_cast hm)
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => (hS ρ).mpr (hT ρ hρ))
    fun ρ hρ _ => (hpos ρ hρ).1).trans (Finset.sum_le_sum fun ρ hρ => (hpos ρ hρ).2)
  linarith [neg_le_abs ((logDeriv riemannZeta s).re - ∑ ρ ∈ hfin.toFinset,
    ((analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)).re)]

private lemma sum_rpow_le (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, ‖LSeries.term 1 (σ : ℂ) n‖ ≤ σ / (σ - 1) := by
  have hsum1 : LSeriesSummable 1 (σ : ℂ) := by
    have := (ArithmeticFunction.LSeriesSummable_zeta_iff (s := (σ : ℂ))).mpr (by simpa using hσ)
    exact (LSeriesSummable_congr _ (fun {n} hn => by simp [hn])).mp this
  have hsum : Summable (fun n : ℕ => ‖LSeries.term 1 (σ : ℂ) n‖) := summable_norm_iff.mpr hsum1
  rw [hsum.tsum_eq_zero_add]
  have e1 : ∀ n : ℕ, ‖LSeries.term 1 (σ : ℂ) (n + 1)‖ = 1 / ((n : ℝ) + 1) ^ σ := by
    intro n
    rw [LSeries.norm_term_eq, ite_eq_right (Nat.succ_ne_zero n)]
    simp
  simp only [LSeries.term_zero, norm_zero, zero_add, e1]
  have h := ZetaAsymptotics.zeta_limit_aux1 hσ
  have h2 : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg fun n => ZetaAsymptotics.term_nonneg _ _
  have h3 : σ / (σ - 1) = 1 + 1 / (σ - 1) := by field_simp; ring
  rw [h3]
  nlinarith

private lemma norm_zeta_ge (s : ℂ) (hs : 1 < s.re) : (s.re - 1) / s.re ≤ ‖riemannZeta s‖ := by
  set σ := s.re
  set S : ℝ := ∑' n : ℕ, ‖LSeries.term 1 (σ : ℂ) n‖ with hS_def
  have hsum1 : LSeriesSummable 1 (σ : ℂ) := by
    have := (ArithmeticFunction.LSeriesSummable_zeta_iff (s := (σ : ℂ))).mpr (by simpa using hs)
    exact (LSeriesSummable_congr _ (fun {n} hn => by simp [hn])).mp this
  have hsum : Summable (fun n : ℕ => ‖LSeries.term 1 (σ : ℂ) n‖) := summable_norm_iff.mpr hsum1
  have hS1 : 1 ≤ S := by
    have h1 : ‖LSeries.term 1 (σ : ℂ) 1‖ = 1 := by simp [LSeries.term]
    have := hsum.le_tsum 1 (fun n _ => norm_nonneg _)
    linarith
  have hSle : S ≤ σ / (σ - 1) := sum_rpow_le σ hs
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  set Lμ := LSeries (fun n => ↑(ArithmeticFunction.moebius n)) s with hLμ
  have hle : ∀ n, ‖LSeries.term (fun n => ↑(ArithmeticFunction.moebius n)) s n‖ ≤
      ‖LSeries.term 1 (σ : ℂ) n‖ := by
    intro n
    calc _ ≤ ‖LSeries.term 1 s n‖ := LSeries.norm_term_le s (by
            simp only [Pi.one_apply, norm_one]
            have := ArithmeticFunction.abs_moebius_le_one (n := n)
            rw [Complex.norm_intCast]
            exact_mod_cast this)
      _ = ‖LSeries.term 1 (σ : ℂ) n‖ := by
            simp only [LSeries.norm_term_eq, Complex.ofReal_re, σ]
  have hμ : ‖Lμ‖ ≤ S := by
    have hs2 : Summable (fun n => ‖LSeries.term (fun n => ↑(ArithmeticFunction.moebius n)) s n‖) :=
      hsum.of_nonneg_of_le (fun n => norm_nonneg _) hle
    calc ‖Lμ‖ ≤ ∑' n, ‖LSeries.term (fun n => ↑(ArithmeticFunction.moebius n)) s n‖ :=
          norm_tsum_le_tsum_norm hs2
      _ ≤ S := hs2.tsum_le_tsum hle hsum
  have h1 : ‖riemannZeta s‖ * ‖Lμ‖ = 1 := by rw [← norm_mul, h, norm_one]
  have hμpos : 0 < ‖Lμ‖ := by
    rcases (norm_nonneg Lμ).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h1; simp at h1
  have hσ0 : 0 < σ - 1 := by linarith
  calc (σ - 1) / σ = 1 / (σ / (σ - 1)) := by field_simp
    _ ≤ 1 / ‖Lμ‖ := one_div_le_one_div_of_le hμpos (hμ.trans hSle)
    _ = ‖riemannZeta s‖ := by field_simp; linarith

private lemma lower_center (R t : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    R / 17 ≤ ‖riemannZeta (((1 + R / 16 : ℝ) : ℂ) + t * I)‖ := by
  have h := norm_zeta_ge (((1 + R / 16 : ℝ) : ℂ) + t * I) (by simp; linarith)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, add_zero,
    zero_mul] at h
  refine le_trans ?_ h
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- `zeta_landau` at the point `1 + δ + it`, for the disc of radius `R` about `1 + R / 16 + it`. -/
private lemma landau_disc {R M t δ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hM : 0 < M) (ht : R < t)
    (hbd : ∀ z ∈ closedBall (((1 + R / 16 : ℝ) : ℂ) + t * I) R,
      ‖riemannZeta z‖ ≤ R / 17 * Real.exp M)
    (hδ0 : 0 < δ) (hδR : δ ≤ R / 16) (T : Finset ℂ)
    (hT : ∀ ρ ∈ T, ρ ∈ closedBall (((1 + R / 16 : ℝ) : ℂ) + t * I) (R / 4) ∧ riemannZeta ρ = 0) :
    -(logDeriv riemannZeta (((1 + δ : ℝ) : ℂ) + t * I)).re ≤
      32 * M / R - ∑ ρ ∈ T, (1 / (((1 + δ : ℝ) : ℂ) + t * I - ρ)).re := by
  have hl := lower_center R t hR hR1
  have h4 : 4 * (R / 4) = R := by ring
  have h := zeta_landau (c := ((1 + R / 16 : ℝ) : ℂ) + t * I) (s := ((1 + δ : ℝ) : ℂ) + t * I)
    (R := R / 4) (by positivity) hM (by simpa [h4] using ht)
    (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hl))
    (fun z hz => (hbd z (by rwa [h4] at hz)).trans (by gcongr)) ?_ (by simpa using hδ0) T hT
  · rwa [show 8 * M / (R / 4) = 32 * M / R by field_simp; ring] at h
  · rw [mem_closedBall, dist_add_right, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith

private lemma landau_step (C2 ε : ℝ)
    (hreal : ∀ δ : ℝ, 0 < δ → δ < ε → -(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re ≤ 1 / δ + C2)
    (γ R M : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hM : 1 ≤ M) (hRγ : R < γ)
    (hbd : ∀ t : ℝ, t = γ ∨ t = 2 * γ → ∀ z ∈ closedBall (((1 + R / 16 : ℝ) : ℂ) + t * I) R,
      ‖riemannZeta z‖ ≤ R / 17 * Real.exp M)
    (hδε : R / (640 * M) < ε) (hδC : 3 * C2 * (R / (640 * M)) ≤ 1 / 4)
    (β : ℝ) (hzero : riemannZeta ((β : ℂ) + γ * I) = 0) (hβ : 1 - 3 * R / 16 ≤ β) :
    R / (4480 * M) ≤ 1 - β := by
  set δ := R / (640 * M) with hδ
  have hM0 : 0 < M := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδR : δ ≤ R / 16 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hβ1 : β < 1 := by
    by_contra h; push Not at h
    exact riemannZeta_ne_zero_of_one_le_re (by simpa using h) hzero
  have hρ : (β : ℂ) + γ * I ∈ closedBall (((1 + R / 16 : ℝ) : ℂ) + γ * I) (R / 4) := by
    rw [mem_closedBall, dist_add_right, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith
  -- height `γ`, keeping the zero `β + iγ`, and height `2γ`, keeping no zero
  have hA := landau_disc hR hR1 hM0 hRγ (hbd γ (.inl rfl)) hδ0 hδR {(β : ℂ) + γ * I}
    (fun ρ h => by rw [Finset.mem_singleton.mp h]; exact ⟨hρ, hzero⟩)
  have hB := landau_disc hR hR1 hM0 (by linarith) (hbd (2 * γ) (.inr rfl)) hδ0 hδR ∅ (by simp)
  rw [Finset.sum_singleton, add_sub_add_right_eq_sub, ← ofReal_sub, ← ofReal_one, ← ofReal_div,
    ofReal_re] at hA
  rw [Finset.sum_empty, sub_zero, ofReal_mul, ofReal_ofNat] at hB
  have hC := hreal δ hδ0 hδε
  have h341 := DirichletCharacter.logDeriv_three_four_one (1 : DirichletCharacter ℂ 1)
    (show 1 < 1 + δ by linarith) γ
  rw [one_pow, DirichletCharacter.LFunction_modOne_eq] at h341
  have hMR : 32 * M / R = 1 / (20 * δ) := by
    rw [hδ]; field_simp; ring
  rw [hMR] at hA hB
  have hσβ : 0 < 1 + δ - β := by linarith
  have h2 : 3 * C2 ≤ 1 / (4 * δ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h3 : 3 * (1 / δ) + 4 * (1 / (20 * δ)) + 1 / (20 * δ) + 1 / (4 * δ) = 7 / (2 * δ) := by
    field_simp; ring
  have key : 4 / (1 + δ - β) ≤ 7 / (2 * δ) := by
    rw [show 4 / (1 + δ - β) = 4 * (1 / (1 + δ - β)) by ring]
    linarith
  rw [div_le_div_iff₀ hσβ (by positivity)] at key
  rw [show R / (4480 * M) = δ / 7 by rw [hδ]; field_simp; ring]
  linarith

private lemma theta_antitone (a b : ℝ) (ha : Real.exp (Real.exp 1) ≤ a) (hab : a ≤ b) :
    (1 / 1000 : ℝ) * (Real.log (Real.log b) / Real.log b) ^ ((2 : ℝ) / 3) ≤
      (1 / 1000 : ℝ) * (Real.log (Real.log a) / Real.log a) ^ ((2 : ℝ) / 3) := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  have hla : Real.exp 1 ≤ Real.log a := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) ha
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hmono := Real.log_div_self_antitoneOn (show Real.log a ∈ Set.Ici (Real.exp 1) from hla)
    (show Real.log b ∈ Set.Ici (Real.exp 1) from hla.trans hlab) hlab
  have hb0 : 0 ≤ Real.log (Real.log b) / Real.log b := by
    have h1 : 1 ≤ Real.log b :=
      le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) (hla.trans hlab)
    exact div_nonneg (Real.log_nonneg h1) (by linarith)
  gcongr

private lemma final_ineq (L Λ L3 M : ℝ) (hΛ : 1 ≤ Λ) (hL : 0 < L) (hLL3 : L ≤ L3) (hL3 : L3 ≤ 2 * L)
    (hΛ3 : Λ ≤ Real.log L3) (hM1 : 1 ≤ M) (hM : M ≤ 30 * Λ) :
    (1 / 10 ^ 10 : ℝ) / (L ^ ((2 : ℝ) / 3) * Λ ^ ((1 : ℝ) / 3)) <
      ((1 / 2000 : ℝ) * (Real.log L3 / L3) ^ ((2 : ℝ) / 3)) / (4480 * M) := by
  have hL30 : 0 < L3 := lt_of_lt_of_le hL hLL3
  have hΛ0 : 0 < Λ := by linarith
  have h1 : (Λ / (2 * L)) ^ ((2 : ℝ) / 3) ≤ (Real.log L3 / L3) ^ ((2 : ℝ) / 3) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact div_le_div₀ (by linarith) hΛ3 hL30 hL3
  have h2 : (Λ / (2 * L)) ^ ((2 : ℝ) / 3) * (L ^ ((2 : ℝ) / 3) * Λ ^ ((1 : ℝ) / 3)) =
      Λ / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Real.div_rpow hΛ0.le (by positivity), Real.mul_rpow (by norm_num) hL.le]
    have e : Λ ^ ((2 : ℝ) / 3) * Λ ^ ((1 : ℝ) / 3) = Λ := by
      rw [← Real.rpow_add hΛ0]; norm_num
    have hLp : 0 < L ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hL _
    have h2p : 0 < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    field_simp
    linarith [e, mul_comm (Λ ^ ((2 : ℝ) / 3)) (Λ ^ ((1 : ℝ) / 3))]
  have h3 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
    calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hD : 0 < L ^ ((2 : ℝ) / 3) * Λ ^ ((1 : ℝ) / 3) := by positivity
  have h4 : Λ / 2 ≤
      (Real.log L3 / L3) ^ ((2 : ℝ) / 3) * (L ^ ((2 : ℝ) / 3) * Λ ^ ((1 : ℝ) / 3)) := by
    calc Λ / 2 ≤ Λ / (2 : ℝ) ^ ((2 : ℝ) / 3) :=
          div_le_div_of_nonneg_left hΛ0.le (by positivity) h3
      _ = _ := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hD.le
  rw [div_lt_div_iff₀ hD (by positivity)]
  nlinarith

private lemma re_im_of_dist (z c : ℂ) (R : ℝ) (h : dist z c ≤ R) :
    c.re - R ≤ z.re ∧ z.re ≤ c.re + R ∧ c.im - R ≤ z.im ∧ z.im ≤ c.im + R := by
  rw [Complex.dist_eq] at h
  have h1 := abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans h)
  have h2 := abs_le.mp ((Complex.abs_im_le_norm (z - c)).trans h)
  rw [sub_re] at h1
  rw [sub_im] at h2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma disc_bound (t1 : ℝ)
    (hζ : ∀ s : ℂ, t1 ≤ s.im →
      1 - (1 / 1000 : ℝ) * (Real.log (Real.log s.im) / Real.log s.im) ^ ((2 : ℝ) / 3) ≤ s.re →
      s.re ≤ 3 → ‖riemannZeta s‖ ≤ Real.log s.im ^ 3)
    (γ R M : ℝ) (hγ1 : t1 + 1 ≤ γ) (hγ3 : Real.exp (Real.exp 1) + 1 ≤ γ) (hR0 : 0 < R)
    (hR1 : R ≤ 1)
    (hθ3 : (1 / 1000 : ℝ) * (Real.log (Real.log (3 * γ)) / Real.log (3 * γ)) ^ ((2 : ℝ) / 3) =
      2 * R)
    (hexpM : Real.exp M = 17 * Real.log (3 * γ) ^ 3 / R) :
    ∀ t : ℝ, t = γ ∨ t = 2 * γ → ∀ z ∈ closedBall (((1 + R / 16 : ℝ) : ℂ) + t * I) R,
      ‖riemannZeta z‖ ≤ R / 17 * Real.exp M := by
  intro t ht z hz
  have hγ0 : 0 < γ := by linarith [Real.exp_pos (Real.exp 1)]
  have hbounds : 1 - R ≤ z.re ∧ z.re ≤ 1 + 2 * R ∧ γ - R ≤ z.im ∧ z.im ≤ 2 * γ + R := by
    obtain ⟨a, b, c, d⟩ := re_im_of_dist _ _ _ (mem_closedBall.mp hz)
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      add_im, mul_im, zero_add, mul_one, add_zero] at a b c d
    rcases ht with rfl | rfl <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hre1, hre2, him1, him2⟩ := hbounds
  have hzim1 : t1 ≤ z.im := by linarith
  have hzim2 : z.im ≤ 3 * γ := by linarith [Real.exp_pos (Real.exp 1)]
  have hzim3 : Real.exp (Real.exp 1) ≤ z.im := by linarith
  have hθ := theta_antitone z.im (3 * γ) hzim3 hzim2
  have hb := hζ z hzim1 (by linarith) (by linarith)
  have hzpos : 1 ≤ z.im := by linarith [Real.add_one_le_exp (Real.exp 1), Real.exp_pos 1]
  have hlz : Real.log z.im ≤ Real.log (3 * γ) := Real.log_le_log (by linarith) hzim2
  have hlz0 : 0 ≤ Real.log z.im := Real.log_nonneg hzpos
  calc ‖riemannZeta z‖ ≤ Real.log z.im ^ 3 := hb
    _ ≤ Real.log (3 * γ) ^ 3 := pow_le_pow_left₀ hlz0 hlz 3
    _ = R / 17 * Real.exp M := by rw [hexpM]; field_simp

private lemma zf_final (C2 ε : ℝ)
    (hreal : ∀ δ : ℝ, 0 < δ → δ < ε → -(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re ≤ 1 / δ + C2)
    (γ R M β L Λ L3 : ℝ) (hR0 : 0 < R) (hR1 : R ≤ 1) (hM1 : 1 ≤ M) (hRγ : R < γ)
    (hbd : ∀ t : ℝ, t = γ ∨ t = 2 * γ → ∀ z ∈ closedBall (((1 + R / 16 : ℝ) : ℂ) + t * I) R,
      ‖riemannZeta z‖ ≤ R / 17 * Real.exp M)
    (hδε : R / (640 * M) < ε) (hδC : 3 * C2 * (R / (640 * M)) ≤ 1 / 4)
    (hzero : riemannZeta ((β : ℂ) + γ * I) = 0)
    (hΛ1 : 1 ≤ Λ) (hL0 : 0 < L) (hLL3 : L ≤ L3) (hL3L : L3 ≤ 2 * L) (hlL3 : Λ ≤ Real.log L3)
    (hM30 : M ≤ 30 * Λ) (hRdef : (1 / 2000 : ℝ) * (Real.log L3 / L3) ^ ((2 : ℝ) / 3) = R)
    (hre : 1 - (1 / 10 ^ 10 : ℝ) / (L ^ ((2 : ℝ) / 3) * Λ ^ ((1 : ℝ) / 3)) ≤ β) : False := by
  have hkey : R / (4480 * M) ≤ 1 - β := by
    rcases le_or_gt (1 - 3 * R / 16) β with h | h
    · exact landau_step C2 ε hreal γ R M hR0 hR1 hM1 hRγ hbd hδε hδC β hzero h
    · have : R / (4480 * M) ≤ 3 * R / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
  have hfin := final_ineq L Λ L3 M hΛ1 hL0 hLL3 hL3L hlL3 hM1 hM30
  rw [hRdef] at hfin
  linarith

private theorem zero_free_pos : ∃ t₀ : ℝ, 3 ≤ t₀ ∧ ∀ s : ℂ, t₀ ≤ s.im →
    1 - (1 / 10 ^ 10 : ℝ) / (Real.log s.im ^ ((2 : ℝ) / 3) *
      Real.log (Real.log s.im) ^ ((1 : ℝ) / 3)) ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨t1, ht14, hζ⟩ := zeta_bound
  obtain ⟨C, ε, hε, hpole⟩ := exists_norm_logDeriv_riemannZeta_le_inv_norm_add
  set C2 := max C 0
  have hC2 : 0 ≤ C2 := le_max_right _ _
  have hreal : ∀ δ : ℝ, 0 < δ → δ < ε →
      -(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re ≤ 1 / δ + C2 := by
    intro δ h0 h1
    have h := hpole δ 0 h0 h1 (by norm_num)
    rw [ofReal_zero, zero_mul, add_zero, add_zero, norm_real, Real.norm_of_nonneg h0.le,
      ← ofReal_one, ← ofReal_add, ← logDeriv_apply] at h
    linarith [neg_le_abs (logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re,
      abs_re_le_norm (logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)), le_max_left C 0]
  set K1 := 1 / ε + C2 + Real.exp 1 + 1 with hK1
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hK1e : Real.exp 1 + 1 ≤ K1 := by
    have : 0 ≤ 1 / ε := by positivity
    linarith
  refine ⟨max (max (t1 + 1) (Real.exp (Real.exp K1))) (Real.exp (Real.exp 1) + 1), ?_,
    fun s hs hre hz => ?_⟩
  · have : (2 : ℝ) ≤ Real.exp (Real.exp 1) := by
      linarith [Real.add_one_le_exp (Real.exp 1)]
    exact le_trans (by linarith) (le_max_right _ _)
  set γ := s.im with hγ
  set β := s.re with hβ
  have hγ1 : t1 + 1 ≤ γ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hγ2 : Real.exp (Real.exp K1) ≤ γ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hγ3 : Real.exp (Real.exp 1) + 1 ≤ γ := le_trans (le_max_right _ _) hs
  have hγ0 : 0 < γ := lt_of_lt_of_le (Real.exp_pos _) hγ2
  set L := Real.log γ with hL
  set Λ := Real.log L with hΛ
  have hLK : Real.exp K1 ≤ L := by
    rw [hL, ← Real.log_exp (Real.exp K1)]; exact Real.log_le_log (Real.exp_pos _) hγ2
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hLK
  have hΛK : K1 ≤ Λ := by
    rw [hΛ, ← Real.log_exp K1]; exact Real.log_le_log (Real.exp_pos _) hLK
  have hΛ1 : 1 ≤ Λ := by linarith
  set L3 := Real.log (3 * γ) with hL3
  have hLL3 : L ≤ L3 := Real.log_le_log hγ0 (by linarith)
  have hL3L : L3 ≤ 2 * L := by
    rw [hL3, Real.log_mul (by norm_num) hγ0.ne']
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have : (4 : ℝ) ≤ L := by
      have : (4 : ℝ) ≤ Real.exp K1 := by linarith [Real.add_one_le_exp K1]
      linarith
    linarith
  have hL30 : 0 < L3 := lt_of_lt_of_le hL0 hLL3
  have hlL3 : Λ ≤ Real.log L3 := Real.log_le_log hL0 hLL3
  have hlL3' : Real.log L3 ≤ 2 * Λ := by
    calc Real.log L3 ≤ Real.log (2 * L) := Real.log_le_log hL30 hL3L
      _ = Real.log 2 + Λ := by rw [Real.log_mul (by norm_num) hL0.ne']
      _ ≤ 2 * Λ := by have := Real.log_two_lt_d9; linarith
  have hL31 : 1 ≤ L3 := by
    have : (1 : ℝ) ≤ L := by linarith [Real.add_one_le_exp K1]
    linarith
  -- the radius
  set u3 := Real.log L3 / L3 with hu3
  have hu30 : 0 < u3 := div_pos (by linarith) hL30
  have hu31 : u3 ≤ 1 := by
    rw [hu3, div_le_one hL30]; linarith [Real.log_le_sub_one_of_pos hL30]
  set R := (1 / 1000 : ℝ) * u3 ^ ((2 : ℝ) / 3) / 2 with hR
  have hR0 : 0 < R := by positivity
  have hRle : R ≤ 1 / 2000 := by
    have : u3 ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hu30.le hu31 (by norm_num)
    rw [hR]; linarith
  have hRlow : 1 / (2000 * L3) ≤ R := by
    have h1 : 1 / L3 ≤ u3 := by
      rw [hu3]; exact div_le_div_of_nonneg_right (by linarith) hL30.le
    have h2 : u3 ≤ u3 ^ ((2 : ℝ) / 3) := by
      calc u3 = u3 ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ u3 ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_ge hu30 hu31 (by norm_num)
    rw [hR]
    calc 1 / (2000 * L3) = (1 / 1000) * (1 / L3) / 2 := by field_simp; ring
      _ ≤ _ := by gcongr; exact h1.trans h2
  -- the exponent `M`
  set M := Real.log (17 * L3 ^ 3 / R) with hM
  have hexpM : Real.exp M = 17 * L3 ^ 3 / R := Real.exp_log (by positivity)
  have hM3 : 3 * Real.log L3 ≤ M := by
    have e : Real.log (L3 ^ 3) = 3 * Real.log L3 := by rw [Real.log_pow]; push_cast; ring
    rw [hM, ← e]
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ hR0]; nlinarith [pow_pos hL30 3]
  have hM1 : 1 ≤ M := by linarith
  have hM30 : M ≤ 30 * Λ := by
    have h1 : 17 * L3 ^ 3 / R ≤ 34000 * L3 ^ 4 := by
      rw [div_le_iff₀ hR0]
      have : 1 ≤ 2000 * L3 * R := by
        rw [div_le_iff₀ (by positivity)] at hRlow; linarith
      nlinarith [pow_pos hL30 3]
    have h2 : M ≤ Real.log 34000 + 4 * Real.log L3 := by
      have e : Real.log (L3 ^ 4) = 4 * Real.log L3 := by rw [Real.log_pow]; push_cast; ring
      rw [hM, ← e, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log 34000 ≤ 11 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h4 := Real.exp_one_gt_d9
      calc (34000 : ℝ) ≤ 2.7182818283 ^ 11 := by norm_num
        _ ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) h4.le 11
        _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hbd := disc_bound t1 hζ γ R M hγ1 hγ3 hR0 (by linarith)
    (by rw [hR, ← hL3, ← hu3]; ring) (by rw [hexpM])
  -- smallness of `δ`
  have hδε : R / (640 * M) < ε := by
    have h1 : R / (640 * M) ≤ 1 / M := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : 1 / ε < M := by linarith
    have h3 : 1 / M < ε := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at h2; linarith
    linarith
  have hδC : 3 * C2 * (R / (640 * M)) ≤ 1 / 4 := by
    have : 0 ≤ 1 / ε := by positivity
    have hCM : C2 ≤ M := by linarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hzero : riemannZeta ((β : ℂ) + γ * I) = 0 := by
    rw [hβ, hγ, Complex.re_add_im]; exact hz
  exact zf_final C2 ε hreal γ R M β L Λ L3 hR0 (by linarith) hM1 (by linarith) hbd hδε hδC
    hzero hΛ1 hL0 hLL3 hL3L hlL3 hM30 (by rw [hR]; ring) hre

end

end VinogradovKorobov

/-- **Vinogradov–Korobov zero-free region.** There are real constants $C > 0$ and $t_0 \ge 3$
such that $\zeta(\sigma + it) \ne 0$ for all real $\sigma$ and $t$ with $|t| \ge t_0$ and
$\sigma \ge 1 - C / \bigl((\log |t|)^{2/3} (\log \log |t|)^{1/3}\bigr)$.

Source: Kampamolla Venkatasubbareddy and Ayyadurai Sankaranarayanan, *On the
Distribution of the Restricted Sequence of Integers 2^{ω(n)}*, INTEGERS 24
(2024), Article A110, Lemma 6 (`integers-2024-A110-lem-6`). -/
public theorem zeta_ne_zero_vinogradov_korobov :
    ∃ C t₀ : ℝ, 0 < C ∧ 3 ≤ t₀ ∧ ∀ s : ℂ, t₀ ≤ |s.im| →
      1 - C / (Real.log |s.im| ^ ((2 : ℝ) / 3) *
          Real.log (Real.log |s.im|) ^ ((1 : ℝ) / 3)) ≤ s.re →
        riemannZeta s ≠ 0 := by
  obtain ⟨t₀, ht₀, h⟩ := VinogradovKorobov.zero_free_pos
  refine ⟨1 / 10 ^ 10, t₀, by norm_num, ht₀, fun s hs hre => ?_⟩
  rcases le_or_gt 0 s.im with him | him
  · rw [abs_of_nonneg him] at hs hre
    exact h s hs hre
  · rw [abs_of_neg him] at hs hre
    have h1 := h ((starRingEnd ℂ) s) (by simpa using hs) (by simpa using hre)
    rw [riemannZeta_conj] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])

end MetaMathlibExt
