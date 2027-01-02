/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Recency gain with one hot page and two cold pages

A two-slot cache serves independent requests for three pages, one hot page with probability
$c$ and two cold pages whose probabilities add up to $t = 1 - c$. Write $x$ for the product of
the two cold probabilities; it ranges over $[0, t^2/4]$, with $x = t^2/4$ exactly for equal cold
probabilities. Under uniform random eviction the stationary weights of the resident pairs are
proportional to the products of their probabilities; under recency eviction the resident pages
are the two latest distinct requests. In stationarity the per-request miss savings of recency
over uniform eviction are $cF(x)$, with $F$ as in `hot_page_recency_gain`. This is proved in
`stationary_miss_savings` for every $c$, below one half too, as long as at least two pages have
positive probability. For $1/2 \le c < 1$, `hot_page_recency_gain` maximizes $cF$.
-/

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The best cold-rate product for the recency-gain function.**
Let $1/2 \le c < 1$, $t = 1 - c$ and $B = t^2/4$. For real $x$ put
$F(x) = 3x/(ct+x) - 2x/t - 2(1+c)x/(c+x)$ and $E(x) = 3ct/(ct+x)^2 - 2/t - 2c(1+c)/(c+x)^2$;
their denominators are positive for $x \ge 0$.
For real $a$ put $\mathrm{test}(a) = 24a(1+a)^3 - (1+3a)^2\left((1+a)^3 + 16a(1-a)\right)$.
Call $x \in [0, B]$ a strict maximizer when $cF(y) < cF(x)$ for every $y \in [0, B]$ with
$y \ne x$. Then $B$ is a strict maximizer if and only if $\mathrm{test}(c) \ge 0$. If
$\mathrm{test}(c) < 0$, some $x$ with $0 < x < B$ and $E(x) = 0$ is a strict maximizer.
Finally, $\mathrm{test}(1/2) < 0 < \mathrm{test}(2/3)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent page requests. The
maximization of $cF$ on $[0, B]$ is proved here; `stationary_miss_savings` derives $cF$ from the
cache. -/
theorem hot_page_recency_gain (c : ℝ) (hc : c ∈ Ico (1 / 2 : ℝ) 1) :
    let t := 1-c; let B := t^2/4
    let F := fun x : ℝ => 3*x/(c*t+x)-2*x/t-2*(1+c)*x/(c+x)
    let E := fun x : ℝ => 3*c*t/(c*t+x)^2-2/t-2*c*(1+c)/(c+x)^2
    let test := fun a : ℝ => 24*a*(1+a)^3-(1+3*a)^2*((1+a)^3+16*a*(1-a))
    let best := fun x => x∈Icc 0 B ∧ ∀ y∈Icc 0 B,y≠x → c*F y<c*F x
    (best B ↔ 0≤test c) ∧ (test c<0 → ∃ x∈Ioo 0 B,E x=0 ∧ best x) ∧
      test (1/2)<0 ∧ 0<test (2/3) := by
  intro t B F E test best
  have low := hc.1; have high := hc.2; have pc : 0<c := by linarith
  have pt : 0<t := sub_pos.mpr high; have cc : t≤c := by dsimp only [t]; linarith
  have small : t≤1/2 := by dsimp only [t]; linarith
  have bp : 0<B := div_pos (sq_pos_of_pos pt) (by norm_num)
  have left x (hx : 0≤x) : 0<c*t+x := add_pos_of_pos_of_nonneg (mul_pos pc pt) hx
  have right x (hx : 0≤x) : 0<c+x := add_pos_of_pos_of_nonneg pc hx
  have ratio x (hx : x∈Icc 0 B) : c*t+x≤(5/4)*t*(c+x) := by
    have cap := hx.2; dsimp only [B] at cap
    nlinarith only [cap,mul_nonneg pt.le (sub_nonneg.mpr cc),mul_nonneg pt.le hx.1]
  have cap x (hx : x∈Icc 0 B) : c*t+x≤(5/8)*(c+x) := by
    nlinarith only [ratio x hx,mul_nonneg (sub_nonneg.mpr small) (right _ hx.1).le]
  have strict x y (hx : x∈Icc 0 B) (hy : y∈Icc 0 B) (ne : y≠x) : F y<F x+(y-x)*E x := by
    have p1 := left _ hx.1; have p2 := left _ hy.1
    have q1 := right _ hx.1; have q2 := right _ hy.1
    let U := (c*t+x)^2*(c*t+y); let V := (c+x)^2*(c+y)
    have pu : 0<U := mul_pos (sq_pos_of_pos p1) p2
    have pv : 0<V := mul_pos (sq_pos_of_pos q1) q2
    have bound : U≤((5/8)*(c+x))^2*((5/4)*t*(c+y)) := by
      exact mul_le_mul (pow_le_pow_left₀ p1.le (cap x hx) 2) (ratio y hy) p2.le (sq_nonneg _)
    have cut : 2*(1+c)*U<3*t*V := by
      have tV := mul_pos pt pv; dsimp only [V] at tV ⊢
      nlinarith only [bound,tV,mul_nonneg (sub_nonneg.mpr high.le) pu.le]
    have pp : 0<3*t/U-2*(1+c)/V := sub_pos.mpr ((div_lt_div_iff₀ pv pu).mpr cut)
    have id : F x+(y-x)*E x-F y=(y-x)^2*c*(3*t/U-2*(1+c)/V) := by
      dsimp only [F,E,U,V]; field_simp [p1.ne',p2.ne',q1.ne',q2.ne',pt.ne']; ring
    exact sub_pos.mp (id ▸ mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pc) pp)
  have l0 := left 0 le_rfl; have r0 := right 0 le_rfl
  have start : 0<E 0 := by
    have id : E 0*(c*t)=1-2*c+2*c^2 := by
      dsimp only [E,t]; field_simp [pc.ne',sub_ne_zero.mpr high.ne']; ring
    have positive : 0<1-2*c+2*c^2 := by nlinarith only [sq_nonneg (c-1/2)]
    exact pos_of_mul_pos_left (id.symm ▸ positive) (mul_pos pc pt).le
  have bb : B∈Icc 0 B := ⟨bp.le,le_rfl⟩
  have atB : E B*(t*(1+3*c)^2*(1+c)^3)=2*test c := by
    have p1 := left _ bp.le; have p2 := right _ bp.le
    dsimp only [E,test]; field_simp [p1.ne',p2.ne',pt.ne']; dsimp only [B,t]; ring
  have posD : 0<t*(1+3*c)^2*(1+c)^3 := by positivity
  have phase : 0≤E B ↔ 0≤test c := by
    rw [←mul_nonneg_iff_of_pos_right posD,atB]; constructor <;> intro h <;> linarith only [h]
  have interior (h : test c<0) : ∃ x∈Ioo 0 B,E x=0 ∧ best x := by
    have endp : E B<0 := lt_of_not_ge (fun z => h.not_ge (phase.mp z))
    have cont : ContinuousOn E (Icc 0 B) := by
      intro x box; have a := sq_pos_of_pos (left x box.1); have b := sq_pos_of_pos (right x box.1)
      dsimp only [E]; fun_prop (disch := first | exact a.ne' | exact b.ne' | exact pt.ne')
    obtain ⟨x,xbox,root⟩ := intermediate_value_Icc' bp.le cont
      (show (0:ℝ)∈Icc (E B) (E 0) from ⟨endp.le,start.le⟩)
    have lo : 0<x := lt_of_le_of_ne xbox.1 (by rintro rfl; linarith only [start,root])
    have hi : x<B := lt_of_le_of_ne xbox.2 (by rintro rfl; linarith only [endp,root])
    refine ⟨x,⟨lo,hi⟩,root,xbox,?_⟩; intro y hy ne
    have h := strict x y xbox hy ne; rw [root,mul_zero,add_zero] at h
    exact mul_lt_mul_of_pos_left h pc
  refine ⟨⟨?_,?_⟩,interior,by norm_num [test],by norm_num [test]⟩
  · intro top; by_contra! bad; obtain ⟨x,hx,_,win⟩ := interior bad
    exact (win.2 B bb hx.2.ne').not_gt (top.2 x win.1 hx.2.ne)
  · intro h; refine ⟨bb,?_⟩; intro y hy ne; apply mul_lt_mul_of_pos_left _ pc
    have v := strict B y bb hy ne
    have neg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (phase.mpr h)
    linarith only [v,neg]

/-- **One request under recency eviction.** The pair `s` lists the two resident pages, the latest
requested one first. A request for that page changes nothing. Any other requested page `k` goes
to the front and the previous front page moves behind it, so a miss evicts the resident page
whose last request is older.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent page requests. The cache
update is defined here. -/
def recencyStep (k : Fin 3) (s : Fin 3 × Fin 3) : Fin 3 × Fin 3 := if k = s.1 then s else (k, s.1)

/-- **One request under uniform random eviction.** The pair `s` lists the pages in the two slots.
A hit changes nothing. On a miss a fair coin picks the slot that receives the requested page `k`.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent page requests. The cache
update is defined here. -/
def randomStep (k : Fin 3) (coin : Bool) (s : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if k = s.1 ∨ k = s.2 then s else if coin then (k, s.2) else (s.1, k)

/-- **Law of the two slots after one more request.** The slots have law `w`. The requested page
has law `p`, the coin is fair, and both are independent of the slots and of each other. A policy
without randomness ignores the coin.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent page requests. The one-step
law of the cache is defined here. -/
noncomputable def nextLaw (p : Fin 3 → ℝ) (step : Fin 3 → Bool → Fin 3 × Fin 3 → Fin 3 × Fin 3)
    (w : Fin 3 × Fin 3 → ℝ) (s : Fin 3 × Fin 3) : ℝ :=
  ∑ u, ∑ k, ∑ coin, if step k coin u = s then w u * p k / 2 else 0

/-- **Stationary law of a two-slot cache.** A probability law on ordered pairs of distinct pages
that one more independent request leaves unchanged.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent page requests. Stationarity
of the cache is defined here. -/
def StationaryLaw (p : Fin 3 → ℝ) (step : Fin 3 → Bool → Fin 3 × Fin 3 → Fin 3 × Fin 3)
    (w : Fin 3 × Fin 3 → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ (∀ i, w (i, i) = 0) ∧ ∑ s, w s = 1 ∧ ∀ s, nextLaw p step w s = w s

/-- **Miss rate.** The probability that the next independent request asks for a page that is in
neither slot, when the slots have law `w`.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent page requests. The miss rate
is defined here. -/
noncomputable def missRate (p : Fin 3 → ℝ) (w : Fin 3 × Fin 3 → ℝ) : ℝ :=
  ∑ s, ∑ k, if k = s.1 ∨ k = s.2 then 0 else w s * p k

-- Below, `i`, `j`, `l` are the three pages in any order. The slots reach `(i, j)` by a hit there or
-- by a miss from `(l, j)` or `(i, l)`.
private theorem random_next (p : Fin 3 → ℝ) {w : Fin 3 × Fin 3 → ℝ} (diag : ∀ i, w (i, i) = 0) :
    (∀ i, nextLaw p randomStep w (i, i) = 0) ∧ ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      nextLaw p randomStep w (i, j) =
        w (i, j) * (p i + p j) + (w (l, j) * p i + w (i, l) * p j) / 2 := by
  constructor
  · intro i; fin_cases i <;>
      simp [nextLaw, Fintype.sum_prod_type, Fin.sum_univ_three, randomStep, diag]
  · intro i j l ij il jl; fin_cases i <;> fin_cases j <;> fin_cases l <;> first
      | exact absurd rfl ij
      | exact absurd rfl il
      | exact absurd rfl jl
      | simp [nextLaw, Fintype.sum_prod_type, Fin.sum_univ_three, randomStep, diag]; ring

-- A request for `i` leads to `(i, j)` from there and from both pairs with `j` in front.
private theorem recency_next (p : Fin 3 → ℝ) {w : Fin 3 × Fin 3 → ℝ} (diag : ∀ i, w (i, i) = 0) :
    (∀ i, nextLaw p (fun k _ => recencyStep k) w (i, i) = 0) ∧ ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      nextLaw p (fun k _ => recencyStep k) w (i, j) = p i * (w (i, j) + w (j, i) + w (j, l)) := by
  constructor
  · intro i; fin_cases i <;>
      simp [nextLaw, Fintype.sum_prod_type, Fin.sum_univ_three, recencyStep, diag]
  · intro i j l ij il jl; fin_cases i <;> fin_cases j <;> fin_cases l <;> first
      | exact absurd rfl ij
      | exact absurd rfl il
      | exact absurd rfl jl
      | simp [nextLaw, Fintype.sum_prod_type, Fin.sum_univ_three, recencyStep, diag]; ring

private theorem third {p : Fin 3 → ℝ} (unit : p 0 + p 1 + p 2 = 1) {i j : Fin 3} (ij : i ≠ j) :
    ∃ l, i ≠ l ∧ j ≠ l ∧ p i + p j + p l = 1 :=
  match i, j, ij with
  | 0, 0, h | 1, 1, h | 2, 2, h => absurd rfl h
  | 0, 1, _ => ⟨2, by decide, by decide, by linear_combination unit⟩
  | 0, 2, _ => ⟨1, by decide, by decide, by linear_combination unit⟩
  | 1, 0, _ => ⟨2, by decide, by decide, by linear_combination unit⟩
  | 1, 2, _ => ⟨0, by decide, by decide, by linear_combination unit⟩
  | 2, 0, _ => ⟨1, by decide, by decide, by linear_combination unit⟩
  | 2, 1, _ => ⟨0, by decide, by decide, by linear_combination unit⟩

private theorem total_eq {w : Fin 3 × Fin 3 → ℝ} (diag : ∀ i, w (i, i) = 0) :
    ∑ s, w s = w (0, 1) + w (0, 2) + w (1, 0) + w (1, 2) + w (2, 0) + w (2, 1) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, diag]; ring

private theorem missRate_eq (p : Fin 3 → ℝ) {w : Fin 3 × Fin 3 → ℝ} (diag : ∀ i, w (i, i) = 0) :
    missRate p w = w (0, 1) * p 2 + w (0, 2) * p 1 + w (1, 0) * p 2 + w (1, 2) * p 0 +
      w (2, 0) * p 1 + w (2, 1) * p 0 := by
  simp [missRate, Fintype.sum_prod_type, Fin.sum_univ_three, diag]; ring

private theorem random_law {p : Fin 3 → ℝ} (nonneg : ∀ i, 0 ≤ p i) (unit : p 0 + p 1 + p 2 = 1)
    (pos : 0 < p 0 * (1 - p 0) + p 1 * p 2) :
    StationaryLaw p randomStep
      (fun s => if s.1 = s.2 then 0 else p s.1 * p s.2 / (2 * (p 0 * (1 - p 0) + p 1 * p 2))) := by
  have diag (i : Fin 3) : (fun s : Fin 3 × Fin 3 => if s.1 = s.2 then 0 else
      p s.1 * p s.2 / (2 * (p 0 * (1 - p 0) + p 1 * p 2))) (i, i) = 0 := by simp
  have cancel : (2 * (p 0 * (1 - p 0) + p 1 * p 2))⁻¹ * (2 * (p 0 * (1 - p 0) + p 1 * p 2)) = 1 :=
    inv_mul_cancel₀ (mul_pos two_pos pos).ne'
  refine ⟨fun s => ?_, diag, ?_, ?_⟩
  · dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (nonneg _) (nonneg _)) (mul_pos two_pos pos).le
  · rw [total_eq diag]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    linear_combination cancel + 2 * (2 * (p 0 * (1 - p 0) + p 1 * p 2))⁻¹ * p 0 * unit
  · rintro ⟨i, j⟩; rcases eq_or_ne i j with rfl|ij
    · exact ((random_next p diag).1 i).trans (diag i).symm
    · obtain ⟨l, il, jl, sum⟩ := third unit ij
      refine ((random_next p diag).2 i j l ij il jl).trans ?_
      simp only [ij, il, jl.symm, ↓reduceIte]
      linear_combination p i * p j / (2 * (p 0 * (1 - p 0) + p 1 * p 2)) * sum

private theorem recency_law {p : Fin 3 → ℝ} (nonneg : ∀ i, 0 ≤ p i) (unit : p 0 + p 1 + p 2 = 1)
    (two : ∀ i, p i < 1) : StationaryLaw p (fun k _ => recencyStep k)
      (fun s => if s.1 = s.2 then 0 else p s.1 * p s.2 / (1 - p s.1)) := by
  have diag (i : Fin 3) : (fun s : Fin 3 × Fin 3 => if s.1 = s.2 then 0 else
      p s.1 * p s.2 / (1 - p s.1)) (i, i) = 0 := by simp
  -- With `i` in front, the page behind it has the conditional law of the other two.
  have front {i j l : Fin 3} (sum : p i + p j + p l = 1) :
      p i * p j / (1 - p i) + p i * p l / (1 - p i) = p i := by
    rw [← add_div, div_eq_iff (sub_pos.mpr (two i)).ne']; linear_combination p i * sum
  refine ⟨fun s => ?_, diag, ?_, ?_⟩
  · dsimp only; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (nonneg _) (nonneg _)) (sub_pos.mpr (two _)).le
  · rw [total_eq diag]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    linear_combination front unit + front (i := 1) (j := 0) (l := 2) (by linear_combination unit) +
      front (i := 2) (j := 0) (l := 1) (by linear_combination unit) + unit
  · rintro ⟨i, j⟩; rcases eq_or_ne i j with rfl|ij
    · exact ((recency_next p diag).1 i).trans (diag i).symm
    · obtain ⟨l, il, jl, sum⟩ := third unit ij
      refine ((recency_next p diag).2 i j l ij il jl).trans ?_
      simp only [ij, ij.symm, jl, ↓reduceIte]
      have cut : p i * p j / (1 - p i) * (1 - p i) = p i * p j :=
        div_mul_cancel₀ _ (sub_pos.mpr (two i)).ne'
      linear_combination p i * front (i := j) (j := i) (l := l) (by linear_combination sum) - cut

-- The six miss flows sit on a cycle and each is the mean of its two neighbours, so all agree.
private theorem random_miss {p : Fin 3 → ℝ} (unit : p 0 + p 1 + p 2 = 1)
    (pos : 0 < p 0 * (1 - p 0) + p 1 * p 2) {w : Fin 3 × Fin 3 → ℝ}
    (law : StationaryLaw p randomStep w) :
    missRate p w = 3 * p 0 * (p 1 * p 2) / (p 0 * (1 - p 0) + p 1 * p 2) := by
  obtain ⟨_, diag, total, next⟩ := law; rw [total_eq diag] at total
  have flow (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (sum : p i + p j + p l = 1) :
      w (i, j) * p l = (w (l, j) * p i + w (i, l) * p j) / 2 := by
    have h := (random_next p diag).2 i j l ij il jl; rw [next] at h
    linear_combination h + w (i, j) * sum
  have a01 := flow 0 1 2 (by decide) (by decide) (by decide) unit
  have a02 := flow 0 2 1 (by decide) (by decide) (by decide) (by linear_combination unit)
  have a10 := flow 1 0 2 (by decide) (by decide) (by decide) (by linear_combination unit)
  have a12 := flow 1 2 0 (by decide) (by decide) (by decide) (by linear_combination unit)
  have a20 := flow 2 0 1 (by decide) (by decide) (by decide) (by linear_combination unit)
  have a21 := flow 2 1 0 (by decide) (by decide) (by decide) (by linear_combination unit)
  have e02 : w (0, 2) * p 1 = w (0, 1) * p 2 := by linarith only [a01, a02, a10, a12, a20, a21]
  have e10 : w (1, 0) * p 2 = w (0, 1) * p 2 := by linarith only [a01, a02, a10, a12, a20, a21]
  have e12 : w (1, 2) * p 0 = w (0, 1) * p 2 := by linarith only [a01, a02, a10, a12, a20, a21]
  have e20 : w (2, 0) * p 1 = w (0, 1) * p 2 := by linarith only [a01, a02, a10, a12, a20, a21]
  have e21 : w (2, 1) * p 0 = w (0, 1) * p 2 := by linarith only [a01, a02, a10, a12, a20, a21]
  have pairs : p 0 * (1 - p 0) + p 1 * p 2 = p 0 * p 1 + p 0 * p 2 + p 1 * p 2 := by
    linear_combination (-p 0) * unit
  rw [missRate_eq p diag, eq_div_iff pos.ne', pairs]
  linear_combination (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) * (e02 + e10 + e12 + e20 + e21) +
    3 * p 0 * p 1 * p 2 * total - 3 * p 0 * p 2 * (e02 + e20) - 3 * p 0 * p 1 * e10 -
    3 * p 1 * p 2 * (e12 + e21)

-- The front page has law `p`, and this fixes the law of the ordered pair.
private theorem recency_miss {p : Fin 3 → ℝ} (unit : p 0 + p 1 + p 2 = 1) (two : ∀ i, p i < 1)
    {w : Fin 3 × Fin 3 → ℝ} (law : StationaryLaw p (fun k _ => recencyStep k) w) :
    missRate p w = 2 * p 0 * (p 1 * p 2) * (1 / (1 - p 0) + (1 + p 0) / (p 0 + p 1 * p 2)) := by
  obtain ⟨_, diag, total, next⟩ := law; rw [total_eq diag] at total
  have step (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
      w (i, j) = p i * (w (i, j) + w (j, i) + w (j, l)) :=
    (next _).symm.trans ((recency_next p diag).2 i j l ij il jl)
  have h01 := step 0 1 2 (by decide) (by decide) (by decide)
  have h02 := step 0 2 1 (by decide) (by decide) (by decide)
  have h10 := step 1 0 2 (by decide) (by decide) (by decide)
  have h12 := step 1 2 0 (by decide) (by decide) (by decide)
  have h20 := step 2 0 1 (by decide) (by decide) (by decide)
  have h21 := step 2 1 0 (by decide) (by decide) (by decide)
  have r0 : w (0, 1) + w (0, 2) = p 0 := by linear_combination h01 + h02 + p 0 * total
  have r1 : w (1, 0) + w (1, 2) = p 1 := by linear_combination h10 + h12 + p 1 * total
  have r2 : w (2, 0) + w (2, 1) = p 2 := by linear_combination h20 + h21 + p 2 * total
  have a01 : w (0, 1) * (1 - p 0) = p 0 * p 1 := by linear_combination h01 + p 0 * r1
  have a02 : w (0, 2) * (1 - p 0) = p 0 * p 2 := by linear_combination h02 + p 0 * r2
  have a10 : w (1, 0) * (1 - p 1) = p 1 * p 0 := by linear_combination h10 + p 1 * r0
  have a12 : w (1, 2) * (1 - p 1) = p 1 * p 2 := by linear_combination h12 + p 1 * r2
  have a20 : w (2, 0) * (1 - p 2) = p 2 * p 0 := by linear_combination h20 + p 2 * r0
  have a21 : w (2, 1) * (1 - p 2) = p 2 * p 1 := by linear_combination h21 + p 2 * r1
  have pos : 0 < p 0 + p 1 * p 2 := by
    rw [show p 0 + p 1 * p 2 = (1 - p 1) * (1 - p 2) by linear_combination unit]
    exact mul_pos (sub_pos.mpr (two 1)) (sub_pos.mpr (two 2))
  have hot : w (0, 1) * p 2 + w (0, 2) * p 1 = 2 * p 0 * (p 1 * p 2) / (1 - p 0) := by
    rw [eq_div_iff (sub_pos.mpr (two 0)).ne']; linear_combination p 2 * a01 + p 1 * a02
  have cold : w (1, 0) * p 2 + w (1, 2) * p 0 + w (2, 0) * p 1 + w (2, 1) * p 0 =
      2 * p 0 * (p 1 * p 2) * (1 + p 0) / (p 0 + p 1 * p 2) := by
    rw [eq_div_iff pos.ne']
    linear_combination (1 - p 2) * (p 2 * a10 + p 0 * a12) + (1 - p 1) * (p 1 * a20 + p 0 * a21) +
      (w (1, 0) * p 2 + w (1, 2) * p 0 + w (2, 0) * p 1 + w (2, 1) * p 0 -
        2 * p 0 * p 1 * p 2) * unit
  rw [missRate_eq p diag]; linear_combination hot + cold

/-- **Recency eviction saves $cF(x)$ misses per request, for every hot share.** A two-slot cache
serves independent requests for the pages $0,1,2$ with probabilities $p_0,p_1,p_2$. Assume that
no page has probability one, that is, at least two pages have positive probability. Put
$c=p_0$, $t=1-c$, $x=p_1p_2$ and $F(x)=3x/(ct+x)-2x/t-2(1+c)x/(c+x)$, as in
`hot_page_recency_gain`.

Under uniform random eviction the law with mass $p_ip_j/(2(ct+x))$ at each ordered pair of
distinct pages is stationary, and every stationary law misses with probability $3cx/(ct+x)$.
Under recency eviction the law with mass $p_ip_j/(1-p_i)$ at $(i,j)$, latest page first, is
stationary, and every stationary law misses with probability $2cx(1/t+(1+c)/(c+x))$. So in
stationarity recency saves $cF(x)$ misses per request over uniform eviction. No lower bound on
$c$ is needed; the bound $c\ge1/2$ is only used to maximize $cF$. With a single requested page
the formulas can have zero denominators.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent page requests. The
stationary laws, miss rates and savings are proved here. -/
theorem stationary_miss_savings (p : Fin 3 → ℝ) (nonneg : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1)
    (two : ∀ i, p i < 1) :
    let c := p 0; let t := 1 - c; let x := p 1 * p 2
    let F := fun x : ℝ => 3 * x / (c * t + x) - 2 * x / t - 2 * (1 + c) * x / (c + x)
    let recency := fun (k : Fin 3) (_ : Bool) => recencyStep k
    StationaryLaw p randomStep
        (fun s => if s.1 = s.2 then 0 else p s.1 * p s.2 / (2 * (c * t + x))) ∧
      StationaryLaw p recency (fun s => if s.1 = s.2 then 0 else p s.1 * p s.2 / (1 - p s.1)) ∧
      ∀ u w, StationaryLaw p randomStep u → StationaryLaw p recency w →
        missRate p u = 3 * c * x / (c * t + x) ∧
          missRate p w = 2 * c * x * (1 / t + (1 + c) / (c + x)) ∧
          missRate p u - missRate p w = c * F x := by
  intro c t x F recency
  rw [Fin.sum_univ_three] at unit
  have pos : 0 < p 0 * (1 - p 0) + p 1 * p 2 := by
    rcases (nonneg 0).eq_or_lt with zero|hot
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (nonneg 0) (sub_pos.mpr (two 0)).le)
        (mul_pos (by linarith only [unit, zero, two 2]) (by linarith only [unit, zero, two 1]))
    · exact add_pos_of_pos_of_nonneg (mul_pos hot (sub_pos.mpr (two 0)))
        (mul_nonneg (nonneg 1) (nonneg 2))
  refine ⟨random_law nonneg unit pos, recency_law nonneg unit two, fun u w hu hw => ?_⟩
  have mu := random_miss unit pos hu; have mw := recency_miss unit two hw
  refine ⟨mu, mw, ?_⟩; rw [mu, mw]; dsimp only [F, c, t, x]; ring

end MathlibExt.Probability
