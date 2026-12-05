/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts

/-!
# Symmetric peaks and valleys in compositions (complete)

Proves the remaining four statements from Walaa Asakly and Noor Kezil, *The Heights of Symmetric
Peaks and the Depths of Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026),
Article A65:

* `symmetricValleyDepthSum_compositions_length` (Theorem 4(a)): total symmetric valley depth over
  compositions of `n` with `k > 3` parts.
* `integral_symmetricPeakValley_geometric` (Theorem 5): expectations of symmetric peak/valley
  counts and height/depth sums for `n ≥ 2` i.i.d. geometric random variables with parameter
  `p ∈ (0, 1)`.
* `symmetricPeak_compositions_trivariate_genFun` (Theorem 1): trivariate generating function for
  length, symmetric peak count, and symmetric peak height sum over compositions.
* `symmetricValley_compositions_trivariate_genFun` (Theorem 3): trivariate generating function for
  length, symmetric valley count, and symmetric valley depth sum over compositions.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-! ### Part 1: Total symmetric valley depth for compositions of fixed length `k > 3` -/

private theorem symmetricValleyDepthSum_eq_sum_drop (l : List ℕ) :
    symmetricValleyDepthSum l =
      ∑ i ∈ Finset.range (l.length - 2),
        match l.drop i with
        | a :: b :: c :: _ => if a = c ∧ b < a then a - b else 0
        | _ => 0 := by
  induction l with
  | nil => simp [symmetricValleyDepthSum]
  | cons a t ih =>
    match t with
    | [] => simp [symmetricValleyDepthSum]
    | [b] => simp [symmetricValleyDepthSum]
    | b :: c :: r =>
      have hlen : (a :: b :: c :: r).length - 2 = r.length + 1 := by simp
      have hlen' : (b :: c :: r).length - 2 = r.length := by simp
      rw [symmetricValleyDepthSum, ih, hlen, hlen', Finset.sum_range_succ']
      simp [add_comm]

private def valleyAt (l : List ℕ) (i : ℕ) : ℕ :=
  match l.drop i with
  | a :: b :: c :: _ => if a = c ∧ b < a then a - b else 0
  | _ => 0

private def valleyKey (l : List ℕ) (i : ℕ) : ℕ × ℕ :=
  match l.drop i with
  | a :: b :: _ :: _ => (b, a)
  | _ => (0, 0)

private theorem valleyAt_pos_iff {l : List ℕ} {i m b : ℕ} (hmb : m < b) :
    (0 < valleyAt l i ∧ valleyKey l i = (m, b)) ↔ (l.drop i).take 3 = [b, m, b] := by
  rcases he : l.drop i with _ | ⟨a, _ | ⟨v, _ | ⟨z, t⟩⟩⟩
  · simp [valleyAt, valleyKey, he]
  · simp [valleyAt, valleyKey, he]
  · simp [valleyAt, valleyKey, he]
  · simp only [valleyAt, valleyKey, he, List.take_succ_cons, List.take_zero, List.cons.injEq,
      and_true, Prod.mk.injEq]
    constructor
    · rintro ⟨hpos, rfl, rfl⟩
      by_cases h : a = z ∧ v < a
      · exact ⟨rfl, rfl, h.1.symm⟩
      · simp [h] at hpos
    · rintro ⟨rfl, rfl, rfl⟩
      simp [hmb]

private theorem expand_marked_valley {l : List ℕ} {i m b : ℕ}
    (h : (l.drop i).take 3 = [b, m, b]) :
    l.take i ++ [b, m, b] ++ (l.drop i).drop 3 = l := by
  rw [List.append_assoc, ← h, List.take_append_drop, List.take_append_drop]

open Finset in
private theorem compositionFixedLength_card_aux (s r : ℕ) (hs : 0 < s) (hr : 0 < r) :
    (univ.filter (fun c : Composition s => c.length = r)).card = (s - 1).choose (r - 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let e : Composition (s + 1) ≃ Finset (Fin s) :=
    (compositionEquiv (s + 1)).trans (compositionAsSetEquiv (s + 1))
  have hcard (c : Composition (s + 1)) : (e c).card + 1 = c.length := by
    have h := compositionCuts_length s (e c)
    change (e.symm (e c)).length = (e c).card + 1 at h
    rw [e.symm_apply_apply] at h
    exact h.symm
  have hcount : ((univ : Finset (Fin s)).powersetCard (r - 1)).card = s.choose (r - 1) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [Nat.succ_sub_one, ← hcount]
  apply card_bij (fun c _ => e c)
  · intro c hc
    simp only [mem_powersetCard, subset_univ, true_and]
    have := (mem_filter.mp hc).2
    have := hcard c
    omega
  · intro a _ b _ h
    exact e.injective h
  · intro S hS
    refine ⟨e.symm S, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply S⟩
    have h := hcard (e.symm S)
    rw [e.apply_symm_apply] at h
    have := (mem_powersetCard.mp hS).2
    omega

open Finset in
private theorem marked_card_valley (n k i m b : ℕ) (hi : i ≤ k - 3) (hk : 3 < k)
    (hb : 0 < b) (hm : 0 < m) (hn : 2 * b + m ≤ n) :
    (univ.filter (fun c : Composition n => c.length = k ∧
      (c.blocks.drop i).take 3 = [b, m, b])).card =
    (univ.filter (fun d : Composition (n - 2 * b - m) => d.length = k - 3)).card := by
  let remove (c : Composition n) (h : (c.blocks.drop i).take 3 = [b, m, b]) :
      Composition (n - 2 * b - m) :=
    ⟨c.blocks.take i ++ (c.blocks.drop i).drop 3, fun {j} hj => by
      apply c.blocks_pos
      rw [← expand_marked_valley h]
      simp only [List.mem_append] at hj ⊢
      tauto, by
      have hc := congrArg List.sum (expand_marked_valley h)
      simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, c.blocks_sum] at hc ⊢
      omega⟩
  let insert (d : Composition (n - 2 * b - m)) : Composition n :=
    ⟨d.blocks.take i ++ [b, m, b] ++ d.blocks.drop i, fun {j} hj => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with (hj | rfl | rfl | rfl) | hj
      · exact d.blocks_pos (List.mem_of_mem_take hj)
      · exact hb
      · exact hm
      · exact hb
      · exact d.blocks_pos (List.mem_of_mem_drop hj), by
      have hd := congrArg List.sum (List.take_append_drop i d.blocks)
      simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, d.blocks_sum] at hd ⊢
      omega⟩
  have hins (d : Composition (n - 2 * b - m)) (hd : d.length = k - 3) :
      (insert d).blocks.drop i = [b, m, b] ++ d.blocks.drop i := by
    have hp : (d.blocks.take i).length = i := by simp [List.length_take, d.blocks_length, hd, hi]
    simp only [insert, List.append_assoc, List.drop_left' hp]
  refine card_bij' (fun c hc => remove c (mem_filter.mp hc).2.2) (fun d _ => insert d) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hl, hm'⟩ := (mem_filter.mp hc).2
    have hc' := congrArg List.length (expand_marked_valley hm')
    simp only [List.length_append, List.length_cons, List.length_nil, c.blocks_length, hl] at hc'
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← Composition.blocks_length]
    simp only [remove, List.length_append]
    omega
  · intro d hd
    have hd' := (mem_filter.mp hd).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [← Composition.blocks_length]
      have h := congrArg List.length (List.take_append_drop i d.blocks)
      simp only [List.length_append, d.blocks_length, hd'] at h
      simp only [insert, List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hins d hd']
      rfl
  · intro c hc
    obtain ⟨hc', hmark⟩ := (mem_filter.mp hc).2
    have hp : (c.blocks.take i).length = i := by
      rw [List.length_take, c.blocks_length, hc', min_eq_left (by omega)]
    apply Composition.ext
    simp only [remove, insert, List.take_left' hp, List.drop_left' hp]
    exact expand_marked_valley hmark
  · intro d hd
    have hd' := (mem_filter.mp hd).2
    have hp : (d.blocks.take i).length = i := by simp [List.length_take, d.blocks_length, hd', hi]
    apply Composition.ext
    simp only [remove, insert, List.append_assoc, List.take_left' hp, List.drop_left' hp]
    exact List.take_append_drop i d.blocks

open Finset in
private theorem marked_bounds_valley {n k i m b : ℕ} (c : Composition n)
    (hl : c.length = k) (h : (c.blocks.drop i).take 3 = [b, m, b]) :
    0 < m ∧ 0 < b ∧ 2 * b + m + (k - 3) ≤ n := by
  have hexp := expand_marked_valley h
  have hmem_m : m ∈ c.blocks := by rw [← hexp]; simp
  have hmem_b : b ∈ c.blocks := by rw [← hexp]; simp
  have hm : 0 < m := c.blocks_pos hmem_m
  have hb : 0 < b := c.blocks_pos hmem_b
  let r := c.blocks.take i ++ (c.blocks.drop i).drop 3
  have hr_len : r.length + 3 = k := by
    have := congrArg List.length hexp
    simp only [List.length_append, List.length_cons, List.length_nil, c.blocks_length, hl] at this
    simp only [r, List.length_append]
    omega
  have hr_sum : r.sum + (2 * b + m) = n := by
    have := congrArg List.sum hexp
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, c.blocks_sum] at this
    simp only [r, List.sum_append]
    omega
  have hr_pos : ∀ x ∈ r, 1 ≤ x := by
    intro x hx
    have hxc : x ∈ c.blocks := by
      rw [← hexp]
      simp only [r, List.mem_append] at hx ⊢
      tauto
    exact c.blocks_pos hxc
  have hlen_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
    intro l hl'
    induction l with
    | nil => simp
    | cons x t ih =>
      have hx1 : 1 ≤ x := hl' x (by simp)
      have ht : t.length ≤ t.sum := ih (fun y hy => hl' y (by simp [hy]))
      simp; omega
  have hr_le : r.length ≤ r.sum := hlen_le_sum r hr_pos
  exact ⟨hm, hb, by omega⟩

open Finset in
private theorem sum_valleyAt (n k i : ℕ) (hi : i < k - 2) (hk : 3 < k) :
    ∑ c ∈ univ.filter (fun c : Composition n => c.length = k), valleyAt c.blocks i =
      ∑ m ∈ Icc 1 ((n - k + 1) / 3),
        ∑ b ∈ Icc (m + 1) ((n - m - (k - 3)) / 2),
          (n - 2 * b - m - 1).choose (k - 4) * (b - m) := by
  let mids := Icc 1 ((n - k + 1) / 3)
  let bases (m : ℕ) := Icc (m + 1) ((n - m - (k - 3)) / 2)
  let cs := univ.filter (fun c : Composition n => c.length = k)
  let w (c : Composition n) := valleyAt c.blocks i
  let s := cs.filter (fun c => w c ≠ 0)
  let key (c : Composition n) : Σ _ : ℕ, ℕ :=
    ⟨(valleyKey c.blocks i).1, (valleyKey c.blocks i).2⟩
  have hmap : ∀ c ∈ s, key c ∈ mids.sigma bases := by
    intro c hc
    have hl := (mem_filter.mp (mem_filter.mp hc).1).2
    have hw := (mem_filter.mp hc).2
    rcases he : c.blocks.drop i with _ | ⟨a, _ | ⟨m, _ | ⟨b, t⟩⟩⟩
    · exact (hw (by simp [w, valleyAt, he])).elim
    · exact (hw (by simp [w, valleyAt, he])).elim
    · exact (hw (by simp [w, valleyAt, he])).elim
    have hpos : (if a = b ∧ m < a then a - m else 0) ≠ 0 := by
      simpa only [w, valleyAt, he] using hw
    have hab : a = b ∧ m < a := by
      by_contra h
      apply hpos
      simp [h]
    rcases hab with ⟨rfl, hma⟩
    have ⟨hm, ha, hbound⟩ :=
      marked_bounds_valley c hl (show (c.blocks.drop i).take 3 = [a, m, a] by rw [he]; rfl)
    simp only [key, valleyKey, he, mem_sigma, mids, bases, mem_Icc]
    omega
  calc
    ∑ c ∈ cs, w c = ∑ c ∈ s, w c := (sum_filter_ne_zero cs).symm
    _ = ∑ p ∈ mids.sigma bases, ∑ c ∈ s.filter (fun c => key c = p), w c :=
      (sum_fiberwise_of_maps_to hmap w).symm
    _ = _ := by
      rw [sum_sigma]
      refine sum_congr rfl fun m hm => sum_congr rfl fun b hb => ?_
      have hm' := mem_Icc.mp hm
      have hb' := mem_Icc.mp hb
      have hmb : m < b := by omega
      let fiber := s.filter (fun c => key c = ⟨m, b⟩)
      have hF : fiber = univ.filter (fun c : Composition n => c.length = k ∧
          (c.blocks.drop i).take 3 = [b, m, b]) := by
        ext c
        simp only [fiber, s, cs, w, mem_filter, mem_univ, true_and, key, Sigma.mk.inj_iff,
          heq_eq_eq, ← Nat.pos_iff_ne_zero, and_assoc]
        have heq : (valleyKey c.blocks i).1 = m ∧ (valleyKey c.blocks i).2 = b ↔
            valleyKey c.blocks i = (m, b) :=
          ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
        rw [heq, valleyAt_pos_iff hmb]
      have hconst : ∀ c ∈ fiber, w c = b - m := by
        intro c hc
        have h := (mem_filter.mp (hF ▸ hc)).2.2
        have he : c.blocks.drop i = [b, m, b] ++ (c.blocks.drop i).drop 3 := by
          rw [← h, List.take_append_drop]
        change valleyAt c.blocks i = _
        unfold valleyAt
        rw [he]
        simp [hmb]
      change ∑ c ∈ fiber, w c = _
      have hbound : 2 * b + m + (k - 3) ≤ n := by omega
      rw [sum_eq_card_nsmul hconst, hF,
        marked_card_valley n k i m b (by omega) hk (by omega) hm'.1 (by omega),
        compositionFixedLength_card_aux (n - 2 * b - m) (k - 3) (by omega) (by omega),
        nsmul_eq_mul]
      have hsub : k - 3 - 1 = k - 4 := by omega
      simp [hsub]

/-- **Total depth of symmetric valleys over compositions with $k > 3$ parts.** For natural
numbers $n$ and $k$ with $k > 3$, the sum, over all compositions $c$ of $n$ with exactly $k$
parts, of the total depth of the symmetric valleys of the sequence of parts of $c$ equals
$$(k-2) \sum_{m=1}^{\lfloor (n-k+1)/3 \rfloor} \sum_{b=m+1}^{\lfloor (n-m-(k-3))/2 \rfloor}
\binom{n-2b-m-1}{k-4}(b-m),$$
where a difference of natural numbers that would be negative is read as $0$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 4(a) (`integers-2026-A65-thm-4`). -/
public theorem symmetricValleyDepthSum_compositions_length (n k : ℕ) (hk : 3 < k) :
    ∑ c ∈ Finset.univ.filter (fun c : Composition n => c.length = k),
        symmetricValleyDepthSum c.blocks =
      (k - 2) * ∑ m ∈ Finset.Icc 1 ((n - k + 1) / 3),
        ∑ b ∈ Finset.Icc (m + 1) ((n - m - (k - 3)) / 2),
          (n - 2 * b - m - 1).choose (k - 4) * (b - m) := by
  calc
    _ = ∑ c ∈ Finset.univ.filter (fun c : Composition n => c.length = k),
          ∑ i ∈ Finset.range (k - 2), valleyAt c.blocks i := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [symmetricValleyDepthSum_eq_sum_drop, c.blocks_length, (Finset.mem_filter.mp hc).2]
      rfl
    _ = ∑ i ∈ Finset.range (k - 2),
          ∑ c ∈ Finset.univ.filter (fun c : Composition n => c.length = k),
            valleyAt c.blocks i := Finset.sum_comm
    _ = _ := by
      trans ∑ _i ∈ Finset.range (k - 2),
        ∑ m ∈ Finset.Icc 1 ((n - k + 1) / 3),
          ∑ b ∈ Finset.Icc (m + 1) ((n - m - (k - 3)) / 2),
            (n - 2 * b - m - 1).choose (k - 4) * (b - m)
      · exact Finset.sum_congr rfl fun i hi => sum_valleyAt n k i (Finset.mem_range.mp hi) hk
      · simp

/-! ### Part 2: Expectations for i.i.d. geometric random variables -/

private theorem integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem stat_ofFn_eq_sum {n : ℕ} (f : ℕ → ℕ → ℕ → ℕ)
    (stat : List ℕ → ℕ)
    (hstat_nil : stat [] = 0)
    (hstat_one : ∀ a, stat [a] = 0)
    (hstat_two : ∀ a b, stat [a, b] = 0)
    (hstat_cons : ∀ a b c t, stat (a :: b :: c :: t) = f a b c + stat (b :: c :: t))
    (x : Fin n → ℕ) :
    (stat (List.ofFn x) : ℝ) =
      ∑ i : Fin (n - 2),
        (f (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) (x ⟨i.val + 2, by omega⟩) : ℝ) := by
  have hlist : ∀ l : List ℕ,
      (stat l : ℝ) = ∑ i : Fin (l.length - 2),
        (f (l[i.val]'(by omega)) (l[i.val + 1]'(by omega)) (l[i.val + 2]'(by omega)) : ℝ) := by
    intro l
    induction l with
    | nil => simp [hstat_nil]
    | cons a t ih =>
      match t with
      | [] => simp [hstat_one]
      | [b] => simp [hstat_two]
      | b :: c :: r =>
        rw [hstat_cons, Nat.cast_add, ih]
        have hlen1 : (a :: b :: c :: r).length - 2 = r.length + 1 := by simp
        have hlen2 : (b :: c :: r).length - 2 = r.length := by simp
        let e : Fin ((a :: b :: c :: r).length - 2) ≃ Fin (r.length + 1) :=
          finCongr hlen1
        let e' : Fin ((b :: c :: r).length - 2) ≃ Fin r.length :=
          finCongr hlen2
        rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e'.symm, Fin.sum_univ_succ]
        simp [e, e', Equiv.refl]
  rw [hlist (List.ofFn x)]
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (n - 2))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h
    have hv : i₁.val = i₂.val := congrArg (fun k : Fin (n - 2) => k.val) h
    exact Fin.ext hv
  · intro j _
    exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    simp [List.getElem_ofFn]

private theorem measurePreserving_triple_pi {n : ℕ} (p : unitInterval)
    (i₀ i₁ i₂ : Fin n) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    let ν := geometricMeasure p
    let μ := Measure.pi fun _ : Fin n => ν
    MeasurePreserving (fun x : Fin n → ℕ => ((x i₀, x i₁), x i₂)) μ ((ν.prod ν).prod ν) := by
  intro ν μ
  refine ⟨Measurable.of_discrete, ?_⟩
  rw [Measure.ext_iff_singleton]
  rintro ⟨⟨a, b⟩, c⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : (fun x : Fin n → ℕ => ((x i₀, x i₁), x i₂)) ⁻¹' {((a, b), c)} =
      Set.univ.pi (fun j : Fin n =>
        if j = i₀ then ({a} : Set ℕ) else if j = i₁ then {b} else if j = i₂ then {c}
        else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_univ_pi]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩ j
      split_ifs <;> simp_all
    · intro h
      have h0 := h i₀; simp only [↓reduceIte, Set.mem_singleton_iff] at h0
      have h1 := h i₁; simp only [h01.symm, ↓reduceIte, Set.mem_singleton_iff] at h1
      have h2 := h i₂; simp only [h02.symm, h12.symm, ↓reduceIte, Set.mem_singleton_iff] at h2
      exact ⟨⟨h0, h1⟩, h2⟩
  rw [hpre, Measure.pi_pi]
  have hprod : (∏ j : Fin n, ν (if j = i₀ then {a} else if j = i₁ then {b}
      else if j = i₂ then {c} else Set.univ)) = ν {a} * ν {b} * ν {c} := by
    have hmem : ∀ j : Fin n, j ∉ ({i₀, i₁, i₂} : Finset (Fin n)) →
        ν (if j = i₀ then {a} else if j = i₁ then {b} else if j = i₂ then {c} else Set.univ) =
          1 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2.1, hj.2.2, measure_univ]
    rw [← Finset.prod_subset (Finset.subset_univ ({i₀, i₁, i₂} : Finset (Fin n))) (fun j _ hj =>
      hmem j hj)]
    rw [Finset.prod_insert (by simp [h01, h02]), Finset.prod_insert (by simp [h12]),
      Finset.prod_singleton]
    simp [h01.symm, h02.symm, h12.symm, mul_assoc]
  rw [hprod]
  have hs : ({((a, b), c)} : Set ((ℕ × ℕ) × ℕ)) = ({a} ×ˢ {b}) ×ˢ {c} := by
    ext ⟨⟨x, y⟩, z⟩; simp
  rw [hs, Measure.prod_prod, Measure.prod_prod]

private theorem integral_geometric_eq_tsum (p : unitInterval) (hp0 : p ≠ 0) (f : ℕ → ℝ)
    (hf : Summable fun k => (1 - (p : ℝ)) ^ k * (p : ℝ) * f k) :
    ∫ k, f k ∂(geometricMeasure p) = ∑' k : ℕ, (1 - (p : ℝ)) ^ k * (p : ℝ) * f k := by
  set q : ℝ := 1 - (p : ℝ)
  have hq : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hqp : ∀ k : ℕ, 0 ≤ q ^ k * (p : ℝ) := fun k => mul_nonneg (pow_nonneg hq k) hp
  rw [geometricMeasure, ite_eq_left_iff.mpr (fun h => (h hp0).elim)]
  have hint_sum : Integrable f
      (Measure.sum fun n => ENNReal.ofReal (q ^ n * (p : ℝ)) • Measure.dirac n) := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    have hsum : Summable (fun k : ℕ => ‖q ^ k * (p : ℝ) * f k‖) := hf.norm
    have hlt : ∑' k : ℕ, ENNReal.ofReal (q ^ k * (p : ℝ)) * ENNReal.ofReal ‖f k‖ < ⊤ := by
      have heq : (fun k : ℕ => ENNReal.ofReal (q ^ k * (p : ℝ)) * ENNReal.ofReal ‖f k‖) =
          fun k : ℕ => ENNReal.ofReal ‖q ^ k * (p : ℝ) * f k‖ := by
        ext k
        rw [← ENNReal.ofReal_mul (hqp k), norm_mul, Real.norm_of_nonneg (hqp k)]
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]
      exact ENNReal.ofReal_lt_top
    simpa only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      ← ofReal_norm] using hlt
  rw [integral_sum_measure hint_sum]
  refine tsum_congr fun k => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hqp k), smul_eq_mul, integral_dirac]

private theorem tsum_geom_weighted {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun d : ℕ => ((d + 1 : ℕ) : ℝ) * r ^ d) (1 / (1 - r) ^ 2) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0])
  have h0 := hasSum_geometric_of_lt_one hr0 hr1
  have hsum : HasSum (fun d : ℕ => (d : ℝ) * r ^ d + r ^ d)
      (r / (1 - r) ^ 2 + (1 - r)⁻¹) := h.add h0
  have heq : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by
    have h1 : 1 - r ≠ 0 := by linarith
    field_simp [h1]
    ring
  rw [heq] at hsum
  refine hsum.congr_fun (fun d => ?_)
  push_cast
  ring

private theorem summable_prod_factor {α β : Type*} {f : α × β → ℝ}
    (hf : Summable f) : Summable (fun a => ∑' b, f (a, b)) := by
  have hsig : Summable (fun p : Σ _ : α, β => f (p.1, p.2)) :=
    hf.comp_injective (Equiv.sigmaEquivProd α β).injective
  exact hsig.sigma

private theorem integrable_prod3_geometric (p : unitInterval) (hp0 : p ≠ 0)
    (g : ℕ → ℕ → ℕ → ℝ) (hg_nonneg : ∀ a b c, 0 ≤ g a b c)
    (hsum : Summable (fun t : (ℕ × ℕ) × ℕ =>
      (1 - (p : ℝ)) ^ t.1.1 * p * ((1 - (p : ℝ)) ^ t.1.2 * p) *
        ((1 - (p : ℝ)) ^ t.2 * p) * g t.1.1 t.1.2 t.2)) :
    let ν := geometricMeasure p
    Integrable (fun y : (ℕ × ℕ) × ℕ => g y.1.1 y.1.2 y.2) ((ν.prod ν).prod ν) := by
  intro ν
  set q : ℝ := 1 - (p : ℝ)
  have hq : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hqp : ∀ k : ℕ, 0 ≤ q ^ k * (p : ℝ) := fun k => mul_nonneg (pow_nonneg hq k) hp
  have hν_eq : ν = Measure.sum (fun k => ENNReal.ofReal (q ^ k * (p : ℝ)) • .dirac k) := by
    simp [ν, geometricMeasure, hp0, q]
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun y => hg_nonneg _ _ _))]
  have h1 : ∀ a b : ℕ,
      ∫⁻ c, ENNReal.ofReal (g a b c) ∂ν = ∑' c : ℕ, ENNReal.ofReal (q ^ c * p * g a b c) := by
    intro a b
    conv_lhs => rw [hν_eq]
    rw [lintegral_sum_measure]
    refine tsum_congr fun c => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.ofReal_mul (hqp c)]
  have h2 : ∀ a : ℕ,
      ∫⁻ b, (∫⁻ c, ENNReal.ofReal (g a b c) ∂ν) ∂ν =
        ∑' b : ℕ, ∑' c : ℕ, ENNReal.ofReal (q ^ b * p * (q ^ c * p) * g a b c) := by
    intro a
    simp_rw [h1]
    conv_lhs => rw [hν_eq]
    rw [lintegral_sum_measure]
    refine tsum_congr fun b => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [← ENNReal.ofReal_mul (hqp b)]
    congr 1; ring
  have h3 :
      ∫⁻ y : (ℕ × ℕ) × ℕ, ENNReal.ofReal (g y.1.1 y.1.2 y.2) ∂((ν.prod ν).prod ν) =
        ∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ,
          ENNReal.ofReal (q ^ a * p * (q ^ b * p) * (q ^ c * p) * g a b c) := by
    rw [lintegral_prod _ Measurable.of_discrete.aemeasurable,
      lintegral_prod _ Measurable.of_discrete.aemeasurable]
    simp_rw [h2]
    conv_lhs => rw [hν_eq]
    rw [lintegral_sum_measure]
    refine tsum_congr fun a => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [← ENNReal.ofReal_mul (hqp a)]
    congr 1; ring
  rw [h3]
  have hsum_q : Summable (fun t : (ℕ × ℕ) × ℕ =>
      q ^ t.1.1 * p * (q ^ t.1.2 * p) * (q ^ t.2 * p) * g t.1.1 t.1.2 t.2) := hsum
  have hsum_ab := summable_prod_factor hsum_q
  have hsum_a := summable_prod_factor hsum_ab
  have hnn : ∀ a b c, 0 ≤ q ^ a * p * (q ^ b * p) * (q ^ c * p) * g a b c := fun a b c =>
    mul_nonneg (mul_nonneg (mul_nonneg (hqp a) (hqp b)) (hqp c)) (hg_nonneg a b c)
  have h_eq : (∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ,
      ENNReal.ofReal (q ^ a * p * (q ^ b * p) * (q ^ c * p) * g a b c)) =
      ENNReal.ofReal (∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ,
        q ^ a * p * (q ^ b * p) * (q ^ c * p) * g a b c) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun a => tsum_nonneg fun b => tsum_nonneg fun c =>
      hnn a b c) hsum_a]
    refine tsum_congr fun a => ?_
    have hsb := hsum_ab.comp_injective (Prod.mk_right_injective a)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun b => tsum_nonneg fun c => hnn a b c) hsb]
    refine tsum_congr fun b => ?_
    have hsc := hsum_q.comp_injective (Prod.mk_right_injective (a, b))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun c => hnn a b c) hsc]
  rw [h_eq]
  exact ENNReal.ofReal_lt_top

private theorem integral_prod3_geometric (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (g : ℕ → ℕ → ℕ → ℝ) (hg_nonneg : ∀ a b c, 0 ≤ g a b c)
    (hsum : Summable (fun t : (ℕ × ℕ) × ℕ =>
      (1 - (p : ℝ)) ^ t.1.1 * p * ((1 - (p : ℝ)) ^ t.1.2 * p) *
        ((1 - (p : ℝ)) ^ t.2 * p) * g t.1.1 t.1.2 t.2)) :
    let ν := geometricMeasure p
    (∫ y : (ℕ × ℕ) × ℕ, g y.1.1 y.1.2 y.2 ∂((ν.prod ν).prod ν)) =
      ∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ,
        (1 - (p : ℝ)) ^ a * p * ((1 - (p : ℝ)) ^ b * p) * ((1 - (p : ℝ)) ^ c * p) * g a b c := by
  intro ν
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h => hp0 (Subtype.ext h.symm))
  have hq_pos : 0 < 1 - (p : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne p.2.2 (fun h => hp1 (Subtype.ext h)))
  have hint_prod := integrable_prod3_geometric p hp0 g hg_nonneg hsum
  rw [integral_prod _ hint_prod]
  have hint_z : Integrable (fun z : ℕ × ℕ => ∫ c, g z.1 z.2 c ∂ν) (ν.prod ν) :=
    hint_prod.integral_prod_left
  rw [integral_prod _ hint_z]
  have hsum_ab := summable_prod_factor hsum
  have hsum_a := summable_prod_factor hsum_ab
  have hstep1 : ∀ a b : ℕ,
      ∫ c, g a b c ∂ν = ∑' c : ℕ, (1 - (p : ℝ)) ^ c * p * g a b c := by
    intro a b
    refine integral_geometric_eq_tsum p hp0 (g a b) ?_
    have hsc := hsum.comp_injective (Prod.mk_right_injective (a, b))
    have hpos : (1 - (p : ℝ)) ^ a * p * ((1 - (p : ℝ)) ^ b * p) ≠ 0 := by positivity
    have := hsc.mul_left ((1 - (p : ℝ)) ^ a * p * ((1 - (p : ℝ)) ^ b * p))⁻¹
    refine this.congr fun c => ?_
    dsimp only [Function.comp_apply]
    field_simp [hpos]
  simp_rw [hstep1]
  have hstep2 : ∀ a : ℕ,
      ∫ b, (∑' c : ℕ, (1 - (p : ℝ)) ^ c * p * g a b c) ∂ν =
        ∑' b : ℕ, ∑' c : ℕ, (1 - (p : ℝ)) ^ b * p * ((1 - (p : ℝ)) ^ c * p) * g a b c := by
    intro a
    have hsb := hsum_ab.comp_injective (Prod.mk_right_injective a)
    have hpos : (1 - (p : ℝ)) ^ a * p ≠ 0 := by positivity
    have hsb' : Summable (fun b : ℕ => (1 - (p : ℝ)) ^ b * p *
        ∑' c : ℕ, (1 - (p : ℝ)) ^ c * p * g a b c) := by
      have := hsb.mul_left ((1 - (p : ℝ)) ^ a * p)⁻¹
      refine this.congr fun b => ?_
      dsimp only [Function.comp_apply]
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun c => ?_
      field_simp [hpos]
    rw [integral_geometric_eq_tsum p hp0 _ hsb']
    refine tsum_congr fun b => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun c => by ring
  simp_rw [hstep2]
  have hstep3 : Summable (fun a : ℕ => (1 - (p : ℝ)) ^ a * p *
      ∑' b : ℕ, ∑' c : ℕ, (1 - (p : ℝ)) ^ b * p * ((1 - (p : ℝ)) ^ c * p) * g a b c) := by
    refine hsum_a.congr fun a => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun c => by ring
  rw [integral_geometric_eq_tsum p hp0 _ hstep3]
  refine tsum_congr fun a => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun b => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun c => by ring

/-- **Expected symmetric peaks and valleys in geometric words.** Let $n \ge 2$, let
$0 < p < 1$ and $q = 1 - p$, and let $X_1, \dots, X_n$ be independent random variables, each
geometric on $\{0, 1, 2, \dots\}$ with $\Pr(X_i = k) = q^k p$, and consider the word
$X_1 X_2 \cdots X_n$. The expected number of its symmetric peaks is
$p^2 q (n - 2)/(1 - q^3)$, the expected number of its symmetric valleys is
$p^2 \left(\frac{1}{1 - q^2} - \frac{1}{1 - q^3}\right)(n - 2)$, the expected sum of the
heights of its symmetric peaks is $p q (n - 2)/(1 - q^3)$, and the expected sum of the depths
of its symmetric valleys is $q \left(\frac{p}{1 - q^3} - \frac{1}{(1 + q)^2}\right)(n - 2)$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 5 (`integers-2026-A65-thm-5`). -/
public theorem integral_symmetricPeakValley_geometric (n : ℕ) (hn : 2 ≤ n)
    (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    let q : ℝ := 1 - p
    let μ := Measure.pi fun _ : Fin n => geometricMeasure p
    ∫ x, (symmetricPeakCount (List.ofFn x) : ℝ) ∂μ = p ^ 2 * q / (1 - q ^ 3) * (n - 2) ∧
      ∫ x, (symmetricValleyCount (List.ofFn x) : ℝ) ∂μ =
        p ^ 2 * (1 / (1 - q ^ 2) - 1 / (1 - q ^ 3)) * (n - 2) ∧
      ∫ x, (symmetricPeakHeightSum (List.ofFn x) : ℝ) ∂μ = p * q / (1 - q ^ 3) * (n - 2) ∧
      ∫ x, (symmetricValleyDepthSum (List.ofFn x) : ℝ) ∂μ =
        q * (p / (1 - q ^ 3) - 1 / (1 + q) ^ 2) * (n - 2) := by
  intro q μ
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h => hp0 (Subtype.ext h.symm))
  have hp_lt1 : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h => hp1 (Subtype.ext h))
  have hq_pos : 0 < q := sub_pos.mpr hp_lt1
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hq2_lt1 : q ^ 2 < 1 := by nlinarith
  have hq3_lt1 : q ^ 3 < 1 := by nlinarith
  have hp_eq : (p : ℝ) = 1 - q := by dsimp [q]; ring
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]; norm_num
  have h3local : ∀ (f : ℕ → ℕ → ℕ → ℕ) (stat : List ℕ → ℕ),
      stat [] = 0 → (∀ a, stat [a] = 0) → (∀ a b, stat [a, b] = 0) →
      (∀ a b c t, stat (a :: b :: c :: t) = f a b c + stat (b :: c :: t)) →
      Summable (fun t : (ℕ × ℕ) × ℕ =>
        q ^ t.1.1 * p * (q ^ t.1.2 * p) * (q ^ t.2 * p) * (f t.1.1 t.1.2 t.2 : ℝ)) →
      ∫ x, (stat (List.ofFn x) : ℝ) ∂μ =
        (∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ,
          q ^ a * p * (q ^ b * p) * (q ^ c * p) * (f a b c : ℝ)) * ((n : ℝ) - 2) := by
    intro f stat h0 h1 h2 hc hsum
    have hfun : (fun x : Fin n → ℕ => (stat (List.ofFn x) : ℝ)) =
        fun x => ∑ i : Fin (n - 2),
          (f (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) (x ⟨i.val + 2, by omega⟩) : ℝ) := by
      ext x; exact stat_ofFn_eq_sum f stat h0 h1 h2 hc x
    rw [hfun, integral_finset_sum_aux]
    · have hterm : ∀ i : Fin (n - 2),
          ∫ x, (f (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩)
            (x ⟨i.val + 2, by omega⟩) : ℝ) ∂μ =
          ∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ,
            q ^ a * p * (q ^ b * p) * (q ^ c * p) * (f a b c : ℝ) := by
        intro i
        have hmp := measurePreserving_triple_pi (n := n) p ⟨i.val, by omega⟩
          ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        have hcomp : ∫ x, (f (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩)
            (x ⟨i.val + 2, by omega⟩) : ℝ) ∂μ =
            ∫ y : (ℕ × ℕ) × ℕ, (f y.1.1 y.1.2 y.2 : ℝ) ∂
              (((geometricMeasure p).prod (geometricMeasure p)).prod (geometricMeasure p)) := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
        rw [hcomp]
        exact integral_prod3_geometric p hp0 hp1 (fun a b c => (f a b c : ℝ))
          (fun _ _ _ => Nat.cast_nonneg _) hsum
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_cast, mul_comm]
    · intro i _
      have hmp := measurePreserving_triple_pi (n := n) p ⟨i.val, by omega⟩
        ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hint3 := integrable_prod3_geometric p hp0 (fun a b c => (f a b c : ℝ))
        (fun _ _ _ => Nat.cast_nonneg _) hsum
      exact hmp.integrable_comp_of_integrable hint3
  have hdom : Summable (fun t : (ℕ × ℕ) × ℕ =>
      q ^ t.1.1 * p * (q ^ t.1.2 * p) * (q ^ t.2 * p) * ((t.1.1 + t.1.2 + t.2 + 1 : ℕ) : ℝ)) := by
    have h0 := (hasSum_geometric_of_lt_one hq_pos.le hq_lt1).summable
    have h1 := (tsum_geom_weighted hq_pos.le hq_lt1).summable
    have hprod1 : Summable (fun t : (ℕ × ℕ) × ℕ =>
        (((t.1.1 + 1 : ℕ) : ℝ) * q ^ t.1.1) * q ^ t.1.2 * q ^ t.2) :=
      (h1.mul_of_nonneg h0 (fun _ => by positivity) (fun _ => by positivity)).mul_of_nonneg h0
        (fun _ => by positivity) (fun _ => by positivity)
    have hprod2 : Summable (fun t : (ℕ × ℕ) × ℕ =>
        q ^ t.1.1 * (((t.1.2 + 1 : ℕ) : ℝ) * q ^ t.1.2) * q ^ t.2) :=
      (h0.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)).mul_of_nonneg h0
        (fun _ => by positivity) (fun _ => by positivity)
    have hprod3 : Summable (fun t : (ℕ × ℕ) × ℕ =>
        q ^ t.1.1 * q ^ t.1.2 * (((t.2 + 1 : ℕ) : ℝ) * q ^ t.2)) :=
      (h0.mul_of_nonneg h0 (fun _ => by positivity) (fun _ => by positivity)).mul_of_nonneg h1
        (fun _ => by positivity) (fun _ => by positivity)
    have htot := ((hprod1.add hprod2).add hprod3).mul_left ((p : ℝ) ^ 3)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => ?_) htot
    have hnn : 0 ≤ q ^ t.1.1 * q ^ t.1.2 * q ^ t.2 * (p : ℝ) ^ 3 := by positivity
    have hlin : (t.1.1 : ℝ) + (t.1.2 : ℝ) + (t.2 : ℝ) + 1 ≤
        ((t.1.1 : ℝ) + 1) + ((t.1.2 : ℝ) + 1) + ((t.2 : ℝ) + 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlin hnn
    push_cast
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Peak count
    rw [h3local (fun a b c => if a = c ∧ a < b then 1 else 0) symmetricPeakCount
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => by
        gcongr; split_ifs <;> omega) hdom)]
    congr 1
    have hstep : ∀ a : ℕ, ∑' b : ℕ, ∑' c : ℕ,
        q ^ a * p * (q ^ b * p) * (q ^ c * p) * ((if a = c ∧ a < b then 1 else 0 : ℕ) : ℝ) =
        p ^ 2 * q * (q ^ 3) ^ a := by
      intro a
      have hc : ∀ b : ℕ, ∑' c : ℕ,
          q ^ a * p * (q ^ b * p) * (q ^ c * p) * ((if a = c ∧ a < b then 1 else 0 : ℕ) : ℝ) =
          if a < b then q ^ (2 * a + b) * p ^ 3 else 0 := by
        intro b
        rw [tsum_eq_single a]
        · by_cases hab : a < b
          · simp only [hab, and_self, ↓reduceIte, Nat.cast_one, mul_one]
            rw [pow_add, two_mul, pow_add]; ring
          · simp [hab]
        · intro c hca
          simp [hca.symm]
      simp_rw [hc]
      have hsum_d : HasSum (fun d : ℕ => q ^ (3 * a + 1) * (p : ℝ) ^ 3 * q ^ d)
          (q ^ (3 * a + 1) * (p : ℝ) ^ 3 * (1 - q)⁻¹) :=
        (hasSum_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _
      have hsum_b : HasSum (fun b : ℕ => if a < b then q ^ (2 * a + b) * (p : ℝ) ^ 3 else 0)
          (q ^ (3 * a + 1) * (p : ℝ) ^ 3 * (1 - q)⁻¹) := by
        rw [← hasSum_nat_add_iff' (a + 1)]
        have hzero : ∑ b ∈ Finset.range (a + 1),
            (if a < b then q ^ (2 * a + b) * (p : ℝ) ^ 3 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have : ¬ a < b := by rw [Finset.mem_range] at hb; omega
          simp [this]
        rw [hzero, sub_zero]
        refine hsum_d.congr_fun fun d => ?_
        have hlt : a < d + (a + 1) := by omega
        simp only [hlt, ↓reduceIte]
        rw [show 2 * a + (d + (a + 1)) = (3 * a + 1) + d by omega, pow_add]
        ring
      rw [hsum_b.tsum_eq, ← hp_eq, pow_succ, pow_mul]
      field_simp [hp_pos.ne']
    simp_rw [hstep, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq3_lt1]
    ring
  · -- 2. Valley count
    rw [h3local (fun a b c => if a = c ∧ b < a then 1 else 0) symmetricValleyCount
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => by
        gcongr; split_ifs <;> omega) hdom)]
    congr 1
    have hstep : ∀ a : ℕ, ∑' b : ℕ, ∑' c : ℕ,
        q ^ a * p * (q ^ b * p) * (q ^ c * p) * ((if a = c ∧ b < a then 1 else 0 : ℕ) : ℝ) =
        p ^ 2 * ((q ^ 2) ^ a - (q ^ 3) ^ a) := by
      intro a
      have hc : ∀ b : ℕ, ∑' c : ℕ,
          q ^ a * p * (q ^ b * p) * (q ^ c * p) * ((if a = c ∧ b < a then 1 else 0 : ℕ) : ℝ) =
          if b < a then q ^ (2 * a) * (p : ℝ) ^ 3 * q ^ b else 0 := by
        intro b
        rw [tsum_eq_single a]
        · by_cases hba : b < a
          · simp only [hba, and_self, ↓reduceIte, Nat.cast_one, mul_one]
            rw [two_mul, pow_add]; ring
          · simp [hba]
        · intro c hca
          simp [hca.symm]
      simp_rw [hc]
      rw [tsum_eq_sum (s := Finset.range a) (fun b hb => by
        simp [show ¬ b < a by rw [Finset.mem_range] at hb; omega])]
      have hfin : ∑ b ∈ Finset.range a,
          (if b < a then q ^ (2 * a) * (p : ℝ) ^ 3 * q ^ b else 0) =
          q ^ (2 * a) * (p : ℝ) ^ 3 * ∑ b ∈ Finset.range a, q ^ b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        simp [Finset.mem_range.mp hb]
      rw [hfin, geom_sum_eq hq_lt1.ne]
      have h1 : q - 1 = -(p : ℝ) := by rw [hp_eq]; ring
      rw [h1, pow_mul, show (q ^ 3) ^ a = (q ^ 2) ^ a * q ^ a by rw [← mul_pow]; ring]
      field_simp [hp_pos.ne']
      ring
    simp_rw [hstep, tsum_mul_left]
    rw [Summable.tsum_sub (hasSum_geometric_of_lt_one (by positivity) hq2_lt1).summable
      (hasSum_geometric_of_lt_one (by positivity) hq3_lt1).summable,
      tsum_geometric_of_lt_one (by positivity) hq2_lt1,
      tsum_geometric_of_lt_one (by positivity) hq3_lt1]
    ring
  · -- 3. Peak height sum
    rw [h3local (fun a b c => if a = c ∧ a < b then b - a else 0) symmetricPeakHeightSum
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => by
        gcongr; split_ifs <;> omega) hdom)]
    congr 1
    have hstep : ∀ a : ℕ, ∑' b : ℕ, ∑' c : ℕ,
        q ^ a * p * (q ^ b * p) * (q ^ c * p) * ((if a = c ∧ a < b then b - a else 0 : ℕ) : ℝ) =
        p * q * (q ^ 3) ^ a := by
      intro a
      have hc : ∀ b : ℕ, ∑' c : ℕ,
          q ^ a * p * (q ^ b * p) * (q ^ c * p) *
            ((if a = c ∧ a < b then b - a else 0 : ℕ) : ℝ) =
          if a < b then ((b - a : ℕ) : ℝ) * q ^ (2 * a + b) * (p : ℝ) ^ 3 else 0 := by
        intro b
        rw [tsum_eq_single a]
        · by_cases hab : a < b
          · simp only [hab, and_self, ↓reduceIte]
            rw [pow_add, two_mul, pow_add]; ring
          · simp [hab]
        · intro c hca
          simp [hca.symm]
      simp_rw [hc]
      have hsum_d : HasSum (fun d : ℕ => q ^ (3 * a + 1) * (p : ℝ) ^ 3 *
          (((d + 1 : ℕ) : ℝ) * q ^ d))
          (q ^ (3 * a + 1) * (p : ℝ) ^ 3 * (1 / (1 - q) ^ 2)) :=
        (tsum_geom_weighted hq_pos.le hq_lt1).mul_left _
      have hsum_b : HasSum (fun b : ℕ =>
          if a < b then ((b - a : ℕ) : ℝ) * q ^ (2 * a + b) * (p : ℝ) ^ 3 else 0)
          (q ^ (3 * a + 1) * (p : ℝ) ^ 3 * (1 / (1 - q) ^ 2)) := by
        rw [← hasSum_nat_add_iff' (a + 1)]
        have hzero : ∑ b ∈ Finset.range (a + 1),
            (if a < b then ((b - a : ℕ) : ℝ) * q ^ (2 * a + b) * (p : ℝ) ^ 3 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have : ¬ a < b := by rw [Finset.mem_range] at hb; omega
          simp [this]
        rw [hzero, sub_zero]
        refine hsum_d.congr_fun fun d => ?_
        have hlt : a < d + (a + 1) := by omega
        have hsub : d + (a + 1) - a = d + 1 := by omega
        simp only [hlt, ↓reduceIte, hsub]
        rw [show 2 * a + (d + (a + 1)) = (3 * a + 1) + d by omega, pow_add]
        ring
      rw [hsum_b.tsum_eq, ← hp_eq, pow_succ, pow_mul]
      field_simp [hp_pos.ne']
    simp_rw [hstep, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq3_lt1]
    ring
  · -- 4. Valley depth sum
    rw [h3local (fun a b c => if a = c ∧ b < a then a - b else 0) symmetricValleyDepthSum
      rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => by
        gcongr; split_ifs <;> omega) hdom)]
    congr 1
    have hstep_c : ∀ a b : ℕ, ∑' c : ℕ,
        q ^ a * p * (q ^ b * p) * (q ^ c * p) *
          ((if a = c ∧ b < a then a - b else 0 : ℕ) : ℝ) =
        if b < a then ((a - b : ℕ) : ℝ) * q ^ (2 * a + b) * (p : ℝ) ^ 3 else 0 := by
      intro a b
      rw [tsum_eq_single a]
      · by_cases hba : b < a
        · simp only [hba, and_self, ↓reduceIte]
          rw [pow_add, two_mul, pow_add]; ring
        · simp [hba]
      · intro c hca
        simp [hca.symm]
    simp_rw [hstep_c]
    have hsum_pair : Summable (fun ab : ℕ × ℕ =>
        if ab.2 < ab.1 then ((ab.1 - ab.2 : ℕ) : ℝ) * q ^ (2 * ab.1 + ab.2) * (p : ℝ) ^ 3
        else 0) := by
      have h0 := (hasSum_geometric_of_lt_one hq_pos.le hq_lt1).summable
      have h1 := (tsum_geom_weighted hq_pos.le hq_lt1).summable
      have hprod := (h1.mul_of_nonneg h0 (fun _ => by positivity)
        (fun _ => by positivity)).mul_left ((p : ℝ) ^ 3)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ab => ?_) hprod
      by_cases hba : ab.2 < ab.1
      · simp only [hba, ↓reduceIte]
        have hqpow : q ^ (2 * ab.1 + ab.2) ≤ q ^ ab.1 * q ^ ab.2 := by
          rw [pow_add, two_mul, pow_add]
          have hq1 : q ^ ab.1 ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
          have hq12 : q ^ ab.1 * q ^ ab.1 ≤ 1 * q ^ ab.1 :=
            mul_le_mul_of_nonneg_right hq1 (pow_nonneg hq_pos.le ab.1)
          have hq12' : q ^ ab.1 * q ^ ab.1 ≤ q ^ ab.1 := by linarith
          exact mul_le_mul_of_nonneg_right hq12' (pow_nonneg hq_pos.le ab.2)
        have hle : ((ab.1 - ab.2 : ℕ) : ℝ) ≤ ((ab.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        have hmul1 : ((ab.1 - ab.2 : ℕ) : ℝ) * q ^ (2 * ab.1 + ab.2) ≤
            ((ab.1 + 1 : ℕ) : ℝ) * (q ^ ab.1 * q ^ ab.2) :=
          mul_le_mul hle hqpow (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (pow_nonneg hp_pos.le 3)
        linarith
      · simp only [hba, ↓reduceIte]; positivity
    rw [← Summable.tsum_comm hsum_pair]
    have hinner : ∀ b : ℕ, ∑' a : ℕ,
        (if b < a then ((a - b : ℕ) : ℝ) * q ^ (2 * a + b) * (p : ℝ) ^ 3 else 0) =
        (p : ℝ) ^ 3 * q ^ 2 / (1 - q ^ 2) ^ 2 * (q ^ 3) ^ b := by
      intro b
      have hsum_d : HasSum (fun d : ℕ => q ^ (3 * b + 2) * (p : ℝ) ^ 3 *
          (((d + 1 : ℕ) : ℝ) * (q ^ 2) ^ d))
          (q ^ (3 * b + 2) * (p : ℝ) ^ 3 * (1 / (1 - q ^ 2) ^ 2)) :=
        (tsum_geom_weighted (by positivity) hq2_lt1).mul_left _
      have hsum_a : HasSum (fun a : ℕ =>
          if b < a then ((a - b : ℕ) : ℝ) * q ^ (2 * a + b) * (p : ℝ) ^ 3 else 0)
          (q ^ (3 * b + 2) * (p : ℝ) ^ 3 * (1 / (1 - q ^ 2) ^ 2)) := by
        rw [← hasSum_nat_add_iff' (b + 1)]
        have hzero : ∑ a ∈ Finset.range (b + 1),
            (if b < a then ((a - b : ℕ) : ℝ) * q ^ (2 * a + b) * (p : ℝ) ^ 3 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          have : ¬ b < a := by rw [Finset.mem_range] at ha; omega
          simp [this]
        rw [hzero, sub_zero]
        refine hsum_d.congr_fun fun d => ?_
        have hlt : b < d + (b + 1) := by omega
        have hsub : d + (b + 1) - b = d + 1 := by omega
        simp only [hlt, ↓reduceIte, hsub]
        rw [show 2 * (d + (b + 1)) + b = (3 * b + 2) + 2 * d by omega, pow_add, pow_mul]
        ring
      rw [hsum_a.tsum_eq, pow_add, pow_mul]
      ring
    simp_rw [hinner, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq3_lt1]
    have h1q2 : 1 - q ^ 2 ≠ 0 := by linarith
    have h1q3 : 1 - q ^ 3 ≠ 0 := by linarith
    have h1pq : 1 + q ≠ 0 := by linarith
    rw [hp_eq]
    field_simp [h1q2, h1q3, h1pq]
    ring

/-! ### Part 3: Trivariate generating functions for symmetric peaks and valleys -/

private abbrev R3 := MvPolynomial (Fin 3) ℤ

private theorem coeff_invOfUnit_unique {R : Type*} [CommRing R]
    (D F : PowerSeries R) (hD0 : PowerSeries.constantCoeff D = 1)
    (n : ℕ) (hDF : ∀ k ≤ n, PowerSeries.coeff k (D * F) = PowerSeries.coeff k (1 : PowerSeries R)) :
    PowerSeries.coeff n F = PowerSeries.coeff n (PowerSeries.invOfUnit D 1) := by
  have hU : D * PowerSeries.invOfUnit D 1 = 1 :=
    PowerSeries.mul_invOfUnit D 1 (by simpa [Units.val_one] using hD0)
  have hdiff : ∀ k ≤ n, PowerSeries.coeff k (D * (F - PowerSeries.invOfUnit D 1)) = 0 := by
    intro k hk
    rw [mul_sub, map_sub, hDF k hk, hU, sub_self]
  suffices ∀ k ≤ n, PowerSeries.coeff k (F - PowerSeries.invOfUnit D 1) = 0 by
    have := this n le_rfl
    rwa [map_sub, sub_eq_zero] at this
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have h0 := hdiff k hk
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i D * PowerSeries.coeff j (F - PowerSeries.invOfUnit D 1))] at h0
    rw [Finset.sum_range_succ', Finset.sum_eq_zero] at h0
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff, hD0] using h0
    · intro i hi
      have hilt : i < k := Finset.mem_range.mp hi
      have hsub : k - (i + 1) < k := by omega
      rw [ih (k - (i + 1)) hsub (by omega), mul_zero]

private theorem trivariate_genFun_aux
    (P : ℕ → ℕ → Prop) [DecidableRel P] (hPasym : ∀ x y, P x y → ¬ P y x) (W : ℕ → ℕ → ℕ)
    (cnt sumW : List ℕ → ℕ)
    (hcnt_nil : cnt [] = 0) (hcnt_one : ∀ a, cnt [a] = 0) (hcnt_two : ∀ a b, cnt [a, b] = 0)
    (hcnt_cons : ∀ a b c t,
      cnt (a :: b :: c :: t) = (if a = c ∧ P a b then 1 else 0) + cnt (b :: c :: t))
    (hsum_nil : sumW [] = 0) (hsum_one : ∀ a, sumW [a] = 0) (hsum_two : ∀ a b, sumW [a, b] = 0)
    (hsum_cons : ∀ a b c t,
      sumW (a :: b :: c :: t) = (if a = c ∧ P a b then W a b else 0) + sumW (b :: c :: t))
    (n : ℕ) :
    let F : PowerSeries R3 := PowerSeries.mk fun m => ∑ c : Composition m,
      MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ cnt c.blocks *
        MvPolynomial.X 2 ^ sumW c.blocks
    let K (a : ℕ) : PowerSeries R3 := PowerSeries.mk fun m =>
      if a < m ∧ P a (m - a) then
        MvPolynomial.X (0 : Fin 3) ^ 2 *
          (MvPolynomial.X 1 * MvPolynomial.X 2 ^ W a (m - a) - 1)
      else 0
    PowerSeries.coeff n F =
      PowerSeries.coeff n (PowerSeries.invOfUnit (1 - ∑ a ∈ Finset.Icc 1 n,
        X ^ a * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.invOfUnit (1 - K a) 1) 1) := by
  intro F K
  let wt (l : List ℕ) : R3 :=
    MvPolynomial.X (0 : Fin 3) ^ l.length * MvPolynomial.X 1 ^ cnt l * MvPolynomial.X 2 ^ sumW l
  let Fa (a : ℕ) : PowerSeries R3 := PowerSeries.mk fun m =>
    ∑ c ∈ Finset.univ.filter (fun c : Composition m => c.blocks.head? = some a), wt c.blocks
  have hF_split : ∀ m ≤ n, PowerSeries.coeff m F =
      PowerSeries.coeff m (1 + ∑ a ∈ Finset.Icc 1 n, Fa a) := by
    intro m hm
    cases m with
    | zero =>
      simp only [F, Fa, PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_one, map_sum,
        PowerSeries.constantCoeff_mk]
      have hsum0 : ∑ a ∈ Finset.Icc 1 n,
          ∑ c ∈ Finset.univ.filter (fun c : Composition 0 => c.blocks.head? = some a),
            wt c.blocks = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro c hc
        have hhead := (Finset.mem_filter.mp hc).2
        have hnil : c.blocks = [] := by
          have hsum := c.blocks_sum
          cases hcb : c.blocks with
          | nil => rfl
          | cons x t =>
            have hx : 0 < x := c.blocks_pos (by rw [hcb]; simp)
            rw [hcb] at hsum; simp at hsum; omega
        rw [hnil] at hhead; simp at hhead
      rw [hsum0, add_zero]
      have huniq : (Finset.univ : Finset (Composition 0)) = {Composition.ones 0} := by
        ext c
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Composition.ext
        have hsum := c.blocks_sum
        cases hcb : c.blocks with
        | nil => simp [Composition.ones]
        | cons x t =>
          have hx : 0 < x := c.blocks_pos (by rw [hcb]; simp)
          rw [hcb] at hsum; simp at hsum; omega
      rw [huniq, Finset.sum_singleton]
      simp [Composition.ones, Composition.length, hcnt_nil, hsum_nil]
    | succ m' =>
      simp only [F, Fa, map_add, map_sum, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        Nat.succ_ne_zero, ↓reduceIte, zero_add]
      have hmap : ∀ c ∈ (Finset.univ : Finset (Composition (m' + 1))),
          c.blocks.head?.getD 0 ∈ Finset.Icc 1 n := by
        intro c _
        cases hcb : c.blocks with
        | nil =>
          have hsum := c.blocks_sum; rw [hcb] at hsum; simp at hsum
        | cons a t =>
          have ha : 0 < a := c.blocks_pos (by rw [hcb]; simp)
          have hsum := c.blocks_sum; rw [hcb] at hsum; simp at hsum
          simp only [List.head?_cons, Option.getD_some, Finset.mem_Icc]
          omega
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      refine Finset.sum_congr ?_ fun c _ => rfl
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hcb : c.blocks with
      | nil => simp; omega
      | cons x t => simp
  have hFa_eq : ∀ a : ℕ, 1 ≤ a →
      (1 - K a) * Fa a = X ^ a * PowerSeries.C (MvPolynomial.X 0) * F := by
    intro a ha
    refine PowerSeries.ext fun m => ?_
    rw [sub_mul, one_mul, map_sub]
    have hRHS : PowerSeries.coeff m (X ^ a * PowerSeries.C (MvPolynomial.X 0) * F) =
        if a ≤ m then MvPolynomial.X (0 : Fin 3) * PowerSeries.coeff (m - a) F else 0 := by
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
      split_ifs with h
      · rw [PowerSeries.coeff_C_mul]
      · rfl
    rw [hRHS]
    by_cases ham : a ≤ m
    · simp only [ham, ↓reduceIte]
      let consA (d : Composition (m - a)) : Composition m :=
        ⟨a :: d.blocks, fun {j} hj => by
          simp only [List.mem_cons] at hj
          rcases hj with rfl | hj
          · exact ha
          · exact d.blocks_pos hj, by
          simp [d.blocks_sum]; omega⟩
      have hFa_m : PowerSeries.coeff m (Fa a) = ∑ d : Composition (m - a), wt (a :: d.blocks) := by
        simp only [Fa, PowerSeries.coeff_mk]
        refine Finset.sum_bij (fun c hc =>
          ⟨c.blocks.tail, fun {j} hj => c.blocks_pos (List.mem_of_mem_tail hj), by
            have hh := (Finset.mem_filter.mp hc).2
            cases hcb : c.blocks with
            | nil => rw [hcb] at hh; simp at hh
            | cons x t =>
              rw [hcb] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
              subst hh
              have hs := c.blocks_sum; rw [hcb] at hs; simp at hs
              simp; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro c₁ hc₁ c₂ hc₂ h
          have h1 := (Finset.mem_filter.mp hc₁).2
          have h2 := (Finset.mem_filter.mp hc₂).2
          have ht := congrArg Composition.blocks h
          dsimp at ht
          apply Composition.ext
          cases hcb1 : c₁.blocks <;> cases hcb2 : c₂.blocks
          · rfl
          · rw [hcb1] at h1; simp at h1
          · rw [hcb2] at h2; simp at h2
          · rw [hcb1] at h1; rw [hcb2] at h2
            simp only [List.head?_cons, Option.some.injEq] at h1 h2
            rw [hcb1, hcb2] at ht; simp only [List.tail_cons] at ht
            rw [h1, h2, ht]
        · intro d _
          exact ⟨consA d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Composition.ext (by simp [consA])⟩
        · intro c hc
          have h1 := (Finset.mem_filter.mp hc).2
          obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp h1
          simp [ht]
      have hdiff_d : ∀ d : Composition (m - a),
          wt (a :: d.blocks) - MvPolynomial.X (0 : Fin 3) * wt d.blocks =
            match d.blocks with
            | b :: c :: t =>
              if a = c ∧ P a b then
                MvPolynomial.X (0 : Fin 3) ^ 2 *
                  (MvPolynomial.X 1 * MvPolynomial.X 2 ^ W a b - 1) * wt (c :: t)
              else 0
            | _ => 0 := by
        intro d
        cases hdb : d.blocks with
        | nil =>
          simp [wt, hcnt_nil, hcnt_one, hsum_nil, hsum_one]
        | cons b t =>
          cases t with
          | nil =>
            simp [wt, hcnt_one, hcnt_two, hsum_one, hsum_two]; ring
          | cons c r =>
            simp only [wt, List.length_cons, hcnt_cons, hsum_cons]
            by_cases hP : a = c ∧ P a b
            · rcases hP with ⟨rfl, hPab⟩
              have hPnot : ¬ P b a := hPasym a b hPab
              have hcnt_bc : cnt (b :: a :: r) = cnt (a :: r) := by
                cases r with
                | nil => simp [hcnt_two, hcnt_one]
                | cons d s =>
                  rw [hcnt_cons]
                  simp [hPnot]
              have hsum_bc : sumW (b :: a :: r) = sumW (a :: r) := by
                cases r with
                | nil => simp [hsum_two, hsum_one]
                | cons d s =>
                  rw [hsum_cons]
                  simp [hPnot]
              simp only [hPab, and_self, ↓reduceIte, hcnt_bc, hsum_bc]
              rw [pow_add, pow_add, pow_succ, pow_succ]
              ring
            · simp only [hP, ↓reduceIte, zero_add]
              rw [pow_succ]; ring
      have hK_mul : PowerSeries.coeff m (K a * Fa a) =
          ∑ d : Composition (m - a),
            (wt (a :: d.blocks) - MvPolynomial.X (0 : Fin 3) * wt d.blocks) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (K a) * PowerSeries.coeff j (Fa a))]
        simp only [K, Fa, PowerSeries.coeff_mk]
        have hLHS_eq :
            ∑ i ∈ Finset.range (m + 1),
              (if a < i ∧ P a (i - a) then
                MvPolynomial.X (0 : Fin 3) ^ 2 *
                  (MvPolynomial.X 1 * MvPolynomial.X 2 ^ W a (i - a) - 1)
              else 0) *
              ∑ c ∈ Finset.univ.filter (fun c : Composition (m - i) => c.blocks.head? = some a),
                wt c.blocks =
            ∑ i ∈ (Finset.range (m + 1)).filter (fun i => a < i ∧ P a (i - a)),
              ∑ c ∈ Finset.univ.filter (fun c : Composition (m - i) => c.blocks.head? = some a),
                MvPolynomial.X (0 : Fin 3) ^ 2 *
                  (MvPolynomial.X 1 * MvPolynomial.X 2 ^ W a (i - a) - 1) * wt c.blocks := by
          rw [← Finset.sum_filter_of_ne (p := fun i => a < i ∧ P a (i - a))]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hpi := (Finset.mem_filter.mp hi).2
            simp only [hpi, and_self, ↓reduceIte, Finset.mul_sum]
          · intro i _ hne
            by_contra hnot
            exact hne (by simp [hnot])
        have hsig :
            ∑ i ∈ (Finset.range (m + 1)).filter (fun i => a < i ∧ P a (i - a)),
              ∑ c ∈ Finset.univ.filter (fun c : Composition (m - i) => c.blocks.head? = some a),
                MvPolynomial.X (0 : Fin 3) ^ 2 *
                  (MvPolynomial.X 1 * MvPolynomial.X 2 ^ W a (i - a) - 1) * wt c.blocks =
            ∑ p ∈ ((Finset.range (m + 1)).filter (fun i => a < i ∧ P a (i - a))).sigma
                (fun i => Finset.univ.filter
                  (fun c : Composition (m - i) => c.blocks.head? = some a)),
              MvPolynomial.X (0 : Fin 3) ^ 2 *
                (MvPolynomial.X 1 * MvPolynomial.X 2 ^ W a (p.1 - a) - 1) * wt p.2.blocks :=
          (Finset.sum_sigma
            ((Finset.range (m + 1)).filter (fun i => a < i ∧ P a (i - a)))
            (fun i => Finset.univ.filter
              (fun c : Composition (m - i) => c.blocks.head? = some a))
            (fun p => MvPolynomial.X (0 : Fin 3) ^ 2 *
              (MvPolynomial.X 1 * MvPolynomial.X 2 ^ W a (p.1 - a) - 1) * wt p.2.blocks)).symm
        rw [hLHS_eq, hsig]
        simp_rw [hdiff_d]
        classical
        rw [← Finset.sum_filter_of_ne (p := fun d : Composition (m - a) =>
          match d.blocks with | b :: c :: _ => a = c ∧ P a b | _ => False)]
        · refine Finset.sum_bij (fun p hp =>
            ⟨(p.1 - a) :: p.2.blocks, fun {j} hj => by
              simp only [List.mem_cons] at hj
              rcases hj with rfl | hj
              · have := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2.1; omega
              · exact p.2.blocks_pos hj, by
              have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1
              have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2.1
              have hs := p.2.blocks_sum
              simp; omega⟩) ?_ ?_ ?_ ?_
          · intro p hp
            have hpi := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
            have hh := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hh
            dsimp only
            rw [ht]
            exact ⟨rfl, hpi.2⟩
          · intro p₁ hp₁ p₂ hp₂ h
            have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2.1
            have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).2.1
            have hbl := congrArg Composition.blocks h
            simp only [List.cons.injEq] at hbl
            have hi : p₁.1 = p₂.1 := by omega
            cases p₁ with | mk i₁ c₁ =>
            cases p₂ with | mk i₂ c₂ =>
            dsimp at hi hbl
            subst hi
            congr 1
            exact Composition.ext hbl.2
          · intro d hd
            have hpd := (Finset.mem_filter.mp hd).2
            cases hdb : d.blocks with
            | nil => rw [hdb] at hpd; exact hpd.elim
            | cons b t =>
              cases t with
              | nil => rw [hdb] at hpd; exact hpd.elim
              | cons c r =>
                rw [hdb] at hpd
                rcases hpd with ⟨rfl, hPab⟩
                have hb : 0 < b := d.blocks_pos (by rw [hdb]; simp)
                have hs := d.blocks_sum; rw [hdb] at hs; simp at hs
                have hlen_i : a + b < m + 1 := by omega
                let c_sub : Composition (m - (a + b)) :=
                  ⟨a :: r, fun {j} hj => d.blocks_pos (by rw [hdb]; simp [hj]), by
                    simp; omega⟩
                refine ⟨⟨a + b, c_sub⟩, ?_, ?_⟩
                · rw [Finset.mem_sigma]
                  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen_i,
                    Nat.lt_add_of_pos_right hb, by simpa using hPab⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
                · apply Composition.ext
                  simp [c_sub, hdb]
          · intro p hp
            have hpi := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
            have hh := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
            obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hh
            dsimp only
            rw [ht]
            simp [hpi.2]
        · intro d _ hne
          cases hdb : d.blocks with
          | nil => simp [hdb] at hne
          | cons b t =>
            cases t with
            | nil => simp [hdb] at hne
            | cons c r =>
              simp only [hdb] at hne ⊢
              by_contra hnot
              exact hne (by simp [hnot])
      rw [hFa_m, hK_mul, Finset.sum_sub_distrib]
      have hF_ma : MvPolynomial.X (0 : Fin 3) * PowerSeries.coeff (m - a) F =
          ∑ d : Composition (m - a), MvPolynomial.X (0 : Fin 3) * wt d.blocks := by
        simp only [F, PowerSeries.coeff_mk, Finset.mul_sum, wt]
      rw [hF_ma]
      ring
    · simp only [ham, ↓reduceIte]
      have hFa0 : PowerSeries.coeff m (Fa a) = 0 := by
        simp only [Fa, PowerSeries.coeff_mk]
        apply Finset.sum_eq_zero
        intro c hc
        have hh := (Finset.mem_filter.mp hc).2
        cases hcb : c.blocks with
        | nil => rw [hcb] at hh; simp at hh
        | cons x t =>
          rw [hcb] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          have hs := c.blocks_sum; rw [hcb] at hs; simp at hs
          omega
      have hK0 : PowerSeries.coeff m (K a * Fa a) = 0 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (K a) * PowerSeries.coeff j (Fa a))]
        apply Finset.sum_eq_zero
        intro i hi
        have hilt : i ≤ m := by rw [Finset.mem_range] at hi; omega
        simp only [K, PowerSeries.coeff_mk]
        have : ¬ (a < i ∧ P a (i - a)) := by omega
        simp [this]
      rw [hFa0, hK0, sub_zero]
  let D : PowerSeries R3 := 1 - ∑ a ∈ Finset.Icc 1 n,
    X ^ a * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.invOfUnit (1 - K a) 1
  have hK0 : ∀ a, PowerSeries.constantCoeff (1 - K a) = 1 := by
    intro a
    simp [K]
  have hD0 : PowerSeries.constantCoeff D = 1 := by
    simp only [D, map_sub, map_one, map_sum, map_mul]
    have hsum0 : ∑ a ∈ Finset.Icc 1 n,
        PowerSeries.constantCoeff (X ^ a : PowerSeries R3) *
          PowerSeries.constantCoeff (PowerSeries.C (MvPolynomial.X (0 : Fin 3))) *
          PowerSeries.constantCoeff (PowerSeries.invOfUnit (1 - K a) 1) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul, zero_mul]
    rw [hsum0, sub_zero]
  refine coeff_invOfUnit_unique D F hD0 n fun k hk => ?_
  have hFa_inv : ∀ a ∈ Finset.Icc 1 n,
      Fa a = X ^ a * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.invOfUnit (1 - K a) 1 * F := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hU := PowerSeries.mul_invOfUnit (1 - K a) 1 (by simpa [Units.val_one] using hK0 a)
    calc
      Fa a = 1 * Fa a := (one_mul _).symm
      _ = (PowerSeries.invOfUnit (1 - K a) 1 * (1 - K a)) * Fa a := by
        rw [mul_comm (PowerSeries.invOfUnit (1 - K a) 1), hU]
      _ = PowerSeries.invOfUnit (1 - K a) 1 * ((1 - K a) * Fa a) := mul_assoc _ _ _
      _ = PowerSeries.invOfUnit (1 - K a) 1 * (X ^ a * PowerSeries.C (MvPolynomial.X 0) * F) := by
        rw [hFa_eq a ha1]
      _ = X ^ a * PowerSeries.C (MvPolynomial.X 0) * PowerSeries.invOfUnit (1 - K a) 1 * F := by
        ring
  have hDF : D * F = F - ∑ a ∈ Finset.Icc 1 n, Fa a := by
    dsimp only [D]
    rw [sub_mul, one_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a ha => (hFa_inv a ha).symm
  rw [hDF, map_sub, hF_split k hk, map_add, add_sub_cancel_right]

/-- **Trivariate generating function for symmetric peaks in compositions.** For a composition
$c$ write $\ell(c)$ for its number of parts, $\mathrm{sp}(c)$ for the number of symmetric peaks
and $\mathrm{hsp}(c)$ for the symmetric peak height sum of its sequence of parts. In the ring
$\mathbb{Z}[y, q, h][[x]]$ of formal power series in $x$ whose coefficients are polynomials in
$y, q, h$ with integer coefficients,
$$
\sum_{n \ge 0} \sum_{c \models n} x^n y^{\ell(c)} q^{\mathrm{sp}(c)} h^{\mathrm{hsp}(c)} =
\frac{1}{1 - \sum_{a \ge 1} \frac{x^a y}{1 - y^2 x^{2a+1} \left(\frac{qh}{1 - hx} -
\frac{1}{1 - x}\right)}},
$$
where $c \models n$ ranges over the compositions of $n$ and
$\frac{qh}{1 - hx} - \frac{1}{1 - x}$ stands for the series $\sum_{j \ge 0} (q h^{j+1} - 1) x^j$.
Precisely: for every $n \ge 0$ the coefficients of $x^n$ on the two sides agree when the sum
over $a$ is restricted to $1 \le a \le n$ (the terms with $a > n$ do not contribute to them).

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65, Theorem 1
(`integers-2026-A65-thm-1`). -/
public theorem symmetricPeak_compositions_trivariate_genFun (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk fun m => ∑ c : Composition m,
        MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricPeakCount c.blocks *
          MvPolynomial.X 2 ^ symmetricPeakHeightSum c.blocks :
        PowerSeries (MvPolynomial (Fin 3) ℤ)) =
      PowerSeries.coeff n (PowerSeries.invOfUnit (1 - ∑ a ∈ Finset.Icc 1 n,
        X ^ a * PowerSeries.C (MvPolynomial.X 0) *
          PowerSeries.invOfUnit (1 - PowerSeries.C (MvPolynomial.X 0 ^ 2) * X ^ (2 * a + 1) *
            PowerSeries.mk fun j =>
              MvPolynomial.X 1 * MvPolynomial.X 2 ^ (j + 1) - 1) 1) 1) := by
  have h := trivariate_genFun_aux (fun a b => a < b) (fun _ _ h => Nat.not_lt.mpr h.le)
    (fun a b => b - a)
    symmetricPeakCount symmetricPeakHeightSum
    rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) n
  convert h using 2
  congr 1; congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 2; congr 1
  refine PowerSeries.ext fun m => ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk]
  by_cases hm : 2 * a + 1 ≤ m
  · have h1 : a < m ∧ a < m - a := by omega
    have h2 : m - a - a = (m - (2 * a + 1)) + 1 := by omega
    simp only [hm, h1, and_self, ↓reduceIte, h2]
  · have h1 : ¬ (a < m ∧ a < m - a) := by omega
    simp [hm, h1]

/-- **Trivariate generating function for symmetric valleys in compositions.** For a composition
$c$ write $\ell(c)$ for its number of parts, $\mathrm{sv}(c)$ for the number of symmetric
valleys and $\mathrm{dsv}(c)$ for the symmetric valley depth sum of its sequence of parts. In
the ring $\mathbb{Z}[y, p, d][[x]]$ of formal power series in $x$ whose coefficients are
polynomials in $y, p, d$ with integer coefficients,
$$
\sum_{n \ge 0} \sum_{c \models n} x^n y^{\ell(c)} p^{\mathrm{sv}(c)} d^{\mathrm{dsv}(c)} =
\frac{1}{1 - \sum_{a \ge 1} \frac{x^a y}{1 - y^2 x^{a+1}
\sum_{b=1}^{a-1} (p d^{a-b} - 1) x^{b-1}}},
$$
where $c \models n$ ranges over the compositions of $n$. Precisely: for every $n \ge 0$ the
coefficients of $x^n$ on the two sides agree when the sum over $a$ is restricted to
$1 \le a \le n$ (the terms with $a > n$ do not contribute to them). The inner sum equals
$p(x^{a-1} - d^{a-1})/(x/d - 1) - (x^{a-1} - 1)/(x - 1)$.

Corrected reading: the paper prints $(p x^{a-1} - d^{a-1})/(x/d - 1)$, with $p$ on the first
term only; that is false (at $n = 3$ it gives the composition $111$ a symmetric valley of depth
$0$). The corrected term $p(x^{a-1} - d^{a-1})/(x/d - 1)$ is the penultimate line of the
paper's proof, $x^a y^2 p d^a ((x/d)^a - x/d)/(x/d - 1)$, and agrees with the paper's
specialization $d = 1$, $(x^{a-1} - 1)(p - 1)/(x - 1)$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65, Theorem 3
(`integers-2026-A65-thm-3`). -/
public theorem symmetricValley_compositions_trivariate_genFun (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk fun m => ∑ c : Composition m,
        MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
          MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks :
        PowerSeries (MvPolynomial (Fin 3) ℤ)) =
      PowerSeries.coeff n (PowerSeries.invOfUnit (1 - ∑ a ∈ Finset.Icc 1 n,
        X ^ a * PowerSeries.C (MvPolynomial.X 0) *
          PowerSeries.invOfUnit (1 - PowerSeries.C (MvPolynomial.X 0 ^ 2) * X ^ (a + 1) *
            ∑ b ∈ Finset.Ico 1 a,
              PowerSeries.C (MvPolynomial.X 1 * MvPolynomial.X 2 ^ (a - b) - 1) *
                X ^ (b - 1)) 1) 1) := by
  have h := trivariate_genFun_aux (fun a b => b < a) (fun _ _ h => Nat.not_lt.mpr h.le)
    (fun a b => a - b)
    symmetricValleyCount symmetricValleyDepthSum
    rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) n
  convert h using 2
  congr 1; congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 2; congr 1
  refine PowerSeries.ext fun m => ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk, map_sum]
  by_cases hm : a + 1 ≤ m
  · simp only [hm, ↓reduceIte]
    have hsum_b : ∑ b ∈ Finset.Ico 1 a,
        PowerSeries.coeff (m - (a + 1))
          (PowerSeries.C (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ (a - b) -
            (1 : R3)) * X ^ (b - 1)) =
        if m - a < a then
          MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ (a - (m - a)) - (1 : R3)
        else 0 := by
      have hterm : ∀ b ∈ Finset.Ico 1 a,
          PowerSeries.coeff (m - (a + 1))
            (PowerSeries.C (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ (a - b) -
              (1 : R3)) * X ^ (b - 1)) =
          if b = m - a then
            MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ (a - b) - (1 : R3)
          else 0 := by
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        have heq : m - (a + 1) = b - 1 ↔ b = m - a := by omega
        simp only [heq]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hlt : m - a < a
      · rw [Finset.sum_eq_single (m - a)]
        · simp [hlt]
        · intro b _ hne; simp [hne]
        · intro hnot
          exfalso; apply hnot
          rw [Finset.mem_Ico]; omega
      · simp only [hlt, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro b hb
        have : b ≠ m - a := by rw [Finset.mem_Ico] at hb; omega
        simp [this]
    rw [hsum_b]
    by_cases hlt : m - a < a
    · have h1 : a < m ∧ m - a < a := by omega
      simp [hlt, h1]
    · have h1 : ¬ (a < m ∧ m - a < a) := by omega
      simp [hlt]
  · have h1 : ¬ (a < m ∧ m - a < a) := by omega
    simp [hm, h1]

end

end MetaMathlibExt
