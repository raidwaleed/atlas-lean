/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.ThreeArmedV
import all MathlibExt.Combinatorics.ThreeArmedV
import all MathlibExt.Combinatorics.ThreeChain
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Plane regions cut by long-legged A's

The maximum number of complementary regions of `n` long-legged A's is `(9 * n ^ 2 - 5 * n + 2) / 2`
(`= 1 + 2 * n + 9 * n.choose 2`). We bound the increase from each new long-legged A by cutting
along its two legs and then its crossbar segment, reusing the convex-cut region bounds from
`ThreeArmedV` and `ThreeChain`. For attainment we construct three supporting lines per long-legged
A whose pairwise crossings all lie on the retained pieces, and extend to full lines by adding four
crossing-free rays per A.

Reference: David O. H. Cutler, Jonas Karlsson and Neil J. A. Sloane, *Cutting a Pancake with an
Exotic Knife*, Journal of Integer Sequences 29 (2026), Article 26.4.5, Theorem 1
(`jis-2026-26.4.5-thm-1`).
-/

namespace MetaMathlibExt.isGreatest_planeRegionCount_longLeggedA

open Set isGreatest_planeRegionCount_threeArmedV isGreatest_planeRegionCount_threeChain

/-! ## Upper bound -/

private def longLeggedA (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  ray c u₁ ∪ ray c u₂ ∪ segment ℝ (c + a • u₁) (c + b • u₂)

private def pieceA (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) (j : Fin 3) : Set (ℝ × ℝ) :=
  ![ray c u₁, ray c u₂, segment ℝ (c + a • u₁) (c + b • u₂)] j

private theorem pieceA_convex (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) (j : Fin 3) :
    Convex ℝ (pieceA c u₁ u₂ a b j) := by
  fin_cases j
  · exact ray_convex c u₁
  · exact ray_convex c u₂
  · exact convex_segment (c + a • u₁) (c + b • u₂)

private theorem pieceA_closed (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (j : Fin 3) : IsClosed (pieceA c u₁ u₂ a b j) := by
  fin_cases j
  · exact ray_closed c u₁ hu₁
  · exact ray_closed c u₂ hu₂
  · change IsClosed (segment ℝ (c + a • u₁) (c + b • u₂))
    exact IsCompact.isClosed (by
      rw [segment_eq_image']
      exact isCompact_Icc.image (by fun_prop))

private theorem piecesA_eq (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) :
    (⋃ j, pieceA c u₁ u₂ a b j) = longLeggedA c u₁ u₂ a b := by
  simp [pieceA, longLeggedA, iUnion_fin_add_one_eq_iUnion_succ, union_assoc]

private theorem added_longLeggedA_bound {ι : Type*} [Fintype ι] (B : ι → Set (ℝ × ℝ))
    (hB : ∀ i, Convex ℝ (B i)) (hc : ∀ i, IsClosed (B i))
    (c u₁ u₂ : ℝ × ℝ) (a b : ℝ) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    (regions ((⋃ i, B i) ∪ longLeggedA c u₁ u₂ a b)ᶜ).encard ≤
      (regions (⋃ i, B i)ᶜ).encard + (3 * Fintype.card ι + 2 : ℕ) := by
  let K := ⋃ i, B i
  let B' : Option ι → Set (ℝ × ℝ) := fun i => i.elim (ray c u₁) B
  have hB' : ∀ i, Convex ℝ (B' i) := by
    rintro (_ | i)
    · exact ray_convex c u₁
    · exact hB i
  have hK : IsClosed K := isClosed_iUnion_of_finite hc
  have hK' := hK.union (ray_closed c u₁ hu₁)
  have hK'' := hK'.union (ray_closed c u₂ hu₂)
  have hB'eq : K ∪ ray c u₁ = ⋃ i, B' i := by rw [iUnion_option]; exact union_comm _ _
  have h₀ := ray_union_bound hK.isOpen_compl c u₁ hu₁ B (fun i => convex_trace c u₁ (hB i))
    (compl_compl K)
  have h₁ := ray_union_bound hK'.isOpen_compl c u₂ hu₂ B' (fun i => convex_trace c u₂ (hB' i))
    ((compl_compl _).trans hB'eq)
  have hp : c + a • u₁ ∈ ray c u₁ := ⟨a, ha.le, rfl⟩
  have hq : c + b • u₂ ∈ ray c u₂ := ⟨b, hb.le, rfl⟩
  have h₂ := segment_bound hK''.isOpen_compl (c + a • u₁) (c + b • u₂)
    (fun h => h (Or.inl (Or.inr hp))) B' hB' (ray c u₂) (ray_convex c u₂) hq
    (by rw [compl_compl, hB'eq])
  have hs (X S : Set (ℝ × ℝ)) : Xᶜ \ S = (X ∪ S)ᶜ := by ext; simp
  rw [hs] at h₀ h₁ h₂
  rw [show K ∪ longLeggedA c u₁ u₂ a b =
      K ∪ ray c u₁ ∪ ray c u₂ ∪ segment ℝ (c + a • u₁) (c + b • u₂) by
    dsimp [longLeggedA]; ac_rfl]
  refine h₂.trans ((add_le_add_left h₁ _).trans
    ((add_le_add_left (add_le_add_left h₀ _) _).trans ?_))
  simp only [Fintype.card_option, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact le_of_eq (by ring)

private theorem all_longLeggedA_bound {n : ℕ} (c u₁ u₂ : Fin n → ℝ × ℝ) (a b : Fin n → ℝ)
    (h : ∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) :
    (regions (⋃ i, longLeggedA (c i) (u₁ i) (u₂ i) (a i) (b i))ᶜ).encard ≤
      (1 + 2 * n + 9 * n.choose 2 : ℕ) := by
  classical
  let K (s : Finset (Fin n)) := ⋃ i ∈ s, longLeggedA (c i) (u₁ i) (u₂ i) (a i) (b i)
  have hbase : regions (univ : Set (ℝ × ℝ)) = {univ} := by
    ext x
    simp [regions, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have hcard (s : Finset (Fin n)) :
      (regions (K s)ᶜ).encard ≤ (1 + 2 * s.card + 9 * s.card.choose 2 : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp [K, hbase]
    | @insert i s his ih =>
      let B (x : s × Fin 3) := pieceA (c x.1) (u₁ x.1) (u₂ x.1) (a x.1) (b x.1) x.2
      have heq : (⋃ x, B x) = K s := by
        simp only [B, K, iUnion_prod', piecesA_eq, iUnion_subtype]
      have hKi : K (insert i s) = K s ∪ longLeggedA (c i) (u₁ i) (u₂ i) (a i) (b i) := by
        change (⋃ x ∈ insert i s, longLeggedA (c x) (u₁ x) (u₂ x) (a x) (b x)) =
          (⋃ x ∈ s, longLeggedA (c x) (u₁ x) (u₂ x) (a x) (b x)) ∪
            longLeggedA (c i) (u₁ i) (u₂ i) (a i) (b i)
        rw [Finset.set_biUnion_insert, union_comm]
      have hi := added_longLeggedA_bound B (fun x => pieceA_convex _ _ _ _ _ _)
        (fun x => pieceA_closed _ _ _ _ _ (h x.1).1 (h x.1).2.1 _)
        (c i) (u₁ i) (u₂ i) (a i) (b i) (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2
      rw [heq, ← hKi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hi
      refine hi.trans ((add_le_add_left ih _).trans ?_)
      rw [← Nat.cast_add, Finset.card_insert_of_notMem his, Nat.choose_succ_succ' _ 1,
        Nat.choose_one_right, Nat.cast_le]
      simp only [show 1 + 1 = 2 from rfl]
      omega
  simpa [K] using hcard Finset.univ

/-! ## Attainment via a simple arrangement of supporting lines -/

-- In group i the three lines have slopes 6i, 6i + 1, 6i + 2 and intercept offsets 1, 0, 3.
-- Legs (i, 1) and (i, 2) meet at height -3 and extend upward (t ≥ -3).
-- Crossbar (i, 0) meets leg (i, 2) at height -1 and leg (i, 1) at height 1.
-- All inter-group crossings lie strictly inside (-1, 1).
private abbrev StrandA (n : ℕ) := Fin n × Fin 3
private def slopeA {n : ℕ} (a : StrandA n) : ℝ := (6 * a.1.val + a.2.val : ℕ)
private def offsetA (j : Fin 3) : ℝ := ![1, 0, 3] j

private theorem slopeA_inj {n : ℕ} : Function.Injective (@slopeA n) := by
  intro a b he
  have h : 6 * a.1.val + a.2.val = 6 * b.1.val + b.2.val := by
    unfold slopeA at he
    exact_mod_cast he
  apply Prod.ext <;> apply Fin.ext <;> omega

open Polynomial in
private noncomputable def ordinateA {n : ℕ} (a : StrandA n) : ℝ[X] :=
  X ^ (a.1.val + 1) + C (offsetA a.2)

open Polynomial in
private noncomputable def determinantA {n : ℕ} (a b c : StrandA n) : ℝ[X] :=
  ordinateA a * C (slopeA b - slopeA c) + ordinateA b * C (slopeA c - slopeA a) +
    ordinateA c * C (slopeA a - slopeA b)

open Polynomial in
private theorem determinantA_ne {n : ℕ} (a b c : StrandA n) (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) : determinantA a b c ≠ 0 := by
  have coef (a b c : StrandA n) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) :
      (determinantA a b c).coeff (a.1.val + 1) = slopeA b - slopeA c := by
    have hb : a.1.val ≠ b.1.val := fun he => hab (Fin.ext he)
    have hc : a.1.val ≠ c.1.val := fun he => hac (Fin.ext he)
    simp only [determinantA, ordinateA, coeff_add, coeff_mul_C, coeff_X_pow]
    simp [hb, hc]
  have single (a b c : StrandA n) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b ≠ c) :
      determinantA a b c ≠ 0 := by
    intro he
    have h := coef a b c hab hac
    rw [he, coeff_zero, eq_comm, sub_eq_zero] at h
    exact hbc (slopeA_inj h)
  have cyc (a b c : StrandA n) : determinantA a b c = determinantA b c a := by
    unfold determinantA
    abel
  by_cases ha : a.1 = b.1
  · by_cases hb : b.1 = c.1
    · obtain ⟨i, j⟩ := a
      obtain ⟨i', k⟩ := b
      obtain ⟨i'', l⟩ := c
      change i = i' at ha
      change i' = i'' at hb
      subst i'; subst i''
      intro he
      have h := congrArg (fun f : ℝ[X] => f.eval 0) he
      fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first
        | exact (hab rfl).elim
        | exact (hbc rfl).elim
        | exact (hca rfl).elim
        | (simp [determinantA, ordinateA, slopeA, offsetA] at h; linarith)
    · rw [cyc, cyc b]
      exact single c a b (by simpa [ha] using Ne.symm hb) (Ne.symm hb) hab
  · by_cases hc : a.1 = c.1
    · rw [cyc]
      exact single b c a (hc ▸ Ne.symm ha) (Ne.symm ha) hca
    · exact single a b c ha hc hbc

private def interceptA {n : ℕ} (s : ℝ) (a : StrandA n) : ℝ := s ^ (a.1.val + 1) + offsetA a.2

open Polynomial in
private theorem choose_interceptsA (n : ℕ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ (a b c : StrandA n) (t : ℝ),
      a ≠ b → lineAt (interceptA s) slopeA a t = lineAt (interceptA s) slopeA b t →
      lineAt (interceptA s) slopeA c t = lineAt (interceptA s) slopeA a t → c = a ∨ c = b := by
  classical
  let fs := (Finset.univ : Finset (StrandA n × StrandA n × StrandA n)).image
    (fun x => determinantA x.1 x.2.1 x.2.2)
  let bad := ⋃ f ∈ (fs.erase 0 : Finset ℝ[X]), {x | f.IsRoot x}
  have hbad : bad.Finite := (fs.erase 0).finite_toSet.biUnion (fun f hf =>
    finite_setOfPred_isRoot (Finset.mem_erase.1 hf).1)
  obtain ⟨s, hs, hs'⟩ := (Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).exists_notMem_finite hbad
  refine ⟨s, hs, ?_⟩
  intro a b c t hab h₁ h₂
  by_contra! h
  have hf : determinantA a b c ∈ fs.erase 0 := Finset.mem_erase.mpr
    ⟨determinantA_ne a b c hab h.2.symm h.1,
      Finset.mem_image.mpr ⟨(a, b, c), Finset.mem_univ _, rfl⟩⟩
  apply hs' (mem_iUnion₂_of_mem hf ?_)
  change (determinantA a b c).eval s = 0
  simp only [determinantA, ordinateA, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  dsimp [lineAt, interceptA] at h₁ h₂
  linear_combination (slopeA a - slopeA c) * h₁ + (slopeA a - slopeA b) * h₂

private theorem cross_heightA_inter {n : ℕ} {s : ℝ} (hs : s ∈ Ioo 0 1) {a b : StrandA n}
    (hgrp : a.1 ≠ b.1) {t : ℝ}
    (he : lineAt (interceptA s) slopeA a t = lineAt (interceptA s) slopeA b t) :
    t ∈ Ioo (-1) 1 := by
  have hpos (i : Fin n) : 0 < s ^ (i.val + 1) := pow_pos hs.1 _
  have hlt (i : Fin n) : s ^ (i.val + 1) < 1 := pow_lt_one₀ hs.1.le hs.2 (by omega)
  have hoff (j : Fin 3) : 0 ≤ offsetA j ∧ offsetA j ≤ 3 := by
    fin_cases j <;> norm_num [offsetA, Fin.isValue]
  have hsep (x y : StrandA n) (hh : x.1 < y.1) : slopeA x + 4 ≤ slopeA y := by
    change ↑(6 * x.1.val + x.2.val) + (4 : ℝ) ≤ ↑(6 * y.1.val + y.2.val)
    exact_mod_cast (show 6 * x.1.val + x.2.val + 4 ≤ 6 * y.1.val + y.2.val by
      change x.1.val < y.1.val at hh
      omega)
  have hdiff (x y : StrandA n) : interceptA s x - interceptA s y < 4 := by
    dsimp [interceptA]
    linarith [(hoff x.2).1, (hoff x.2).2, (hoff y.2).1, (hoff y.2).2, hpos y.1, hlt x.1]
  have step (x y : StrandA n) (hh : x.1 < y.1)
      (hxy : lineAt (interceptA s) slopeA x t = lineAt (interceptA s) slopeA y t) :
      t ∈ Ioo (-1) 1 := by
    dsimp [lineAt] at hxy
    have hg := hsep x y hh
    constructor
    · by_contra! hn
      nlinarith [hdiff y x, mul_nonpos_of_nonpos_of_nonneg (show t + 1 ≤ 0 by linarith)
        (show 0 ≤ slopeA y - slopeA x by linarith)]
    · by_contra! hn
      nlinarith [hdiff x y, mul_nonneg (show 0 ≤ t - 1 by linarith)
        (show 0 ≤ slopeA y - slopeA x by linarith)]
  rcases lt_or_gt_of_ne hgrp with hh | hh
  · exact step a b hh he
  · exact step b a hh he.symm

private theorem cross_heightA {n : ℕ} {s : ℝ} (hs : s ∈ Ioo 0 1) {a b : StrandA n} (hab : a ≠ b)
    {t : ℝ} (he : lineAt (interceptA s) slopeA a t = lineAt (interceptA s) slopeA b t) :
    t ∈ Icc (-3) 1 := by
  by_cases hgrp : a.1 = b.1
  · obtain ⟨i, j⟩ := a
    obtain ⟨i', k⟩ := b
    change i = i' at hgrp
    subst i'
    fin_cases j <;> fin_cases k <;>
      first
      | exact (hab rfl).elim
      | (norm_num [lineAt, interceptA, offsetA, slopeA, Fin.isValue] at he
         constructor <;> linarith)
  · have h := cross_heightA_inter hs hgrp he
    exact ⟨by linarith [h.1], h.2.le⟩

private def atHeightA {n : ℕ} (s : ℝ) (a : StrandA n) (t : ℝ) : ℝ × ℝ :=
  (lineAt (interceptA s) slopeA a t, t)

private theorem full_lowerA {n : ℕ} {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hsimple : ∀ (a b c : StrandA n) (t : ℝ),
      a ≠ b → lineAt (interceptA s) slopeA a t = lineAt (interceptA s) slopeA b t →
      lineAt (interceptA s) slopeA c t = lineAt (interceptA s) slopeA a t → c = a ∨ c = b) :
    ((1 + n * 3 + (n * 3).choose 2 : ℕ) : ℕ∞) ≤
      (regions (⋃ a : StrandA n, lineSet (interceptA s a) (slopeA a))ᶜ).encard := by
  let t (e : Cross (@slopeA n)) :=
    (interceptA s e.val.1 - interceptA s e.val.2) / (slopeA e.val.2 - slopeA e.val.1)
  let z (e : Cross (@slopeA n)) := atHeightA s e.val.1 (t e)
  have he (e : Cross (@slopeA n)) :
      lineAt (interceptA s) slopeA e.val.1 (t e) = lineAt (interceptA s) slopeA e.val.2 (t e) := by
    have h := div_mul_cancel₀ (interceptA s e.val.1 - interceptA s e.val.2) (sub_pos.2 e.2).ne'
    dsimp [lineAt, t]
    linear_combination -h
  have hne (e : Cross (@slopeA n)) : e.val.1 ≠ e.val.2 := fun h => e.2.ne (congrArg slopeA h)
  have h := line_arrangement_lower (interceptA s) slopeA slopeA_inj z (-4)
    (fun e => by change (-4 : ℝ) < t e; linarith [(cross_heightA hs (hne e) (he e)).1])
    (fun _ => rfl) (fun e => (he e).symm)
    (fun e c hc => hsimple _ _ c _ (hne e) (he e) hc)
    (fun a b h => by
      by_contra hh
      have h' := (cross_heightA hs hh h).1
      norm_num at h')
  simpa [StrandA, Fintype.card_prod] using h

private def strokeA {n : ℕ} (s : ℝ) (a : StrandA n) (D : Set ℝ) : Set (ℝ × ℝ) :=
  lineSet (interceptA s a) (slopeA a) ∩ Prod.snd ⁻¹' D

private def domainA (j : Fin 3) : Set ℝ := ![Icc (-1) 1, Ici (-3), Ici (-3)] j

private def coreA {n : ℕ} (s : ℝ) : Set (ℝ × ℝ) :=
  ⋃ a : StrandA n, strokeA s a (domainA a.2)

private theorem closed_coreA (n : ℕ) (s : ℝ) : IsClosed (@coreA n s) := by
  apply isClosed_iUnion_of_finite
  intro a
  apply IsClosed.inter (isClosed_eq continuous_fst (by fun_prop))
  apply IsClosed.preimage continuous_snd
  obtain ⟨i, j⟩ := a
  fin_cases j
  · exact isClosed_Icc
  · exact isClosed_Ici
  · exact isClosed_Ici

private theorem alongA {n : ℕ} (s : ℝ) (a : StrandA n) (h r : ℝ) (b : Bool) :
    atHeightA s a h + r • (sign b • (slopeA a, (1 : ℝ))) =
      atHeightA s a (h + r * sign b) := by
  apply Prod.ext <;> simp [atHeightA, lineAt]
  ring

private theorem ray_eq_strokeA {n : ℕ} (s : ℝ) (a : StrandA n) (h : ℝ) (b : Bool) :
    ray (atHeightA s a h) (sign b • (slopeA a, (1 : ℝ))) = strokeA s a (reach b h) := by
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    simp only [alongA]
    refine ⟨rfl, ?_⟩
    change h + r * sign b ∈ reach b h
    cases b <;> simpa [reach, sign] using hr
  · rintro ⟨hz, ht⟩
    change z.1 = interceptA s a + z.2 * slopeA a at hz
    have heq : atHeightA s a z.2 = z := Prod.ext hz.symm rfl
    cases b
    · refine ⟨h - z.2, sub_nonneg.2 (show z.2 ≤ h from ht), ?_⟩
      simp only [alongA]; simpa [sign] using heq
    · refine ⟨z.2 - h, sub_nonneg.2 (show h ≤ z.2 from ht), ?_⟩
      simp only [alongA]; simpa [sign] using heq

private theorem segment_eq_strokeA {n : ℕ} (s : ℝ) (a : StrandA n) :
    segment ℝ (atHeightA s a (-1)) (atHeightA s a 1) = strokeA s a (Icc (-1) 1) := by
  rw [segment_eq_image']
  ext z
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    constructor
    · change _ + _ * (_ - _) = _ + (_ + _ * (_ - _)) * _
      dsimp [atHeightA, lineAt]
      ring
    · change -1 ≤ -1 + t * (1 - -1) ∧ -1 + t * (1 - -1) ≤ (1 : ℝ)
      constructor <;> linarith
  · rintro ⟨hz, ht⟩
    change z.1 = interceptA s a + z.2 * slopeA a at hz
    obtain ⟨h₁, h₂⟩ := ht
    refine ⟨(z.2 + 1) / 2, ⟨by change -1 ≤ z.2 at h₁; linarith,
      by change z.2 ≤ 1 at h₂; linarith⟩, ?_⟩
    apply Prod.ext <;> simp [atHeightA, lineAt, hz] <;> ring

private def tipA {n : ℕ} (s : ℝ) (i : Fin n) : ℝ × ℝ := atHeightA s (i, 1) (-3)
private def leg1A {n : ℕ} (i : Fin n) : ℝ × ℝ := (slopeA (i, 1), 1)
private def leg2A {n : ℕ} (i : Fin n) : ℝ × ℝ := (slopeA (i, 2), 1)

private theorem coreA_eq_longLeggedA (n : ℕ) (s : ℝ) : @coreA n s =
    ⋃ i : Fin n, longLeggedA (tipA s i) (leg1A i) (leg2A i) 4 2 := by
  rw [coreA, iUnion_prod']
  congr 1; funext i
  have htip2 : tipA s i = atHeightA s (i, 2) (-3) := by
    refine Prod.ext ?_ rfl
    simp [tipA, atHeightA, lineAt, interceptA, slopeA, offsetA]; ring
  have hcross1 : tipA s i + (4 : ℝ) • leg1A i = atHeightA s (i, 0) 1 := by
    refine Prod.ext ?_ ?_
    · simp [tipA, leg1A, atHeightA, lineAt, interceptA, slopeA, offsetA]; ring
    · simp [tipA, leg1A, atHeightA]; ring
  have hcross2 : tipA s i + (2 : ℝ) • leg2A i = atHeightA s (i, 0) (-1) := by
    refine Prod.ext ?_ ?_
    · simp [tipA, leg2A, atHeightA, lineAt, interceptA, slopeA, offsetA]; ring
    · simp [tipA, leg2A, atHeightA]; ring
  have hr1 := ray_eq_strokeA s (i, 1) (-3) true
  have hr2 := ray_eq_strokeA s (i, 2) (-3) true
  simp only [sign, ↓reduceIte, one_smul] at hr1 hr2
  change _ = ray (tipA s i) (leg1A i) ∪ ray (tipA s i) (leg2A i) ∪
    segment ℝ (tipA s i + (4 : ℝ) • leg1A i) (tipA s i + (2 : ℝ) • leg2A i)
  rw [show ray (tipA s i) (leg1A i) = strokeA s (i, 1) (Ici (-3)) from hr1,
    show ray (tipA s i) (leg2A i) = strokeA s (i, 2) (Ici (-3)) from htip2 ▸ hr2,
    hcross1, hcross2, segment_symm, segment_eq_strokeA]
  calc
    _ = strokeA s (i, 0) (Icc (-1) 1) ∪
        (strokeA s (i, 1) (Ici (-3)) ∪ strokeA s (i, 2) (Ici (-3))) := by
      simp [iUnion_fin_add_one_eq_iUnion_succ, domainA]
    _ = _ := by ac_rfl

private abbrev TailA (n : ℕ) := Fin n × Fin 4
private def strandA {n : ℕ} (a : TailA n) : StrandA n :=
  (a.1, ![0, 0, 1, 2] a.2)
private def tailHeightA {n : ℕ} (a : TailA n) : ℝ :=
  ![1, -1, -3, -3] a.2
private def tailUpA {n : ℕ} (a : TailA n) : Bool :=
  ![true, false, false, false] a.2
private def tailTipA {n : ℕ} (s : ℝ) (a : TailA n) : ℝ × ℝ :=
  atHeightA s (strandA a) (tailHeightA a)
private def tailDirA {n : ℕ} (a : TailA n) : ℝ × ℝ :=
  sign (tailUpA a) • (slopeA (strandA a), (1 : ℝ))

private theorem tailDirA_ne {n : ℕ} (a : TailA n) : tailDirA a ≠ 0 := by
  intro hz
  have h := congrArg Prod.snd hz
  rcases a with ⟨i, k⟩
  fin_cases k <;> norm_num [tailDirA, tailUpA, sign] at h

private theorem coreA_and_tails (n : ℕ) (s : ℝ) :
    @coreA n s ∪ ⋃ a : TailA n, ray (tailTipA s a) (tailDirA a) =
      ⋃ a : StrandA n, lineSet (interceptA s a) (slopeA a) := by
  have htail (a : TailA n) := ray_eq_strokeA s (strandA a) (tailHeightA a) (tailUpA a)
  ext p
  constructor
  · rintro (h | h)
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion_of_mem a ha.1
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion_of_mem (strandA a) ((htail a) ▸ ha : p ∈ strokeA _ _ _).1
  · rintro hp
    obtain ⟨⟨i, j⟩, hi⟩ := mem_iUnion.1 hp
    by_cases h : p.2 ∈ domainA j
    · exact Or.inl (mem_iUnion_of_mem (i, j) ⟨hi, h⟩)
    · refine Or.inr ?_
      have hh (k : Fin 4) (hj : strandA (i, k) = (i, j))
          (ht : p.2 ∈ reach (tailUpA (i, k)) (tailHeightA (i, k))) :
          p ∈ ⋃ a : TailA n, ray (tailTipA s a) (tailDirA a) :=
        mem_iUnion_of_mem (i, k) ((htail (i, k)).ge ⟨hj ▸ hi, ht⟩)
      fin_cases j
      · change ¬ (-1 ≤ p.2 ∧ p.2 ≤ 1) at h
        rcases le_or_gt (-1) p.2 with h' | h'
        · exact hh 0 rfl (le_of_not_ge fun h'' => h ⟨h', h''⟩)
        · exact hh 1 rfl h'.le
      · exact hh 2 rfl (le_of_not_ge h)
      · exact hh 3 rfl (le_of_not_ge h)

private theorem tails_boundA {n : ℕ} {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (regions (⋃ a : StrandA n, lineSet (interceptA s a) (slopeA a))ᶜ).encard ≤
      (regions (@coreA n s)ᶜ).encard + ↑(4 * n : ℕ) := by
  have htrace (a : TailA n) (r : ℝ) (hr : 0 < r) (c : StrandA n)
      (hc : tailTipA s a + r • tailDirA a ∈ lineSet (interceptA s c) (slopeA c)) :
      strandA a = c := by
    change atHeightA s (strandA a) (tailHeightA a) + r • _ ∈ _ at hc
    rw [tailDirA, alongA] at hc
    by_contra hne
    rcases a with ⟨i, k⟩
    by_cases hgrp : (strandA (i, k)).1 = c.1
    · obtain ⟨j, m⟩ := c
      change i = j at hgrp
      subst j
      fin_cases k <;> fin_cases m <;>
        first
        | exact (hne rfl).elim
        | (norm_num [lineSet, atHeightA, lineAt, interceptA, offsetA, slopeA, strandA,
            tailHeightA, tailUpA, sign, Fin.isValue] at hc; linarith)
    · have h := cross_heightA_inter hs hgrp hc
      fin_cases k <;> simp [tailHeightA, tailUpA, sign, Fin.isValue] at h <;> linarith
  have h := extend_rays (@coreA n s) (closed_coreA n s) (tailTipA s) tailDirA tailDirA_ne
    (by
      intro a
      apply mem_iUnion_of_mem (strandA a)
      refine ⟨rfl, ?_⟩
      rcases a with ⟨i, k⟩
      fin_cases k <;>
        norm_num [strandA, tailHeightA, domainA, tailTipA, atHeightA, Fin.isValue])
    (by
      intro a r hr hk
      obtain ⟨c, hc⟩ := mem_iUnion.1 hk
      have he := htrace a r hr c hc.1
      subst c
      have ht := hc.2
      change tailHeightA a + r * (sign (tailUpA a) * 1) ∈ domainA (strandA a).2 at ht
      rcases a with ⟨i, k⟩
      fin_cases k <;>
        simp [tailHeightA, tailUpA, sign, strandA, domainA, Fin.isValue] at ht <;> linarith)
    (by
      intro a b hab r hr hmem
      rw [show ray (tailTipA s b) (tailDirA b) = _ from
        ray_eq_strokeA s (strandA b) (tailHeightA b) (tailUpA b)] at hmem
      have he := htrace a r hr (strandA b) hmem.1
      have ht := hmem.2
      change tailHeightA a + r * (sign (tailUpA a) * 1) ∈
        reach (tailUpA b) (tailHeightA b) at ht
      obtain ⟨i, k⟩ := a
      obtain ⟨j, l⟩ := b
      have hi : i = j := congrArg Prod.fst he
      subst j
      fin_cases k <;> fin_cases l <;>
        first
        | exact hab rfl
        | (simp [strandA] at he; done)
        | (simp [tailHeightA, tailUpA, sign, reach, Fin.isValue] at ht; linarith))
  rw [coreA_and_tails] at h
  simpa [TailA, Fintype.card_prod, mul_comm] using h

private theorem attained (n : ℕ) : ∃ (c u₁ u₂ : Fin n → ℝ × ℝ) (a b : Fin n → ℝ),
    (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
    1 + 2 * n + 9 * n.choose 2 =
      planeRegionCount (⋃ i, longLeggedA (c i) (u₁ i) (u₂ i) (a i) (b i)) := by
  obtain ⟨s, hs, hsimple⟩ := choose_interceptsA n
  have hcond (i : Fin n) : leg1A i ≠ 0 ∧ leg2A i ≠ 0 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 2 := by
    refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;>
      (intro h; have he := congrArg Prod.snd h; norm_num [leg1A, leg2A] at he)
  refine ⟨tipA s, leg1A, leg2A, fun _ => 4, fun _ => 2, hcond, ?_⟩
  have hupper := all_longLeggedA_bound (tipA s) leg1A leg2A (fun _ => 4) (fun _ => 2) hcond
  have hlower := (full_lowerA hs hsimple).trans (tails_boundA hs)
  have doubleChoose (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]; nlinarith
  have harith : 1 + n * 3 + (n * 3).choose 2 = (1 + 2 * n + 9 * n.choose 2) + 4 * n := by
    nlinarith [doubleChoose n, doubleChoose (n * 3)]
  rw [harith, Nat.cast_add] at hlower
  have h := (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 hlower
  rw [coreA_eq_longLeggedA] at h
  simpa only [planeRegionCount, regions, Set.ncard, ENat.toNat_natCast] using
    congrArg ENat.toNat (le_antisymm h hupper)

end MetaMathlibExt.isGreatest_planeRegionCount_longLeggedA

namespace MetaMathlibExt

@[expose] public section

open isGreatest_planeRegionCount_longLeggedA isGreatest_planeRegionCount_threeArmedV in
/-- **Maximum region count for long-legged A's.** For a tip $c \in \mathbb{R}^2$, nonzero vectors
$u_1, u_2 \in \mathbb{R}^2$ and reals $a, b > 0$, the long-legged A is the union of the rays
$\{c + s u_1 : s \ge 0\}$ and $\{c + s u_2 : s \ge 0\}$ and the crossbar segment
$[c + a u_1, c + b u_2]$. For every natural number $n$, the largest number of regions into which
the union of $n$ long-legged A's can divide the plane is $(9n^2 - 5n + 2)/2$.

Source: David O. H. Cutler, Jonas Karlsson and Neil J. A. Sloane, *Cutting a Pancake with an
Exotic Knife*, Journal of Integer Sequences 29 (2026), Article 26.4.5, Theorem 1
(`jis-2026-26.4.5-thm-1`), with the definition in the section *The long-legged A*. -/
public theorem isGreatest_planeRegionCount_longLeggedA (n : ℕ) :
    IsGreatest {N : ℕ | ∃ (c u₁ u₂ : Fin n → ℝ × ℝ) (a b : Fin n → ℝ),
      (∀ i, u₁ i ≠ 0 ∧ u₂ i ≠ 0 ∧ 0 < a i ∧ 0 < b i) ∧
        N = planeRegionCount (⋃ i, ((fun s : ℝ => c i + s • u₁ i) '' Set.Ici 0 ∪
          (fun s : ℝ => c i + s • u₂ i) '' Set.Ici 0 ∪
          segment ℝ (c i + a i • u₁ i) (c i + b i • u₂ i)))}
      ((9 * n ^ 2 - 5 * n + 2) / 2) := by
  rw [← max_count_nat]
  constructor
  · exact attained n
  · rintro N ⟨c, u₁, u₂, a, b, hcond, rfl⟩
    have h := all_longLeggedA_bound c u₁ u₂ a b hcond
    have hf := Set.encard_lt_top_iff.1 (h.trans_lt (ENat.natCast_lt_top _))
    rw [← hf.cast_ncard_eq, Nat.cast_le] at h
    exact h

end

end MetaMathlibExt
