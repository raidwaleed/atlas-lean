/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Jump rates and linear observables -/

@[expose] public noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal

open Matrix Set Filter

variable {d K : ℕ}

def linForm (v : Vec d) (x : CountVec d) : ℝ := v ⬝ᵥ realVec x

def diff (p : State d) : ℝ := (p.2.1 : ℝ) - p.2.2

-- Linear observable of the open populations and the controller difference.
def obs (v : Vec d) (t : ℝ) (p : State d) : ℝ := linForm v p.1 + t * diff p

def up (x : CountVec d) := Function.update x 0 (x 0 + 1)

lemma increment (v : Vec d) (x : CountVec d) : linForm v (up x) - linForm v x = v 0 := by
  have he : realVec (up x) - realVec x = Pi.single 0 1 := by
    funext i
    by_cases hi : i = 0 <;> simp [realVec, up, hi]
  rw [linForm, linForm, ← dotProduct_sub, he, dotProduct_single_one]

lemma coord_le (x : CountVec d) (i : Fin (d + 1)) : (x i : ℝ) ≤ ∑ j, (x j : ℝ) :=
  Finset.single_le_sum (f := fun j => (x j : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)

lemma proper_counts (C : ℝ) : {x : CountVec d | (∑ i, (x i : ℝ)) ≤ C}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine (finite_range (fun f : Fin (d + 1) → Fin n => fun i => (f i).val)).subset ?_
  intro x hx
  have hi (i) : x i < n := by exact_mod_cast (coord_le x i).trans_lt (lt_of_le_of_lt hx hn)
  exact ⟨fun i => ⟨x i, hi i⟩, rfl⟩

lemma proper_size (C : ℝ) : {x : State d | size x ≤ C}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ((proper_counts (d := d) C).prod ((finite_Iic n).prod (finite_Iic n))).subset ?_
  intro p hp
  change size p ≤ C at hp
  unfold size at hp
  have hn' : 0 ≤ ∑ i, (p.1 i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have ha := Nat.cast_nonneg (α := ℝ) p.2.1
  have hb := Nat.cast_nonneg (α := ℝ) p.2.2
  refine ⟨show (∑ i, (p.1 i : ℝ)) ≤ C by linarith, ?_, ?_⟩
  · exact_mod_cast (show (p.2.1 : ℝ) ≤ n by linarith)
  · exact_mod_cast (show (p.2.2 : ℝ) ≤ n by linarith)

lemma exists_bound {ι : Type} [Finite ι] (f : ι → ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ i, |f i| ≤ C := by
  have he : ∀ᶠ C : ℝ in atTop, ∀ i, |f i| ≤ C := eventually_all.mpr fun _ => eventually_ge_atTop _
  exact ((eventually_gt_atTop 0).and he).exists

namespace Problem

variable (P : Problem d K)

abbrev openStep (p : State d) (j : Fin K) : State d := (shift p.1 (P.net.ζ j), p.2)
abbrev ref (p : State d) : State d := (p.1, p.2.1+1, p.2.2)
abbrev sense (p : State d) : State d := (p.1, p.2.1, p.2.2+1)
abbrev down (p : State d) : State d := (p.1, p.2.1-1, p.2.2-1)
abbrev raise (p : State d) : State d := (up p.1, p.2)

def zeta (j : Fin K) : Vec d := fun i => (P.net.ζ j i : ℝ)

def total (x : CountVec d) := ∑ j, P.net.prop j x

-- Sum of all firing rates except joint removal, including any formal self-transitions.
def freq (p : State d) := P.total p.1 + P.μ + P.θ * p.1 P.ℓ + P.k * p.2.1

-- Joint removal rate of the controller populations.
def pairRate (p : State d) := P.η * p.2.1 * p.2.2

private lemma nn_act (p : State d) : 0 ≤ P.pairRate p := by
  unfold pairRate; have := P.hη; positivity

lemma q_nn (p y : State d) : 0 ≤ P.q p y := by
  have := P.hμ; have := P.hθ; have := P.hk; have := P.hη
  have hs : 0 ≤ ∑ j, if y = P.openStep p j then P.net.prop j p.1 else 0 :=
    Finset.sum_nonneg fun j _ => ite_nonneg (P.net.prop_nonneg j _) le_rfl
  unfold q closedLoopRate
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hs (ite_nonneg P.hμ.le le_rfl))
    (ite_nonneg (by positivity) le_rfl)) (ite_nonneg (P.nn_act p) le_rfl))
    (ite_nonneg (by positivity) le_rfl)

lemma cases_edge {p y : State d} (hh : 0 < edge P.q p y) :
    (∃ j, 0 < P.net.prop j p.1 ∧ y = P.openStep p j) ∨ y = ref p ∨ y = sense p ∨
    (y = down p ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0) ∨ y = raise p := by
  by_contra! hn
  obtain ⟨hj, hr, hm, hd, ha⟩ := hn
  have hzero (j : Fin K) : (if y = P.openStep p j then P.net.prop j p.1 else 0) = 0 := by
    split
    · rename_i hy
      exact le_antisymm (le_of_not_gt fun h => hj j h hy) (P.net.prop_nonneg _ _)
    · rfl
  have hz : (if y = down p then P.pairRate p else 0) = 0 := by
    split
    · rename_i hy
      by_cases hh' : p.2.1 = 0
      · simp [pairRate, hh']
      simp [pairRate, hd hy hh']
    · rfl
  have he : P.q p y = 0 := by
    change (∑ j, if y = P.openStep p j then P.net.prop j p.1 else 0) +
      (if y = ref p then P.μ else 0) + (if y = sense p then P.θ * p.1 P.ℓ else 0) +
      (if y = down p then P.pairRate p else 0) + (if y = raise p then P.k * p.2.1 else 0) = 0
    simp only [hzero, hz, hr, hm, ha, ite_false, Finset.sum_const_zero, add_zero]
  simp [edge, he] at hh

private lemma firings (p : State d) :
    (∀ j, P.net.prop j p.1 ≤ P.q p (P.openStep p j)) ∧
    P.μ ≤ P.q p (ref p) ∧ P.θ * p.1 P.ℓ ≤ P.q p (sense p) ∧
    P.pairRate p ≤ P.q p (down p) := by
  have hn (y : State d) (j : Fin K) : 0 ≤ if y = P.openStep p j then P.net.prop j p.1 else 0 :=
    ite_nonneg (P.net.prop_nonneg _ _) le_rfl
  let a (y : State d) := ∑ j, if y = P.openStep p j then P.net.prop j p.1 else 0
  have h (y : State d) : a y + (if y = ref p then P.μ else 0) +
      (if y = sense p then P.θ * p.1 P.ℓ else 0) + (if y = down p then P.pairRate p else 0) ≤
      P.q p y := le_add_of_nonneg_right (ite_nonneg (mul_nonneg P.hk.le (Nat.cast_nonneg _)) le_rfl)
  have h' (y : State d) : a y ≤ P.q p y ∧ (if y = ref p then P.μ else 0) ≤ P.q p y ∧
      (if y = sense p then P.θ * p.1 P.ℓ else 0) ≤ P.q p y ∧
      (if y = down p then P.pairRate p else 0) ≤ P.q p y := by
    have hs : 0 ≤ a y := Finset.sum_nonneg fun j _ => hn y j
    have hr : 0 ≤ if y = ref p then P.μ else 0 := ite_nonneg P.hμ.le le_rfl
    have hm : 0 ≤ if y = sense p then P.θ * p.1 P.ℓ else 0 :=
      ite_nonneg (mul_nonneg P.hθ.le (Nat.cast_nonneg _)) le_rfl
    have hd : 0 ≤ if y = down p then P.pairRate p else 0 := ite_nonneg (P.nn_act _) le_rfl
    exact ⟨by linarith only [h y, hr, hm, hd], by linarith only [h y, hs, hm, hd],
      by linarith only [h y, hs, hr, hd], by linarith only [h y, hs, hr, hm]⟩
  refine ⟨fun j => ?_, by simpa using (h' (ref p)).2.1, by simpa using (h' (sense p)).2.2.1,
    by simpa using (h' (down p)).2.2.2⟩
  refine le_trans ?_ (h' _).1
  simpa [a] using Finset.single_le_sum (f := fun i => if P.openStep p j = P.openStep p i then
    P.net.prop i p.1 else 0) (fun i _ => hn _ i) (Finset.mem_univ j)

lemma rates : Rates P.q := by
  have hn (x y) : 0 ≤ edge P.q x y := ite_nonneg le_rfl (P.q_nn x y)
  have hf (x) : (Function.support (edge P.q x)).Finite := by
    refine ((finite_range (P.openStep x)).insert (ref x) |>.insert (sense x) |>.insert (down x)
      |>.insert (raise x)).subset fun y hy => ?_
    rcases P.cases_edge ((hn x y).lt_of_ne (Ne.symm hy)) with
      ⟨j, _, rfl⟩ | rfl | rfl | ⟨rfl,_⟩ | rfl
    · simp
    all_goals simp
  refine ⟨hn, hf, fun x => ?_⟩
  have he : ref x ≠ x := fun e => Nat.succ_ne_self _ (congrArg (fun y => y.2.1) e)
  apply (summable_of_hasFiniteSupport (hf x)).tsum_pos (hn x) (ref x)
  rw [edge, ite_eq_right he]
  exact P.hμ.trans_le (P.firings x).2.1

lemma stays (p : State d) (hp : p ∈ P.space) (y : State d) (hy : 0 < edge P.q p y) :
    y ∈ P.space := by
  rcases P.cases_edge hy with ⟨j, hj, rfl⟩ | rfl | rfl | ⟨rfl,_⟩ | rfl
  · exact ⟨P.closed _ hp.1 _ ⟨j,hj,rfl⟩, mem_univ _⟩
  · exact ⟨hp.1, mem_univ _⟩
  · exact ⟨hp.1, mem_univ _⟩
  · exact ⟨hp.1, mem_univ _⟩
  · exact ⟨P.act _ hp.1, mem_univ _⟩

private abbrev Reach (p y : State d) := Relation.ReflTransGen (fun x z => 0 < edge P.q x z) p y

private lemma reach_open {x y : CountVec d} (hx : x ∈ P.S) (hy : y ∈ P.S) (z : ℕ × ℕ) :
    P.Reach (x,z) (y,z) := by
  have ht := P.irr _ hx _ hy
  clear hy
  induction ht with
  | refl => exact .refl
  | @tail u v _ hstep ih =>
    by_cases he : v = u
    · subst v; exact ih
    obtain ⟨j,hj,rfl⟩ := hstep
    refine .tail ih ?_
    rw [edge, ite_eq_right (show (shift u (P.net.ζ j),z) ≠ (u,z) from
      fun e => he (congrArg Prod.fst e))]
    exact hj.trans_le ((P.firings (u,z)).1 j)

private lemma reach_z {x : CountVec d} (hx : 0 < x P.ℓ) (a b a' b' : ℕ) :
    P.Reach (x,a,b) (x,a',b') := by
  have href (i j : ℕ) : 0 < edge P.q (x,i,j) (x,i+1,j) := by
    rw [edge, ite_eq_right (by simp)]
    exact P.hμ.trans_le (P.firings (x,i,j)).2.1
  have hmeas (i j : ℕ) : 0 < edge P.q (x,i,j) (x,i,j+1) := by
    rw [edge, ite_eq_right (by simp)]
    exact (mul_pos P.hθ (Nat.cast_pos.mpr hx)).trans_le (P.firings (x,i,j)).2.2.1
  have hdown (i j : ℕ) : 0 < edge P.q (x,i+1,j+1) (x,i,j) := by
    rw [edge, ite_eq_right (by simp)]
    exact lt_of_lt_of_le (by unfold pairRate; have := P.hη; positivity)
      (P.firings (x, i + 1, j + 1)).2.2.2
  have ha (n : ℕ) : P.Reach (x,a,b) (x,a+n,b) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact .tail ih (href _ _)
  have hb (i n : ℕ) : P.Reach (x,i,b) (x,i,b+n) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact .tail ih (hmeas _ _)
  have hd (n : ℕ) : P.Reach (x,a'+n,b'+n) (x,a',b') := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact .head (hdown _ _) ih
  have he := (ha (a'+b)).trans (hb _ (b'+a))
  rw [show a+(a'+b) = a'+(a+b) by omega, show b+(b'+a) = b'+(a+b) by omega] at he
  exact he.trans (hd _)

lemma irreducible (h : ∃ x ∈ P.S, 0 < x P.ℓ) (p : State d) (hp : p ∈ P.space)
    (y : State d) (hy : y ∈ P.space) :
    Relation.ReflTransGen (fun x z => 0 < edge P.q x z) p y := by
  obtain ⟨x,hx,hl⟩ := h
  exact (P.reach_open hp.1 hx p.2).trans ((P.reach_z hl p.2.1 p.2.2 y.2.1 y.2.2).trans
    (P.reach_open hx hy.1 y.2))

end Problem
end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal
