/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SuccinctReachability
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Fair infinite paths in succinctly presented graphs in polynomial space

A graph on the bitstrings of a given length, with a set of initial vertices and with fairness
conditions which an infinite path has to meet infinitely often, is presented succinctly when all of
these are given by polynomial-time maps. A problem which asks one query about the existence of a
fair infinite path (`HasFairPath`) in such a graph is in `PSPACE` (`mem_PSPACE_of_hasFairPath`).
This is the emptiness problem of generalised Büchi automata with succinctly presented states.

Source: derived here.
-/

namespace Cslib.Complexity.SuccinctReachability

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding

set_option autoImplicit false

/-! ### Fair paths and lassos -/

variable {κ : Type}

/-- **Fair infinite paths of bitstrings.** Let $\kappa$ be a set, let $I$ be a Boolean test on pairs
of an element of $\kappa$ and a bitstring, let $T$ be a Boolean test on triples of an element of
$\kappa$ and two bitstrings, and let $O$ map pairs of an element of $\kappa$ and a bitstring to
bitstrings. For $a \in \kappa$ and $m \in \mathbb{N}$, a fair infinite path exists when there is a
sequence $s_0, s_1, \dots$ of bitstrings of length $m$ such that $I(a, s_0)$ holds,
$T(a, s_n, s_{n+1})$ holds for every $n$, and for every $j < m$ there are infinitely many $n$ for
which the bit of $O(a, s_n)$ at position $j$, counted from $0$, is $1$; a missing bit counts as $0$.
-/
@[expose] public def HasFairPath (I : κ × List Bool → Bool) (T : κ × (List Bool × List Bool) → Bool)
    (O : κ × List Bool → List Bool) (a : κ) (m : ℕ) : Prop :=
  ∃ ss : ℕ → List Bool, (∀ n, (ss n).length = m) ∧ I (a, ss 0) = true ∧
    (∀ n, T (a, (ss n, ss (n + 1))) = true) ∧
    ∀ j < m, ∀ N, ∃ n ≥ N, (O (a, ss n)).getD j false = true

variable (I : κ × List Bool → Bool) (T : κ × (List Bool × List Bool) → Bool)
  (O : κ × List Bool → List Bool) (a : κ) (m : ℕ)

-- A path from an initial vertex through `f i`, …, `f (i + l)` and back to `f i`, which meets
-- every fairness condition on the way round.
private def Lasso : Prop :=
  ∃ (f : ℕ → List Bool) (i l : ℕ), (∀ n, (f n).length = m) ∧ I (a, f 0) = true ∧
    (∀ n < i + l, T (a, (f n, f (n + 1))) = true) ∧ T (a, (f (i + l), f i)) = true ∧
    ∀ j < m, ∃ n, i ≤ n ∧ n ≤ i + l ∧ (O (a, f n)).getD j false = true

-- Positions along the infinite path that goes round a lasso.
private def idx (i l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if idx i l n = i + l then i else idx i l n + 1

private theorem idx_le (i l n : ℕ) : idx i l n ≤ i + l := by
  induction n with
  | zero => simp [idx]
  | succ n ih => rw [idx]; split <;> omega

private theorem idx_add {i l n k : ℕ} (h : idx i l n + k ≤ i + l) :
    idx i l (n + k) = idx i l n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, idx, ih (by omega), ite_eq_right (by omega)]
    omega

private theorem exists_idx {i l j : ℕ} (N : ℕ) (h₁ : i ≤ j) (h₂ : j ≤ i + l) :
    ∃ n ≥ N, idx i l n = j := by
  have h := idx_le i l N
  have e₁ : idx i l (N + (i + l - idx i l N)) = i + l := by rw [idx_add (by omega)]; omega
  have e₂ : idx i l (N + (i + l - idx i l N) + 1) = i := by rw [idx, ite_eq_left e₁]
  refine ⟨N + (i + l - idx i l N) + 1 + (j - i), by omega, ?_⟩
  rw [idx_add (by omega), e₂]
  omega

variable {I T O a m}

private theorem Lasso.hasFairPath (h : Lasso I T O a m) : HasFairPath I T O a m := by
  obtain ⟨f, i, l, hl, h0, hT, hc, hO⟩ := h
  refine ⟨fun n => f (idx i l n), fun n => hl _, h0, fun n => ?_, fun j hj N => ?_⟩
  · have := idx_le i l n
    simp only [idx]
    split
    · rename_i h; rwa [h]
    · exact hT _ (by omega)
  · obtain ⟨n, h₁, h₂, h₃⟩ := hO j hj
    obtain ⟨k, hk, he⟩ := exists_idx N h₁ h₂
    exact ⟨k, hk, by simpa only [he] using h₃⟩

private theorem HasFairPath.lasso (h : HasFairPath I T O a m) : Lasso I T O a m := by
  obtain ⟨ss, hl, h0, hT, hO⟩ := h
  let v : ℕ → List.Vector Bool m := fun n => ⟨ss n, hl n⟩
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber v
  have hinf := Set.infinite_coe_iff.mp hc
  obtain ⟨n₁, h₁⟩ := hinf.nonempty
  choose g hg hg' using fun j : Fin m => hO j j.2 n₁
  obtain ⟨n₂, h₂, hlt⟩ := hinf.exists_gt (n₁ + ∑ j, g j)
  have he : ss n₂ = ss n₁ := congrArg Subtype.val (h₂.trans h₁.symm)
  obtain ⟨l, rfl⟩ : ∃ l, n₂ = n₁ + l + 1 := ⟨n₂ - 1 - n₁, by omega⟩
  refine ⟨ss, n₁, l, hl, h0, fun n _ => hT n, he ▸ hT (n₁ + l), fun j hj => ?_⟩
  have := Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨j, hj⟩)
  exact ⟨g ⟨j, hj⟩, hg _, by omega, hg' _⟩

/-! ### The search graph -/

-- A vertex holds two phase bits, the current configuration, the fairness conditions met so far
-- on the loop and the configuration in which the loop started.
private def vx (b c : Bool) (x p s : List Bool) : List Bool := b :: c :: (x ++ (p ++ s))

-- The parts of a vertex: phase, configuration, conditions met and start of the loop.
private def ph (u : List Bool) : Bool × Bool := (u.headD false, u.tail.headD false)

private def cf (m : ℕ) (u : List Bool) : List Bool := u.tail.tail.take m

private def pn (m : ℕ) (u : List Bool) : List Bool := (u.tail.tail.drop m).take m

private def sv (m : ℕ) (u : List Bool) : List Bool := (u.tail.tail.drop m).drop m

private def orL (p q : List Bool) : List Bool := (p.zip q).map fun x => x.1 || x.2

private theorem ph_vx (b c : Bool) (x p s : List Bool) : ph (vx b c x p s) = (b, c) := rfl

private theorem cf_vx (b c : Bool) {x : List Bool} (p s : List Bool) (hx : x.length = m) :
    cf m (vx b c x p s) = x := by
  simp [cf, vx, ← hx]

private theorem pn_vx (b c : Bool) {x p : List Bool} (s : List Bool) (hx : x.length = m)
    (hp : p.length = m) : pn m (vx b c x p s) = p := by
  simp [pn, vx, List.drop_left' hx, List.take_left' hp]

private theorem sv_vx (b c : Bool) {x p : List Bool} (s : List Bool) (hx : x.length = m)
    (hp : p.length = m) : sv m (vx b c x p s) = s := by
  simp only [sv, vx, List.tail_cons, List.drop_left' hx, List.drop_left' hp]

private theorem length_orL {p q : List Bool} (hp : p.length = m) (hq : q.length = m) :
    (orL p q).length = m := by
  simp [orL, hp, hq]

private theorem getD_orL : ∀ (p q : List Bool) (j : ℕ), p.length = q.length →
    (orL p q).getD j false = (p.getD j false || q.getD j false)
  | [], [], j, _ => by simp [orL]
  | x :: p, y :: q, 0, _ => by simp [orL]
  | x :: p, y :: q, j + 1, h => by
    simpa [orL] using getD_orL p q j (by simpa using h)

variable (I T O a m)

-- Phase `(false, false)` is the vertex of zeros, `(false, true)` the stem, `(true, false)` the loop
-- and `(true, true)` the end of the search.
private def edge (u v : List Bool) : Bool :=
  (decide (ph u = (false, false)) && (decide (ph v = (false, true)) && I (a, cf m v))) ||
  ((decide (ph u = (false, true)) && (decide (ph v = (false, true)) &&
    T (a, (cf m u, cf m v)))) ||
  ((decide (ph u = (false, true)) && (decide (ph v = (true, false)) &&
    (decide (cf m v = cf m u) && (decide (sv m v = cf m u) &&
      decide (pn m v = O (a, cf m u)))))) ||
  ((decide (ph u = (true, false)) && (decide (ph v = (true, false)) &&
    (T (a, (cf m u, cf m v)) && (decide (sv m v = sv m u) &&
      decide (pn m v = orL (pn m u) (O (a, cf m v))))))) ||
  (decide (ph u = (true, false)) && (decide (ph v = (true, true)) &&
    (T (a, (cf m u, sv m u)) && decide (pn m u = List.replicate m true)))))))

private def Edge (u v : List Bool) : Prop :=
  u.length = 2 + (m + (m + m)) ∧ v.length = 2 + (m + (m + m)) ∧ edge I T O a m u v = true

variable {I T O a m}

private theorem length_vx (b c : Bool) {x p s : List Bool} (hx : x.length = m)
    (hp : p.length = m) (hs : s.length = m) : (vx b c x p s).length = 2 + (m + (m + m)) := by
  simp [vx, hx, hp, hs]; omega

private theorem ph_replicate (b : Bool) : ph (List.replicate (2 + (m + (m + m))) b) = (b, b) := by
  rw [Nat.add_comm]; rfl

private theorem Lasso.reach (hOl : ∀ x, x.length = m → (O (a, x)).length = m)
    (h : Lasso I T O a m) :
    Relation.ReflTransGen (Edge I T O a m) (List.replicate (2 + (m + (m + m))) false)
      (List.replicate (2 + (m + (m + m))) true) := by
  obtain ⟨f, i, l, hl, h0, hT, hc, hO⟩ := h
  let o := List.replicate m false
  have ho : o.length = m := by simp [o]
  have stem : ∀ n ≤ i, Relation.ReflTransGen (Edge I T O a m)
      (List.replicate (2 + (m + (m + m))) false) (vx false true (f n) o o) := by
    intro n
    induction n with
    | zero =>
      refine fun _ => .single ⟨by simp, length_vx _ _ (hl _) ho ho, ?_⟩
      simp [edge, ph_replicate, ph_vx, cf_vx _ _ _ _ (hl _), h0]
    | succ n ih =>
      refine fun hn => (ih (by omega)).tail
        ⟨length_vx _ _ (hl _) ho ho, length_vx _ _ (hl _) ho ho, ?_⟩
      simp [edge, ph_vx, cf_vx _ _ _ _ (hl _), hT n (by omega)]
  obtain ⟨acc, acc₀, acc₁⟩ : ∃ acc : ℕ → List Bool, acc 0 = O (a, f i) ∧
      ∀ n, acc (n + 1) = orL (acc n) (O (a, f (i + (n + 1)))) :=
    ⟨fun n => Nat.rec (O (a, f i)) (fun n p => orL p (O (a, f (i + (n + 1))))) n, rfl,
      fun _ => rfl⟩
  have hacc : ∀ n, (acc n).length = m := by
    intro n
    induction n with
    | zero => rw [acc₀]; exact hOl _ (hl _)
    | succ n ih => rw [acc₁]; exact length_orL ih (hOl _ (hl _))
  have loop : ∀ n ≤ l, Relation.ReflTransGen (Edge I T O a m)
      (List.replicate (2 + (m + (m + m))) false) (vx true false (f (i + n)) (acc n) (f i)) := by
    intro n
    induction n with
    | zero =>
      refine fun _ => (stem i le_rfl).tail
        ⟨length_vx _ _ (hl _) ho ho, length_vx _ _ (hl _) (hacc 0) (hl _), ?_⟩
      simp only [edge, ph_vx, cf_vx _ _ _ _ (hl _), sv_vx _ _ _ (hl _) (hacc 0),
        pn_vx _ _ _ (hl _) (hacc 0)]
      simp [acc₀]
    | succ n ih =>
      refine fun hn => (ih (by omega)).tail
        ⟨length_vx _ _ (hl _) (hacc n) (hl _), length_vx _ _ (hl _) (hacc (n + 1)) (hl _), ?_⟩
      have hs : T (a, (f (i + n), f (i + (n + 1)))) = true := hT (i + n) (by omega)
      simp only [edge, ph_vx, cf_vx _ _ _ _ (hl _), sv_vx _ _ _ (hl _) (hacc _),
        pn_vx _ _ _ (hl _) (hacc _), hs]
      simp [acc₁]
  have mem : ∀ n j, j < m → (∃ k ≤ n, (O (a, f (i + k))).getD j false = true) →
      (acc n).getD j false = true := by
    intro n j hj
    induction n with
    | zero =>
      rintro ⟨k, hk, h⟩
      obtain rfl : k = 0 := by omega
      rwa [acc₀]
    | succ n ih =>
      rintro ⟨k, hk, h⟩
      rw [acc₁, getD_orL _ _ _ ((hacc n).trans (hOl _ (hl _)).symm), Bool.or_eq_true]
      rcases Nat.lt_or_ge n k with h' | h'
      · obtain rfl : k = n + 1 := by omega
        exact .inr h
      · exact .inl (ih ⟨k, h', h⟩)
  have all : acc l = List.replicate m true := by
    refine List.ext_getElem (by simp [hacc]) fun j h₁ h₂ => ?_
    have hj : j < m := by simpa [hacc] using h₁
    obtain ⟨n, hn, hn', h⟩ := hO j hj
    have := mem l j hj ⟨n - i, by omega, by rwa [Nat.add_sub_cancel' hn]⟩
    rw [List.getD_eq_getElem _ _ h₁] at this
    simpa using this
  refine (loop l le_rfl).tail ⟨length_vx _ _ (hl _) (hacc _) (hl _), by simp, ?_⟩
  simp only [edge, ph_vx, ph_replicate, cf_vx _ _ _ _ (hl _), sv_vx _ _ _ (hl _) (hacc _),
    pn_vx _ _ _ (hl _) (hacc _), hc]
  simp [all]

private theorem extend {f : ℕ → List Bool} {i : ℕ} {x : List Bool}
    (hl : ∀ n, (f n).length = m) (hx : x.length = m) (h0 : I (a, f 0) = true)
    (hT : ∀ n < i, T (a, (f n, f (n + 1))) = true)
    (hs : T (a, (f i, x)) = true) :
    ∃ g : ℕ → List Bool, (∀ n ≤ i, g n = f n) ∧ g (i + 1) = x ∧ (∀ n, (g n).length = m) ∧
      I (a, g 0) = true ∧ ∀ n < i + 1, T (a, (g n, g (n + 1))) = true := by
  refine ⟨fun n => if n ≤ i then f n else x, fun n hn => ite_eq_left hn, by simp, fun n => ?_,
    by simpa, fun n hn => ?_⟩
  · dsimp only; split <;> simp [hl, hx]
  · rcases Nat.lt_or_ge n i with h | h
    · simp only [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
      exact hT n h
    · obtain rfl : n = i := by omega
      simpa using hs

private theorem Lasso.of_reach (hOl : ∀ x, x.length = m → (O (a, x)).length = m)
    (h : Relation.ReflTransGen (Edge I T O a m) (List.replicate (2 + (m + (m + m))) false)
      (List.replicate (2 + (m + (m + m))) true)) : Lasso I T O a m := by
  let Inv (u : List Bool) : Prop :=
    (ph u = (false, true) → ∃ (f : ℕ → List Bool) (i : ℕ), (∀ n, (f n).length = m) ∧
      I (a, f 0) = true ∧ (∀ n < i, T (a, (f n, f (n + 1))) = true) ∧ f i = cf m u) ∧
    (ph u = (true, false) → ∃ (f : ℕ → List Bool) (i l : ℕ), (∀ n, (f n).length = m) ∧
      I (a, f 0) = true ∧ (∀ n < i + l, T (a, (f n, f (n + 1))) = true) ∧ f i = sv m u ∧
      f (i + l) = cf m u ∧ ∀ j, (pn m u).getD j false = true →
        ∃ n, i ≤ n ∧ n ≤ i + l ∧ (O (a, f n)).getD j false = true) ∧
    (ph u = (true, true) → Lasso I T O a m)
  have key : ∀ u, Relation.ReflTransGen (Edge I T O a m)
      (List.replicate (2 + (m + (m + m))) false) u → Inv u := by
    intro u hu
    induction hu with
    | refl => simp [Inv, ph_replicate]
    | @tail u v _ huv ih =>
      obtain ⟨hu, hv, huv⟩ := huv
      have hcv : (cf m v).length = m := by simp [cf, hv]
      have hpu : (pn m u).length = m := by simp [pn, hu]; omega
      simp only [edge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
      rcases huv with ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h, h', h''⟩ | ⟨h₁, h₂, h, h', h''⟩ |
        ⟨h₁, h₂, h, h'⟩
      · refine ⟨fun _ => ⟨fun _ => cf m v, 0, fun _ => hcv, h, by simp, rfl⟩, ?_, ?_⟩ <;>
          simp [h₂]
      · obtain ⟨f, i, hl, h0, hT, he⟩ := ih.1 h₁
        obtain ⟨g, -, hg, hgl, hg0, hgT⟩ := extend hl hcv h0 hT (he ▸ h)
        refine ⟨fun _ => ⟨g, i + 1, hgl, hg0, hgT, hg⟩, ?_, ?_⟩ <;> simp [h₂]
      · obtain ⟨f, i, hl, h0, hT, he⟩ := ih.1 h₁
        refine ⟨by simp [h₂], fun _ => ⟨f, i, 0, hl, h0, hT, he.trans h'.symm, he.trans h.symm,
          fun j hj => ⟨i, le_rfl, le_rfl, ?_⟩⟩, by simp [h₂]⟩
        rwa [he, ← h'']
      · obtain ⟨f, i, l, hl, h0, hT, hs, he, hO⟩ := ih.2.1 h₁
        obtain ⟨g, hgf, hg, hgl, hg0, hgT⟩ := extend hl hcv h0 hT (he ▸ h)
        refine ⟨by simp [h₂], fun _ => ⟨g, i, l + 1, hgl, hg0, hgT,
          (hgf i (by omega)).trans (hs.trans h'.symm), hg, fun j hj => ?_⟩, by simp [h₂]⟩
        by_cases hj' : (pn m u).getD j false = true
        · obtain ⟨n, hn, hn', h⟩ := hO j hj'
          exact ⟨n, hn, by omega, by rwa [hgf n hn']⟩
        · refine ⟨i + (l + 1), by omega, le_rfl, ?_⟩
          rw [h'', getD_orL _ _ _ (hpu.trans (hOl _ hcv).symm), Bool.or_eq_true] at hj
          have hg' : g (i + (l + 1)) = cf m v := hg
          rw [hg']
          exact hj.resolve_left hj'
      · obtain ⟨f, i, l, hl, h0, hT, hs, he, hO⟩ := ih.2.1 h₁
        refine ⟨by simp [h₂], by simp [h₂], fun _ => ⟨f, i, l, hl, h0, hT, ?_, fun j hj => ?_⟩⟩
        · rwa [he, hs]
        · refine hO j ?_
          rw [h', List.getD_eq_getElem _ _ (by simpa using hj)]
          simp
  exact (key _ h).2.2 (ph_replicate true)

/-! ### Polynomial time -/

variable (z : κ → List Bool)

private def edgeMap (q : κ × (List Bool × List Bool)) : Bool :=
  edge I T O q.1 (z q.1).length q.2.1 q.2.2

variable [BitstringEncoding κ] {z}

private theorem polyEdge (hI : PolyRaw I) (hT : PolyRaw T) (hO : PolyRaw O) (hz : PolyRaw z) :
    PolyRaw (edgeMap (I := I) (T := T) (O := O) z) := by
  have ha : PolyRaw fun q : κ × (List Bool × List Bool) => q.1 := .fst
  have hu : PolyRaw fun q : κ × (List Bool × List Bool) => q.2.1 := PolyRaw.snd.comp .fst
  have hv : PolyRaw fun q : κ × (List Bool × List Bool) => q.2.2 := PolyRaw.snd.comp .snd
  have hm : PolyRaw fun q : κ × (List Bool × List Bool) => (z q.1).length :=
    (ha.comp hz).comp .length
  have pph {f : κ × (List Bool × List Bool) → List Bool} (hf : PolyRaw f) :
      PolyRaw fun q => ph (f q) := (hf.headD_comp _).pair (hf.tailList.headD_comp _)
  have pcf {f : κ × (List Bool × List Bool) → List Bool} (hf : PolyRaw f) :
      PolyRaw fun q => cf (z q.1).length (f q) := hf.tailList.tailList.take_comp hm
  have ppn {f : κ × (List Bool × List Bool) → List Bool} (hf : PolyRaw f) :
      PolyRaw fun q => pn (z q.1).length (f q) := (hf.tailList.tailList.drop_comp hm).take_comp hm
  have psv {f : κ × (List Bool × List Bool) → List Bool} (hf : PolyRaw f) :
      PolyRaw fun q => sv (z q.1).length (f q) := (hf.tailList.tailList.drop_comp hm).drop_comp hm
  have por {f g : κ × (List Bool × List Bool) → List Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun q => orL (f q) (g q) :=
    PolyRaw.listMap (h := fun q => (f q).zip (g q)) (f := fun _ x => x.1 || x.2)
      ((hf.pair hg).comp .zip) ((PolyRaw.snd.comp .fst).or_comp (PolyRaw.snd.comp .snd))
  have ones : PolyRaw fun q : κ × (List Bool × List Bool) =>
      List.replicate (z q.1).length true :=
    (PolyRaw.listMap (f := fun _ _ => true) (ha.comp hz) (.const _)).congr fun q => by
      simp [List.map_const']
  have is (b c : Bool) {f : κ × (List Bool × List Bool) → List Bool} (hf : PolyRaw f) :
      PolyRaw fun q => decide (ph (f q) = (b, c)) := (pph hf).decide_eq (.const _)
  have pT {f g : κ × (List Bool × List Bool) → List Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun q => T (q.1, (f q, g q)) := (ha.pair (hf.pair hg)).comp hT
  have pO {f : κ × (List Bool × List Bool) → List Bool} (hf : PolyRaw f) :
      PolyRaw fun q => O (q.1, f q) := (ha.pair hf).comp hO
  exact ((is _ _ hu).and_comp ((is _ _ hv).and_comp ((ha.pair (pcf hv)).comp hI))).or_comp
    (((is _ _ hu).and_comp ((is _ _ hv).and_comp (pT (pcf hu) (pcf hv)))).or_comp
    (((is _ _ hu).and_comp ((is _ _ hv).and_comp (((pcf hv).decide_eq (pcf hu)).and_comp
      (((psv hv).decide_eq (pcf hu)).and_comp ((ppn hv).decide_eq (pO (pcf hu))))))).or_comp
    (((is _ _ hu).and_comp ((is _ _ hv).and_comp ((pT (pcf hu) (pcf hv)).and_comp
      (((psv hv).decide_eq (psv hu)).and_comp
        ((ppn hv).decide_eq (por (ppn hu) (pO (pcf hv)))))))).or_comp
    ((is _ _ hu).and_comp ((is _ _ hv).and_comp ((pT (pcf hu) (psv hu)).and_comp
      ((ppn hu).decide_eq ones)))))))

/-- **Fair infinite paths in succinctly presented graphs are found in polynomial space.** Let
$\kappa$ be a type of presentations with a canonical bitstring encoding, and let $c$ be a raw
polynomial-time map from bitstrings to $\kappa$. Let $I$ be a raw polynomial-time test on pairs of a
presentation and a bitstring, let $T$ be a raw polynomial-time test on triples of a presentation
and two bitstrings, let $O$ be a raw polynomial-time map from pairs of a presentation and a
bitstring to bitstrings, let $z$ be a raw polynomial-time map from $\kappa$ to bitstrings such that
$|O(a, x)| = |z(a)|$ whenever $|x| = |z(a)|$, and let $\mathrm{post}$ be a raw polynomial-time test
on pairs of a presentation and a Boolean. If $L$ is a decision problem such that for every
bitstring $x$, $L(x) = \mathrm{post}(c(x), b)$, where $b$ is the truth value of the statement that
there is a fair infinite path of bitstrings of length $|z(c(x))|$ for $c(x)$, $I$, $T$ and $O$, then
$L$ is in $\mathrm{PSPACE}$.

Source: derived here. -/
public theorem mem_PSPACE_of_hasFairPath {L : DecisionProblem} {c : List Bool → κ}
    {post : κ × Bool → Bool} (hc : PolyRaw c) (hI : PolyRaw I) (hT : PolyRaw T) (hO : PolyRaw O)
    (hz : PolyRaw z) (hpost : PolyRaw post)
    (hOl : ∀ a x, x.length = (z a).length → (O (a, x)).length = (z a).length)
    (h : ∀ x b, (b = true ↔ HasFairPath I T O (c x) (z (c x)).length) → L x = post (c x, b)) :
    L ∈ PSPACE := by
  let Z : κ → List Bool := fun a => (true :: true :: (z a ++ (z a ++ z a))).map fun _ => false
  have hZ : PolyRaw Z := PolyRaw.listMap (f := fun _ _ => false)
    ((PolyRaw.const true).cons ((PolyRaw.const true).cons (hz.append (hz.append hz)))) (.const _)
  have hZl (a : κ) : (Z a).length = 2 + ((z a).length + ((z a).length + (z a).length)) := by
    simp [Z]; omega
  refine mem_PSPACE_of_reach hc (polyEdge hI hT hO hz) hZ hpost (fun a => ?_)
    fun x b hb => h x b (hb.trans ?_)
  · simp only [Z, List.map_const', List.length_replicate]
  · rw [hZl]
    exact ⟨fun h => (Lasso.of_reach (hOl _) h).hasFairPath, fun h => h.lasso.reach (hOl _)⟩

end Cslib.Complexity.SuccinctReachability
