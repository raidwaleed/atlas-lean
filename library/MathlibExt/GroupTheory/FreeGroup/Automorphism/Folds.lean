/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.Automorphism.Turns
import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Runs

/-!
# The data of a fold at a degenerating turn

A turn of a reduced graph representative may degenerate under iteration: its two directions
become equal and the path between them becomes trivial. Just before the first degeneracy there
are two distinct directions whose images have the same first edge at the level of the turn. We
record them as a fork and define the words of a new graph in which they share a first edge. We
also compare the factor of a level with the weights of the images of its edges, which bounds the
factors after the fold.
-/

open FreeGroup renaming IsEdgePath → Walk

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

section Improve

variable {G : Type} [Group G] {φ : MulAut G} {K : ℕ}

-- The representative with freely reduced words.
@[expose, nolint docBlame] public def tighten (R : Rep φ K) : Rep φ K where
  toGraphRepresentative := { R.toGraphRepresentative with
    f := fun x => FreeGroup.reduce (R.f x)
    walk := fun x => walk_reduce (R.walk x)
    equi := fun g => by simp only [FreeGroup.reduce.self]; exact R.equi g }
  size := R.size

private theorem incidence_tighten_le (R : Rep φ K) (x y : R.X) :
    incidence (tighten R).f x y ≤ incidence R.f x y :=
  ((FreeGroup.Red.sublist FreeGroup.reduce.red).map Prod.fst).count_le _

-- Free reduction of the words keeps a certificate.
public theorem cert_tighten (R : Rep φ K) {t : ℝ} {m : ℕ} (h : Cert (incidence R.f) t m) :
    Cert (incidence (tighten R).f) t m := by
  obtain ⟨r, u, s, S, hs, hst, hu, hle, hcol, hcard⟩ := h
  refine ⟨r, u, s, S, hs, hst, hu, fun x y hxy => hle x y fun h0 => hxy ?_, fun y => ?_, hcard⟩
  · exact Nat.eq_zero_of_le_zero (h0 ▸ incidence_tighten_le R x y)
  · refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hcol y)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast incidence_tighten_le R x y) (hu x).le

-- The words of the tightened representative are reduced.
public theorem tighten_reduced (R : Rep φ K) (x : R.X) :
    FreeGroup.IsReduced ((tighten R).f x) := by
  change FreeGroup.IsReduced (FreeGroup.reduce (R.f x))
  rw [← FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_toWord

-- The weight of a word as a sum over the underlying letters, counting both signs.
public theorem wt_eq_sum {X : Type} [Fintype X] [DecidableEq X] (w : X → ℝ)
    (l : List (X × Bool)) : wt w l = ∑ y, ((l.map Prod.fst).count y : ℝ) * w y := by
  simpa [List.map_map, Function.comp_def, wt] using weighted_count (l.map Prod.fst) w

-- Keep the given weights on level `h` and set the remaining weights to zero.
@[expose, nolint docBlame]
public def levelWeight {X : Type} (r : X → ℕ) (w : X → ℝ) (h : ℕ) (x : X) : ℝ :=
  if r x = h then w x else 0

-- The weights kept on a level are nonnegative.
public theorem levelWeight_nonneg {X : Type} {r : X → ℕ} {w : X → ℝ} (hw : ∀ x, 0 < w x) (h : ℕ)
    (x : X) : 0 ≤ levelWeight r w h x := by
  unfold levelWeight
  split_ifs
  exacts [(hw x).le, le_rfl]

-- The weights kept on a level are positive exactly on this level.
public theorem levelWeight_pos {X : Type} {r : X → ℕ} {w : X → ℝ} (hw : ∀ x, 0 < w x) {h : ℕ}
    {x : X} : 0 < levelWeight r w h x ↔ r x = h := by
  by_cases hx : r x = h <;> simp [levelWeight, hx, hw]

-- The number of letters in levels of factor `t`.
@[expose, nolint docBlame]
public noncomputable def topCount {X : Type} [Fintype X] (r : X → ℕ) (p : ℕ → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun x => p (r x) = t).card

-- A reduced representative with Perron data and largest factor `t = p h`, in which a turn between
-- successive letters of level `h` in the image of a letter at that level reaches a degenerate turn
-- after `k` steps.
@[expose, nolint docBlame]
public def Failure (R : Rep φ K) (t : ℝ) (r : R.X → ℕ) (p : ℕ → ℝ) (u w : R.X → ℝ)
    (h k : ℕ) : Prop :=
  Levels (incidence R.f) r p u w ∧ (∀ x, p (r x) ≤ t) ∧ p h = t ∧
    (∀ x, FreeGroup.IsReduced (R.f x)) ∧
    ∃ (P : R.X × Bool → List (R.X × Bool)) (D : R.X × Bool → R.X × Bool),
      (∀ d : R.X × Bool, r d.1 = h →
        ∃ rest, dirWord R.f d = P d ++ D d :: rest ∧ wt (levelWeight r w h) (P d) = 0 ∧
          r (D d).1 = h) ∧
      ∃ x, r x = h ∧ ∃ (pre : List (R.X × Bool)) (a : R.X × Bool) (v : List (R.X × Bool))
        (b : R.X × Bool) (post : List (R.X × Bool)), R.f x = pre ++ a :: (v ++ b :: post) ∧
        r a.1 = h ∧ wt (levelWeight r w h) v = 0 ∧ r b.1 = h ∧
        ∃ d, (graphTurn R.toGraphRepresentative P D)^[k]
          ((a.1, !a.2), FreeGroup.mk v, b) = (d, 1, d)

-- There is no failure of depth zero.
public theorem failure_zero (R : Rep φ K) {t : ℝ} {r p u w} {h : ℕ}
    (hf : Failure R t r p u w h 0) : False := by
  obtain ⟨_, _, _, hred, P, D, _, x, _, pre, a, v, b, post, hx, _, _, _, d, hd⟩ := hf
  simp only [Function.iterate_zero, id_eq, Prod.mk.injEq] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  have hr := hred x
  rw [hx] at hr
  have hv : FreeGroup.IsReduced v := hr.infix ⟨pre ++ [a], b :: post, by simp⟩
  have hv' : v = [] := by
    rw [← hv.reduce_eq, ← FreeGroup.toWord_mk, h2, FreeGroup.toWord_one]
  subst hv'
  have hab : b = (a.1, !a.2) := by rw [h3, ← h1]
  have h4 : FreeGroup.IsReduced [a, b] := hr.infix ⟨pre, post, by simp⟩
  rw [hab, FreeGroup.isReduced_cons_cons] at h4
  rcases a with ⟨y, _ | _⟩ <;> simp at h4

-- The letters before the first letter of the level `h` in the image of a direction of this level
-- lie in lower levels.
public theorem lower_prefix {R : Rep φ K} {r : R.X → ℕ} {p u w} {h : ℕ}
    (hc : Levels (incidence R.f) r p u w) {d : R.X × Bool} (hd : r d.1 = h)
    {l q : List (R.X × Bool)} (he : dirWord R.f d = l ++ q)
    (hz : wt (levelWeight r w h) l = 0) : ∀ a ∈ l, r a.1 < h := by
  intro a ha
  have hm : a ∈ dirWord R.f d := he.symm ▸ List.mem_append_left q ha
  have hi : a.1 ∈ (R.f d.1).map Prod.fst := by
    rw [dirWord] at hm
    split at hm
    · exact List.mem_map_of_mem hm
    · simp only [FreeGroup.invRev, List.mem_map, List.mem_reverse] at hm
      obtain ⟨b, hb, rfl⟩ := hm
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
  have hr : r a.1 ≤ h := (hc.le d.1 a.1 (List.count_pos_iff.mpr hi).ne').trans_eq hd
  refine lt_of_le_of_ne hr fun heq => ?_
  have hv := (wt_eq_zero (levelWeight_nonneg hc.wpos h)).mp hz a ha
  rw [levelWeight, ite_eq_left heq] at hv
  exact (hc.wpos _).ne' hv

-- Substitution of words for letters commutes with taking the inverse word.
public theorem flatMap_invRev {X Y : Type} (g : X → List (Y × Bool)) (l : List (X × Bool)) :
    (FreeGroup.invRev l).flatMap (dirWord g) = FreeGroup.invRev (l.flatMap (dirWord g)) := by
  apply MathlibExt.GroupTheory.WordCompression.invRev_subst
  rintro ⟨x, _ | _⟩ <;> simp [dirWord]

-- An edge with paths attached to both ends, read in either orientation.
public theorem code_single {X Y : Type} (j : X → Y) (H : X × Bool → List (Y × Bool))
    (d : X × Bool) :
    [d].flatMap (dirWord fun x => H (x, true) ++ [(j x, true)] ++
      FreeGroup.invRev (H (x, false))) =
      H d ++ [(j d.1, d.2)] ++ FreeGroup.invRev (H (dflip d)) := by
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rcases d with ⟨x, _ | _⟩
  · simp only [dirWord, Bool.false_eq_true, ite_false, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, dflip, Bool.not_false, List.append_assoc]
    rfl
  · rfl

-- An edge path whose letters have unchanged codes is simply relabelled.
public theorem code_unchanged {X Y : Type} (j : X → Y) (g : X → List (Y × Bool))
    {l : List (X × Bool)} (hl : ∀ a ∈ l, g a.1 = [(j a.1, true)]) :
    l.flatMap (dirWord g) = l.map fun a => (j a.1, a.2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
    have ha := hl a List.mem_cons_self
    rcases a with ⟨x, _ | _⟩ <;> simp [dirWord, ha, FreeGroup.invRev]

section Comparison

variable {X : Type} [Fintype X] [DecidableEq X]
    {f : X → List (X × Bool)} {r : X → ℕ} {p : ℕ → ℝ} {u w : X → ℝ}

private theorem level_sum (hc : Levels (incidence f) r p u w) {k : ℕ} {v : X → ℝ}
    (hz : ∀ j, r j < k → v j = 0) :
    ∑ i with r i = k, u i * wt v (f i) = p k * ∑ i with r i = k, u i * v i := by
  have he : ∀ i, r i = k → wt v (f i) = ∑ j with r j = k, (incidence f i j : ℝ) * v j := by
    intro i hi
    rw [wt_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (incidence f i j : ℝ) * v j = _
    split
    · rfl
    next h =>
      by_cases hb : incidence f i j = 0
      · rw [hb, Nat.cast_zero, zero_mul]
      · have := hc.le i j hb
        rw [hz j (by omega), mul_zero]
  calc
    _ = ∑ i with r i = k, ∑ j with r j = k, u i * incidence f i j * v j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he i (Finset.mem_filter.mp hi).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hc' := hc.left j
      rw [(Finset.mem_filter.mp hj).2] at hc'
      simp only [Matrix.of_apply] at hc'
      rw [← Finset.sum_mul, hc', mul_assoc]

-- A nonnegative vector that vanishes below `k` and is positive somewhere on `k` bounds `s` by the
-- Perron factor of `k` when each image there has weight at least `s` times the letter weight. In
-- case of equality the bound on each such image is exact.
public theorem compare_level (hc : Levels (incidence f) r p u w) {k : ℕ} {v : X → ℝ}
    (hv : ∀ x, 0 ≤ v x) (hz : ∀ j, r j < k → v j = 0) (hn : ∃ j, r j = k ∧ 0 < v j)
    {s : ℝ} (hb : ∀ i, r i = k → s * v i ≤ wt v (f i)) :
    s ≤ p k ∧ (s = p k → ∀ i, r i = k → wt v (f i) = s * v i) := by
  let S := Finset.univ.filter fun i => r i = k
  have hsum : ∑ i ∈ S, u i * (wt v (f i) - s * v i) =
      (p k - s) * ∑ i ∈ S, u i * v i := by
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
    congr 1
    · exact level_sum hc hz
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hnn : ∀ i ∈ S, 0 ≤ u i * (wt v (f i) - s * v i) := fun i hi =>
    mul_nonneg (hc.upos i).le (sub_nonneg.mpr (hb i (Finset.mem_filter.mp hi).2))
  obtain ⟨j, hj, hjv⟩ := hn
  have hpos : 0 < ∑ i ∈ S, u i * v i :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hc.upos i).le (hv i))
      ⟨j, by simp [S, hj], mul_pos (hc.upos j) hjv⟩
  constructor
  · have h := Finset.sum_nonneg hnn
    rw [hsum] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h hpos)
  · intro he i hi
    rw [← he, sub_self, zero_mul] at hsum
    have hh := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (by simp [S, hi])
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hc.upos i).ne')

end Comparison

noncomputable section

-- Two distinct directions at level `h` joined by a lower-level path. The substitution does not
-- raise levels. For each direction at `h`, `P` and `D` give the prefix below `h` and the first
-- letter at `h` in its image. For `A` and `B` these letters agree, and prepending the image of the
-- joining path to `P B` gives the same group element as `P A`.
@[nolint docBlame]
public structure Fork (R : Rep φ K) (r : R.X → ℕ) (h : ℕ) where
  /-- The first direction of the turn. -/
  A : R.X × Bool
  /-- The second direction of the turn. -/
  B : R.X × Bool
  /-- The group element of the joining path below level `h`. -/
  gap : FreeGroup R.X
  /-- For a direction at level `h`, the lower-level prefix of its image. -/
  P : R.X × Bool → List (R.X × Bool)
  /-- For a direction at level `h`, the first direction at that level in its image. -/
  D : R.X × Bool → R.X × Bool
  /-- The common value of `D` on the two directions. -/
  c : R.X × Bool
  ok : TurnOK R r h (A, gap, B)
  ne : B ≠ A
  down : ∀ x, ∀ i ∈ R.f x, r i.1 ≤ r x
  pd : ∀ d : R.X × Bool, r d.1 = h → ∃ l, dirWord R.f d = P d ++ D d :: l ∧
    (∀ i ∈ P d, r i.1 < h) ∧ r (D d).1 = h
  da : D A = c
  db : D B = c
  slide : wordHom R.f gap * FreeGroup.mk (P B) = FreeGroup.mk (P A)

namespace Fork

variable {R : Rep φ K} {r : R.X → ℕ} {h : ℕ} (Q : Fork R r h)

-- The direction is one of the two directions of the fork.
@[expose, nolint docBlame] public def selected (d : R.X × Bool) : Prop := d = Q.A ∨ d = Q.B

-- The direction lies in the level `h` and some iterate of `D` sends it to a direction of the fork.
@[expose, nolint docBlame] public def good (d : R.X × Bool) : Prop :=
  r d.1 = h ∧ ∃ n : ℕ, Q.selected ((Q.D^[n]) d)

-- Membership in the good directions is decidable.
public instance decGood (d : R.X × Bool) : Decidable (Q.good d) := Classical.propDecidable _

-- Membership in the two directions of the fork is decidable.
public instance decSelected (d : R.X × Bool) : Decidable (Q.selected d) := by
  unfold selected
  infer_instance

-- The first direction of the fork is good.
public theorem goodA : Q.good Q.A := ⟨Q.ok.1, 0, .inl rfl⟩

-- The second direction of the fork is good.
public theorem goodB : Q.good Q.B := ⟨Q.ok.2.1, 0, .inr rfl⟩

-- The good directions, with the two directions of the fork identified.
@[nolint docBlame]
public abbrev I := {d : R.X × Bool // Q.good d ∧ d ≠ Q.B}

-- The edges of the new graph.
@[nolint docBlame]
public abbrev Y := R.X ⊕ Q.I

-- The vertices of the new graph.
@[nolint docBlame]
public abbrev Z := R.V ⊕ Q.I

-- The index of the new edge at a good direction. Both directions of the fork and any direction
-- outside the good set use the index of `A`.
@[expose, nolint docBlame] public def key (d : R.X × Bool) : Q.I :=
  if hd : Q.good d ∧ d ≠ Q.B then ⟨d, hd⟩ else ⟨Q.A, Q.goodA, Q.ne.symm⟩

-- The path along which a direction slides.
@[expose, nolint docBlame] public def shift (d : R.X × Bool) : List (R.X × Bool) :=
  if d = Q.B then Q.gap.toWord else []

-- The new edge at a direction, as a signed letter.
@[expose, nolint docBlame] public def tok (d : R.X × Bool) : Q.Y × Bool := (.inr (Q.key d), true)

-- A direction of the old graph, as a signed letter of the new graph.
@[expose, nolint docBlame]
public def old (Q : Fork R r h) (d : R.X × Bool) : Q.Y × Bool := (.inl d.1, d.2)

-- Relabel the letters of a word by the old edges in the new graph, without inserting any of the new
-- edges.
@[expose, nolint docBlame] public def up (Q : Fork R r h) (l : List (R.X × Bool)) := l.map Q.old

-- The path from the old to the new start of a direction in the new graph.
@[expose, nolint docBlame] public def head (d : R.X × Bool) : List (Q.Y × Bool) :=
  if Q.good d then FreeGroup.invRev (Q.up (Q.shift d)) ++ [Q.tok d] else []

-- The path of an old edge in the new graph.
@[expose, nolint docBlame] public def θ (x : R.X) : List (Q.Y × Bool) :=
  Q.head (x, true) ++ [Q.old (x, true)] ++ FreeGroup.invRev (Q.head (x, false))

-- The path in the new graph that replaces a path of the old graph.
@[expose, nolint docBlame] public def code (l : List (R.X × Bool)) := l.flatMap (dirWord Q.θ)

-- The initial part of the image of a direction that the new edge takes over.
@[expose, nolint docBlame] public def trim (d : R.X × Bool) : List (Q.Y × Bool) :=
  if Q.good d then Q.code (Q.P d) ++ Q.head (Q.D d) ++
    (if Q.selected d then [Q.old Q.c] else []) else []

-- The words `U` are the images of the old edges in the new graph without the parts that the new
-- edges take over.
@[expose, nolint docBlame] public def Split (U : R.X → List (Q.Y × Bool)) : Prop :=
  ∀ x, Q.code (R.f x) = Q.trim (x, true) ++ U x ++ FreeGroup.invRev (Q.trim (x, false))

end Fork

end

end Improve

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal
