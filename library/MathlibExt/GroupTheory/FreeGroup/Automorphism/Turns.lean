/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.Automorphism.Substitution
public import MathlibExt.GroupTheory.FreeGroup.Automorphism.TrainTrack
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusLevels

/-!
# Turns and levels in a marked graph

We bound the number of edges at the largest Perron factor by a certificate using only left
weights and a filtration. It survives collapsing edges at low-valence vertices, which gives
a uniform size bound for the graph. We also track a pair of directions joined by a lower-level
path and show that positive-weight letters survive any reduction preserving weight. These are
the inputs to the folds in the triangular cover theorem for polynomially growing automorphisms.
-/

open FreeGroup renaming IsEdgePath → Walk

namespace MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal

-- A representative with at most `K` more edges than vertices.
@[nolint docBlame]
public structure Rep {G : Type} [Group G] (φ : MulAut G) (K : ℕ)
    extends FreeGroup.GraphRepresentative φ where
  size : Fintype.card X ≤ Fintype.card V + K

-- Substitution agrees with the automorphism on the marking up to conjugation.
public theorem Rep.map_mark {G : Type} [Group G] {φ : MulAut G} {K : ℕ} (R : Rep φ K) (g : G) :
    wordHom R.f (R.j g) = R.c * R.j (φ g) * R.c⁻¹ := R.equi g

-- Perron–Frobenius levels of the matrix of counts.
@[nolint docBlame]
public abbrev Levels {X : Type} [Fintype X] (B : X → X → ℕ) (r : X → ℕ) (p : ℕ → ℝ)
    (u w : X → ℝ) := (Matrix.of B).PerronFrobeniusLevels r p u w

-- A nonempty closed subset of a level with positive factor contains that entire level.
public theorem level_closed {X : Type} [Fintype X] {B : X → X → ℕ} {r p u w}
    (hc : Levels B r p u w) (x : X) (hx : 0 < p (r x)) (T : Set X) (hT : x ∈ T)
    (hstep : ∀ y ∈ T, ∀ z, r z = r x → B y z ≠ 0 → z ∈ T) (z : X) (hz : r z = r x) :
    z ∈ T := by
  let Y := {i // r i = r x}
  let A : Matrix Y Y ℝ :=
    ((Matrix.of B).map (Nat.cast : ℕ → ℝ)).submatrix Subtype.val Subtype.val
  let _ := A.toQuiver
  have hpath {y : Y} (q : Quiver.Path (⟨x, rfl⟩ : Y) y) : y.val ∈ T := by
    induction q with
    | nil => exact hT
    | @cons i j _ e ih =>
      have h : (0 : ℝ) < B i.val j.val := e.down
      exact hstep _ ih _ j.property (Nat.ne_of_gt (by exact_mod_cast h))
  obtain ⟨q, _⟩ := (hc.irr _ hx).connected ⟨x, rfl⟩ ⟨z, hz⟩
  exact hpath q

-- Levels that do not increase along nonzero matrix entries, with positive left weights. On each
-- diagonal block the weighted column sums are bounded by the corresponding weights times a common
-- `0 ≤ s < t`, except on levels containing at most `m` letters in total, where the bound uses `t`.
@[expose, nolint docBlame]
public def Cert {X : Type} [Fintype X] (B : X → X → ℕ) (t : ℝ) (m : ℕ) : Prop :=
  ∃ (r : X → ℕ) (u : X → ℝ) (s : ℝ) (S : Finset ℕ), 0 ≤ s ∧ s < t ∧ (∀ x, 0 < u x) ∧
    (∀ x y, B x y ≠ 0 → r y ≤ r x) ∧
    (∀ y, ∑ x with r x = r y, u x * B x y ≤ (if r y ∈ S then t else s) * u y) ∧
    (Finset.univ.filter fun x => r x ∈ S).card ≤ m

-- For `0 < t`, Perron–Frobenius levels with factors at most `t` yield a certificate counting the
-- letters in the levels of factor `t`.
public theorem cert_of_canon {X : Type} [Fintype X] {B : X → X → ℕ} {r p u w}
    (hc : Levels B r p u w) {t : ℝ} (h : ∀ x, p (r x) ≤ t) (ht : 0 < t) :
    Cert B t (Finset.univ.filter fun x => p (r x) = t).card := by
  classical
  obtain ⟨s, hs0, hst, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s < t ∧ ∀ x, p (r x) ≠ t → p (r x) ≤ s := by
    let V := (Finset.univ.filter fun x => p (r x) ≠ t).image fun x => p (r x)
    by_cases hV : V.Nonempty
    · refine ⟨V.max' hV, ?_, ?_, fun x hx =>
        V.le_max' _ (Finset.mem_image_of_mem _ (by simpa using hx))⟩
      · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (V.max'_mem hV)
        rw [← hx]; exact hc.nonneg _
      · obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp (V.max'_mem hV)
        rw [← hx']
        exact lt_of_le_of_ne (h x) (Finset.mem_filter.mp hx).2
    · refine ⟨0, le_rfl, ht, fun x hx =>
        absurd ⟨p (r x), Finset.mem_image_of_mem _ (by simpa using hx)⟩ hV⟩
  refine ⟨r, u, s, (Finset.univ.filter fun x => p (r x) = t).image r, hs0, hst, hc.upos, hc.le,
    fun y => ?_, ?_⟩
  · have hcol := hc.left y
    simp only [Matrix.of_apply] at hcol
    rw [hcol]
    split_ifs with hy
    · exact mul_le_mul_of_nonneg_right (h y) (hc.upos y).le
    · refine mul_le_mul_of_nonneg_right (hs y fun he => hy ?_) (hc.upos y).le
      exact Finset.mem_image_of_mem _ (by simpa using he)
  · refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hx ⊢
    obtain ⟨y, hy, hxy⟩ := hx
    rwa [← hxy]

private theorem level_le {X : Type} [Fintype X] {B : X → X → ℕ}
    {r' : X → ℕ} {u' : X → ℝ} (hu' : ∀ x, 0 < u' x) (hle : ∀ x y, B x y ≠ 0 → r' y ≤ r' x)
    {r p u w} (hc : Levels B r p u w) (x : X) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ y, r y = r x → r' y = r' x → ∑ z with r' z = r' y, u' z * B z y ≤ s * u' y) :
    p (r x) ≤ s := by
  classical
  rcases (hc.nonneg (r x)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hs
  have hsame : ∀ z, r z = r x → r' z = r' x := by
    have h1 : ∀ z, r z = r x → r' z ≤ r' x :=
      level_closed hc x hpos {z | r' z ≤ r' x} (le_refl (r' x)) fun y hy z _ hb =>
        (hle y z hb).trans hy
    intro z hz
    refine le_antisymm (h1 z hz) ?_
    exact level_closed hc z (by rwa [hz]) {y | r' y ≤ r' z} (le_refl (r' z))
      (fun y hy z' _ hb => (hle y z' hb).trans hy) x hz.symm
  let L := Finset.univ.filter fun z => r z = r x
  have hxL : x ∈ L := by simp [L]
  have hsum : 0 < ∑ z ∈ L, u' z * w z :=
    Finset.sum_pos (fun z _ => mul_pos (hu' z) (hc.wpos z)) ⟨x, hxL⟩
  have e1 : ∑ z ∈ L, ∑ y ∈ L, u' z * B z y * w y = p (r x) * ∑ z ∈ L, u' z * w z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : r z = r x := (Finset.mem_filter.mp hz).2
    have := hc.right z
    rw [hz'] at this
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show ∑ i ∈ L, (B z i : ℝ) * w i = p (r x) * w z from this]; ring
  have e2 : ∑ z ∈ L, ∑ y ∈ L, u' z * B z y * w y ≤ s * ∑ z ∈ L, u' z * w z := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have hy' : r y = r x := (Finset.mem_filter.mp hy).2
    rw [← Finset.sum_mul]
    have h1 : ∑ z ∈ L, u' z * (B z y : ℝ) ≤ s * u' y := by
      refine le_trans ?_ (h y hy' (hsame y hy'))
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
        (fun z _ _ => mul_nonneg (hu' z).le (Nat.cast_nonneg _))
      have hz' : r z = r x := (Finset.mem_filter.mp hz).2
      simp [hsame z hz', hsame y hy']
    calc _ ≤ s * u' y * w y := mul_le_mul_of_nonneg_right h1 (hc.wpos y).le
      _ = _ := by ring
  exact le_of_mul_le_mul_right (e1.symm.le.trans e2) hsum

-- A certificate for `t` and `m` bounds the Perron–Frobenius factors by `t`, and the number of
-- letters in the levels of factor `t` by `m`.
public theorem canon_of_cert {X : Type} [Fintype X] {B : X → X → ℕ} {t : ℝ} {m : ℕ}
    (h : Cert B t m) {r p u w} (hc : Levels B r p u w) :
    (∀ x, p (r x) ≤ t) ∧ (Finset.univ.filter fun x => p (r x) = t).card ≤ m := by
  classical
  obtain ⟨r', u', s, S, hs, hst, hu', hle, hcol, hcard⟩ := h
  refine ⟨fun x => level_le hu' hle hc x (hs.trans hst.le) fun y _ _ => (hcol y).trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (hu' y).le
    split_ifs; exacts [le_rfl, hst.le]
  · refine (Finset.card_le_card fun x hx => ?_).trans hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_contra hS
    have := level_le hu' hle hc x hs fun y _ hy => by
      have := hcol y
      rwa [ite_eq_right (by rwa [hy])] at this
    linarith

section Paths

variable {V X : Type} {ι τ : X → V}

-- The start and the word of an edge path determine its end.
public theorem walk_unique {u v w : V} {l : List (X × Bool)} (h : Walk ι τ u l v)
    (h' : Walk ι τ u l w) : v = w := by
  induction l generalizing u with
  | nil => exact h.symm.trans h'
  | cons a l ih => rcases a with ⟨x, _ | _⟩ <;> exact ih h.2 h'.2

private theorem walk_step {u v : V} {l l' : List (X × Bool)} (h : Walk ι τ u l v)
    (hs : FreeGroup.Red.Step l l') : Walk ι τ u l' v := by
  obtain ⟨L1, L2, x, b⟩ := hs
  rename_i L1 L2 x b
  obtain ⟨m, h1, h2⟩ := walk_split h
  refine walk_append h1 ?_
  cases b
  · obtain ⟨rfl, _, h3⟩ := h2; exact h3
  · obtain ⟨rfl, _, h3⟩ := h2; exact h3

-- Free reduction gives an edge path with the same ends.
public theorem walk_reduce [DecidableEq X] {u v : V} {l : List (X × Bool)}
    (h : Walk ι τ u l v) : Walk ι τ u (FreeGroup.reduce l) v := by
  have : FreeGroup.Red l (FreeGroup.reduce l) := FreeGroup.reduce.red
  generalize FreeGroup.reduce l = l' at this
  induction this with
  | refl => exact h
  | tail _ hs ih => exact walk_step ih hs

end Paths

section Collapse

-- Start of a signed letter read as an oriented edge.
@[expose, nolint docBlame]
public def lstart {V X : Type} (ι τ : X → V) (h : X × Bool) : V := if h.2 then ι h.1 else τ h.1

-- End of a signed letter read as an oriented edge.
@[expose, nolint docBlame]
public def lfinish {V X : Type} (ι τ : X → V) (h : X × Bool) : V := if h.2 then τ h.1 else ι h.1

private theorem walk_cons_iff {V X : Type} {ι τ : X → V} {a b : V} (h : X × Bool)
    (l : List (X × Bool)) :
    Walk ι τ a (h :: l) b ↔ a = lstart ι τ h ∧ Walk ι τ (lfinish ι τ h) l b := by
  rcases h with ⟨x, _ | _⟩ <;> rfl

-- Two homomorphisms that differ on each letter by the values of `A` at its ends differ on an edge
-- path by the values of `A` at its ends.
public theorem walk_telescope {V X H : Type} [Group H] {ι τ : X → V} (Φ Ψ : FreeGroup X →* H)
    (A : V → H)
    (hA : ∀ h, Φ (FreeGroup.mk [h]) =
      (A (lstart ι τ h))⁻¹ * Ψ (FreeGroup.mk [h]) * A (lfinish ι τ h))
    {a b : V} {l : List (X × Bool)} (hl : Walk ι τ a l b) :
    Φ (FreeGroup.mk l) = (A a)⁻¹ * Ψ (FreeGroup.mk l) * A b := by
  induction l generalizing a with
  | nil =>
    change a = b at hl
    subst hl
    simp [← FreeGroup.one_eq_mk]
  | cons h l ih =>
    rw [walk_cons_iff] at hl
    obtain ⟨rfl, hl⟩ := hl
    rw [show h :: l = [h] ++ l from rfl, ← FreeGroup.mul_mk, map_mul, map_mul, hA, ih hl]
    group

private theorem mk_pair_inv {X : Type} (x : X) (b : Bool) :
    FreeGroup.mk [(x, !b)] = (FreeGroup.mk [(x, b)])⁻¹ := by
  rw [FreeGroup.inv_mk]; simp [FreeGroup.invRev]

private theorem dirWord_not {X Y : Type} (g : X → List (Y × Bool)) (x : X) (b : Bool) :
    FreeGroup.mk (dirWord g (x, !b)) = (FreeGroup.mk (dirWord g (x, b)))⁻¹ := by
  rcases b with _ | _ <;> simp [dirWord, FreeGroup.inv_mk, FreeGroup.invRev_invRev]

-- The image of a letter.
public theorem wordHom_of {X Y : Type} (g : X → List (Y × Bool)) (x : X) :
    wordHom g (FreeGroup.of x) = FreeGroup.mk (g x) := by
  simp [wordHom]

/- Occurrences of a letter in a word. -/
private def cnt {Y : Type} [DecidableEq Y] (l : List (Y × Bool)) (k : Y) : ℕ :=
  (l.map Prod.fst).count k

private theorem cnt_nil {Y : Type} [DecidableEq Y] (k : Y) : cnt ([] : List (Y × Bool)) k = 0 :=
  rfl

private theorem cnt_append {Y : Type} [DecidableEq Y] (l l' : List (Y × Bool)) (k : Y) :
    cnt (l ++ l') k = cnt l k + cnt l' k := by
  simp [cnt, List.count_append]

variable {G : Type} [Group G] {φ : MulAut G} {K : ℕ}

-- The start of a direction.
@[nolint docBlame]
public abbrev dsrc (R : Rep φ K) (d : R.X × Bool) : R.V := lstart R.ι R.τ d

-- The image of a direction is an edge path between the images of its ends.
public theorem walk_dirWord (R : Rep φ K) (d : R.X × Bool) :
    Walk R.ι R.τ (R.F (dsrc R d)) (dirWord R.f d) (R.F (dsrc R (dflip d))) := by
  rcases d with ⟨x, _ | _⟩
  · simpa [dsrc, lstart, dflip, dirWord] using walk_rev (R.walk x)
  · simpa [dsrc, lstart, dflip, dirWord] using R.walk x

variable (R : Rep φ K) (e : R.X) (v : R.V)

/- Delete the letter `e`. -/
private def cut : R.X → List ({x : R.X // x ≠ e} × Bool) :=
  fun x => if hx : x = e then [] else [(⟨x, hx⟩, true)]

/- The other endpoint of `e`. -/
private def other : R.V := if R.ι e = v then R.τ e else R.ι e

/- The sign with which `e` runs from `other` to `v`. -/
private def sgn : Bool := decide (R.τ e = v)

/- Merge `v` into the other endpoint of `e`. -/
private def mv (hw : other R e v ≠ v) (a : R.V) : {a : R.V // a ≠ v} :=
  if h : a = v then ⟨other R e v, hw⟩ else ⟨a, h⟩

variable {R e v}
variable (hev : R.ι e = v ∨ R.τ e = v) (hloop : R.ι e ≠ R.τ e)

include hloop in
private theorem other_ne : other R e v ≠ v := by
  unfold other
  split_ifs with h
  · exact fun h' => hloop (h.trans h'.symm)
  · exact h

include hev hloop in
private theorem start_sgn : lstart R.ι R.τ (e, sgn R e v) = other R e v := by
  unfold lstart sgn other
  by_cases h : R.τ e = v
  · have : R.ι e ≠ v := fun h' => hloop (h'.trans h.symm)
    simp [h, this]
  · have : R.ι e = v := hev.resolve_right h
    simp [h, this]

include hev in
private theorem finish_sgn : lfinish R.ι R.τ (e, sgn R e v) = v := by
  unfold lfinish sgn
  by_cases h : R.τ e = v
  · simp [h]
  · simp [h, hev.resolve_right h]

include hev in
private theorem start_not : lstart R.ι R.τ (e, !sgn R e v) = v := by
  have := finish_sgn hev
  unfold lstart lfinish at *
  rcases hs : sgn R e v with _ | _ <;> simp_all

include hev hloop in
private theorem finish_not : lfinish R.ι R.τ (e, !sgn R e v) = other R e v := by
  have := start_sgn hev hloop
  unfold lstart lfinish at *
  rcases hs : sgn R e v with _ | _ <;> simp_all

private theorem mv_val (hw : other R e v ≠ v) (a : R.V) :
    (mv R e v hw a).val = if a = v then other R e v else a := by
  unfold mv; split_ifs <;> rfl

private theorem mv_of_ne (hw : other R e v ≠ v) {a : R.V} (h : a ≠ v) :
    mv R e v hw a = ⟨a, h⟩ := by simp [mv, h]

include hev hloop in
private theorem mv_ends (hw : other R e v ≠ v) : mv R e v hw (R.ι e) = mv R e v hw (R.τ e) := by
  apply Subtype.ext
  rw [mv_val, mv_val]
  unfold other
  rcases hev with h | h
  · have : R.τ e ≠ v := fun h' => hloop (h.trans h'.symm)
    simp [h, this]
  · have : R.ι e ≠ v := fun h' => hloop (h'.trans h.symm)
    simp [h, this]

variable (hw : other R e v ≠ v)

include hev hloop in
private theorem cut_walk {a b : R.V} {l : List (R.X × Bool)} (h : Walk R.ι R.τ a l b) :
    Walk (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.ι x.1))
      (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.τ x.1))
      (mv R e v hw a) (l.flatMap (dirWord (cut R e))) (mv R e v hw b) := by
  apply walk_map _ h
  intro x
  by_cases hx : x = e
  · subst hx
    simp only [cut, dite_true]
    exact mv_ends hev hloop hw
  · simp only [cut, hx, dite_false]
    exact ⟨rfl, rfl⟩

variable (R e v) in
/- The image of `e` with `e` deleted. -/
private def imgE : List ({x : R.X // x ≠ e} × Bool) :=
  (dirWord R.f (e, sgn R e v)).flatMap (dirWord (cut R e))

variable (R e v) in
/- The image of an edge after collapsing `e`. -/
private def newF (x : {x : R.X // x ≠ e}) : List ({x : R.X // x ≠ e} × Bool) :=
  (if R.ι x.1 = v then imgE R e v else []) ++ (R.f x.1).flatMap (dirWord (cut R e)) ++
    (if R.τ x.1 = v then FreeGroup.invRev (imgE R e v) else [])

variable (R e v) in
/- The path of an edge before collapsing `e`. -/
private def liftW (x : {x : R.X // x ≠ e}) : List (R.X × Bool) :=
  (if R.ι x.1 = v then [(e, sgn R e v)] else []) ++ [(x.1, true)] ++
    (if R.τ x.1 = v then [(e, !sgn R e v)] else [])

include hev hloop in
private theorem imgE_walk :
    Walk (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.ι x.1))
      (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.τ x.1))
      (mv R e v hw (R.F (other R e v))) (imgE R e v) (mv R e v hw (R.F v)) := by
  have h := cut_walk hev hloop hw (walk_dirWord R (e, sgn R e v))
  rwa [dsrc, dsrc, start_sgn hev hloop, dflip, start_not hev] at h

include hev hloop in
private theorem newF_walk (x : {x : R.X // x ≠ e}) :
    Walk (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.ι x.1))
      (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.τ x.1))
      (mv R e v hw (R.F (mv R e v hw (R.ι x.1)).1)) (newF R e v x)
      (mv R e v hw (R.F (mv R e v hw (R.τ x.1)).1)) := by
  have hE := imgE_walk hev hloop hw
  have hm := cut_walk hev hloop hw (R.walk x.1)
  rw [mv_val, mv_val]
  refine walk_append (walk_append ?_ hm) ?_
  · split_ifs with h
    · rw [h]; exact hE
    · exact rfl
  · split_ifs with h
    · rw [h]; exact walk_rev hE
    · exact rfl

include hev hloop in
private theorem liftW_walk (x : {x : R.X // x ≠ e}) :
    Walk R.ι R.τ (mv R e v hw (R.ι x.1)).1 (liftW R e v x) (mv R e v hw (R.τ x.1)).1 := by
  rw [mv_val, mv_val]
  unfold liftW
  refine walk_append (walk_append ?_ (show Walk R.ι R.τ (R.ι x.1) [(x.1, true)] (R.τ x.1) from
    ⟨rfl, rfl⟩)) ?_
  · split_ifs with h
    · rw [walk_cons_iff, start_sgn hev hloop, finish_sgn hev, h]; exact ⟨rfl, rfl⟩
    · exact rfl
  · split_ifs with h
    · rw [walk_cons_iff, start_not hev, finish_not hev hloop, h]; exact ⟨rfl, rfl⟩
    · exact rfl

omit hev hloop hw in
private theorem cut_single (h : R.X × Bool) :
    wordHom (cut R e) (FreeGroup.mk [h]) =
      if hx : h.1 = e then 1 else FreeGroup.mk [(⟨h.1, hx⟩, h.2)] := by
  rw [← dirWord_mk]
  rcases h with ⟨x, b⟩
  by_cases hx : x = e
  · subst hx
    rcases b with _ | _ <;> simp [dirWord, cut, FreeGroup.invRev, ← FreeGroup.one_eq_mk]
  · rcases b with _ | _ <;> simp [dirWord, cut, hx, FreeGroup.invRev]

omit hev hloop hw in
private theorem liftW_letter (x : {x : R.X // x ≠ e}) :
    wordHom (liftW R e v) (FreeGroup.of x) =
      (if R.ι x.1 = v then FreeGroup.mk [(e, !sgn R e v)] else 1)⁻¹ * FreeGroup.of x.1 *
        (if R.τ x.1 = v then FreeGroup.mk [(e, !sgn R e v)] else 1) := by
  rw [wordHom, FreeGroup.lift_apply_of, liftW, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have h1 : (FreeGroup.mk [(e, sgn R e v)] : FreeGroup R.X) =
      (FreeGroup.mk [(e, !sgn R e v)])⁻¹ := by
    rw [mk_pair_inv, inv_inv]
  split_ifs <;> simp [h1, FreeGroup.mk_eq_of, ← FreeGroup.one_eq_mk]

include hev hloop hw in
/- Lifting after deleting `e` changes a path only at its ends. -/
private theorem lift_cut {a b : R.V} {l : List (R.X × Bool)} (h : Walk R.ι R.τ a l b) :
    wordHom (liftW R e v) (wordHom (cut R e) (FreeGroup.mk l)) =
      (if a = v then FreeGroup.mk [(e, !sgn R e v)] else 1)⁻¹ * FreeGroup.mk l *
        (if b = v then FreeGroup.mk [(e, !sgn R e v)] else 1) := by
  refine walk_telescope ((wordHom (liftW R e v)).comp (wordHom (cut R e))) (MonoidHom.id _)
    (fun c => if c = v then FreeGroup.mk [(e, !sgn R e v)] else 1) ?_ h
  intro ⟨x, b⟩
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, cut_single]
  by_cases hx : x = e
  · have hx' : e = x := hx.symm
    subst hx'
    simp only [dite_true, map_one]
    rcases Bool.eq_or_eq_not b (sgn R e v) with hb | hb
    · subst hb
      rw [start_sgn hev hloop, finish_sgn hev, ite_eq_right hw, ite_eq_left rfl, mk_pair_inv]
      group
    · rw [hb, start_not hev, finish_not hev hloop, ite_eq_left rfl, ite_eq_right hw]
      group
  · simp only [hx, dite_false]
    rcases b with _ | _
    · rw [FreeGroup.mk_eq_inv_of, map_inv, liftW_letter, FreeGroup.mk_eq_inv_of]
      simp only [lstart, lfinish, Bool.false_eq_true, ite_false]
      group
    · have hl := liftW_letter (R := R) (e := e) (v := v) ⟨x, hx⟩
      simpa [lstart, lfinish, FreeGroup.mk_eq_of] using hl

omit hev hloop hw in
private theorem newF_letter (x : {x : R.X // x ≠ e}) :
    wordHom (newF R e v) (FreeGroup.of x) =
      (if R.ι x.1 = v then (FreeGroup.mk (imgE R e v))⁻¹ else 1)⁻¹ *
        wordHom (cut R e) (FreeGroup.mk (R.f x.1)) *
        (if R.τ x.1 = v then (FreeGroup.mk (imgE R e v))⁻¹ else 1) := by
  rw [wordHom, FreeGroup.lift_apply_of, newF, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
    ← wordHom_mk]
  split_ifs <;> simp [← FreeGroup.inv_mk, ← FreeGroup.one_eq_mk]

include hev hloop hw in
/- Substituting after deleting `e` agrees with deleting after substituting, up to the ends. -/
private theorem subst_cut {a b : R.V} {l : List (R.X × Bool)} (h : Walk R.ι R.τ a l b) :
    wordHom (newF R e v) (wordHom (cut R e) (FreeGroup.mk l)) =
      (if a = v then (FreeGroup.mk (imgE R e v))⁻¹ else 1)⁻¹ *
        wordHom (cut R e) (wordHom R.f (FreeGroup.mk l)) *
        (if b = v then (FreeGroup.mk (imgE R e v))⁻¹ else 1) := by
  refine walk_telescope ((wordHom (newF R e v)).comp (wordHom (cut R e)))
    ((wordHom (cut R e)).comp (wordHom R.f))
    (fun c => if c = v then (FreeGroup.mk (imgE R e v))⁻¹ else 1) ?_ h
  have hE : wordHom (cut R e) (FreeGroup.mk (dirWord R.f (e, sgn R e v))) =
      FreeGroup.mk (imgE R e v) := by
    rw [← wordHom_mk]; rfl
  intro ⟨x, b⟩
  simp only [MonoidHom.comp_apply, cut_single]
  by_cases hx : x = e
  · have hx' : e = x := hx.symm
    subst hx'
    simp only [dite_true, map_one]
    rw [← dirWord_mk]
    rcases Bool.eq_or_eq_not b (sgn R e v) with hb | hb
    · subst hb
      rw [start_sgn hev hloop, finish_sgn hev, hE]
      simp only [hw, ↓reduceIte, inv_one, one_mul, mul_inv_cancel]
    · rw [hb, start_not hev, finish_not hev hloop, dirWord_not, map_inv, hE]
      simp only [hw, ↓reduceIte, inv_inv, mul_one, mul_inv_cancel]
  · simp only [hx, dite_false]
    rcases b with _ | _
    · rw [FreeGroup.mk_eq_inv_of, map_inv, newF_letter, FreeGroup.mk_eq_inv_of, map_inv, map_inv,
        wordHom_of]
      simp only [lstart, lfinish, Bool.false_eq_true, ite_false]
      group
    · have hl := newF_letter (R := R) (e := e) (v := v) ⟨x, hx⟩
      have hf := wordHom_of R.f x
      simpa [lstart, lfinish, FreeGroup.mk_eq_of, hf] using hl

omit hev hloop hw in
private theorem cut_lift (y : FreeGroup {x : R.X // x ≠ e}) :
    wordHom (cut R e) (wordHom (liftW R e v) y) = y := by
  have h : (wordHom (cut R e)).comp (wordHom (liftW R e v)) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, wordHom_of, ← wordHom_mk, MonoidHom.id_apply]
    unfold liftW
    have hx : x.1 ≠ e := x.2
    split_ifs <;> simp [dirWord, cut, hx, FreeGroup.invRev, FreeGroup.mk_eq_of]
  exact DFunLike.congr_fun h y

variable (hvo : v ≠ R.o)

include hev hloop hw hvo in
private theorem cut_inj : Function.Injective ((wordHom (cut R e)).comp R.j) := by
  have key : ∀ g, wordHom (liftW R e v) (((wordHom (cut R e)).comp R.j) g) = R.j g := by
    intro g
    have h := lift_cut hev hloop hw (R.based g)
    rw [FreeGroup.mk_toWord] at h
    rw [MonoidHom.comp_apply, h]
    simp [Ne.symm hvo]
  intro g g' hgg
  apply R.inj
  rw [← key g, ← key g', hgg]

include hev hloop hvo in
private theorem cut_based (g : G) :
    Walk (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.ι x.1))
      (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.τ x.1))
      ⟨R.o, Ne.symm hvo⟩ (((wordHom (cut R e)).comp R.j) g).toWord ⟨R.o, Ne.symm hvo⟩ := by
  have h := walk_reduce (cut_walk hev hloop hw (R.based g))
  rw [mv_of_ne hw (Ne.symm hvo)] at h
  have he : R.j g = FreeGroup.mk (R.j g).toWord := FreeGroup.mk_toWord.symm
  rw [MonoidHom.comp_apply, he, ← wordHom_mk, FreeGroup.toWord_mk]
  exact h

include hev hloop hw hvo in
private theorem cut_equi (g : G) :
    wordHom (newF R e v) (((wordHom (cut R e)).comp R.j) g) =
      wordHom (cut R e) R.c * ((wordHom (cut R e)).comp R.j) (φ g) *
        (wordHom (cut R e) R.c)⁻¹ := by
  have h := subst_cut hev hloop hw (R.based g)
  rw [FreeGroup.mk_toWord] at h
  simp only [Ne.symm hvo, ↓reduceIte, inv_one, one_mul, mul_one] at h
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
  change wordHom (newF R e v) _ = _
  rw [h]
  rw [R.map_mark, map_mul, map_mul, map_inv]

include hev hloop hvo in
private theorem cut_conn (a : {a : R.V // a ≠ v}) :
    ∃ p, Walk (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.ι x.1))
      (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.τ x.1)) ⟨R.o, Ne.symm hvo⟩ p a := by
  obtain ⟨p, hp⟩ := R.conn a.1
  have h := cut_walk hev hloop hw hp
  rw [mv_of_ne hw (Ne.symm hvo), mv_of_ne hw a.2] at h
  exact ⟨_, h⟩

include hev hloop in
private theorem cut_surj (p : List ({x : R.X // x ≠ e} × Bool))
    (hp : Walk (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.ι x.1))
      (fun x : {x : R.X // x ≠ e} => mv R e v hw (R.τ x.1)) ⟨R.o, Ne.symm hvo⟩ p
      ⟨R.o, Ne.symm hvo⟩) :
    ∃ g, ((wordHom (cut R e)).comp R.j) g = FreeGroup.mk p := by
  have hl := walk_map (π := Subtype.val) (g := liftW R e v) (fun x => liftW_walk hev hloop hw x) hp
  obtain ⟨g, hg⟩ := R.surj _ hl
  refine ⟨g, ?_⟩
  rw [MonoidHom.comp_apply, hg, wordHom_mk, cut_lift]

omit hev hloop hw in
private theorem cut_size :
    Fintype.card {x : R.X // x ≠ e} ≤ Fintype.card {a : R.V // a ≠ v} + K := by
  have h1 : Fintype.card {x : R.X // x ≠ e} = Fintype.card R.X - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h2 : Fintype.card {a : R.V // a ≠ v} = Fintype.card R.V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h3 := R.size
  have h4 : 0 < Fintype.card R.V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

include hev hloop hvo in
/- Collapse the edge `e` onto its endpoint other than `v`. -/
private def collapse : Rep φ K where
  V := {a : R.V // a ≠ v}
  X := {x : R.X // x ≠ e}
  finV := inferInstance
  decV := inferInstance
  finX := inferInstance
  decX := inferInstance
  ι x := mv R e v (other_ne (v := v) hloop) (R.ι x.1)
  τ x := mv R e v (other_ne (v := v) hloop) (R.τ x.1)
  f := newF R e v
  F a := mv R e v (other_ne (v := v) hloop) (R.F a.1)
  walk x := newF_walk hev hloop _ x
  j := (wordHom (cut R e)).comp R.j
  inj := cut_inj hev hloop (other_ne (v := v) hloop) hvo
  o := ⟨R.o, Ne.symm hvo⟩
  based := cut_based hev hloop _ hvo
  c := wordHom (cut R e) R.c
  equi := cut_equi hev hloop (other_ne (v := v) hloop) hvo
  conn := cut_conn hev hloop _ hvo
  surj := cut_surj hev hloop _ hvo
  size := cut_size

omit hev hloop hvo hw in
private theorem count_cut (l : List (R.X × Bool)) (k : {x : R.X // x ≠ e}) :
    cnt (l.flatMap (dirWord (cut R e))) k = cnt l k.1 := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    rw [List.flatMap_cons, cnt_append, ih, show h :: l = [h] ++ l from rfl, cnt_append]
    congr 1
    have hk : k.1 ≠ e := k.2
    rcases h with ⟨x, b⟩
    by_cases hx : x = e
    · have hx' : e = x := hx.symm
      subst hx'
      have h1 : dirWord (cut R e) (e, b) = [] := by
        rcases b with _ | _ <;> simp [dirWord, cut, FreeGroup.invRev]
      rw [h1]
      simp only [cnt, List.map_nil, List.count_nil, List.map_cons, List.count_cons,
        beq_iff_eq, Ne.symm hk, ite_false]
    · have h1 : dirWord (cut R e) (x, b) = [(⟨x, hx⟩, b)] := by
        rcases b with _ | _ <;> simp [dirWord, cut, hx, FreeGroup.invRev]
      rw [h1]
      simp only [cnt, List.map_nil, List.count_nil, List.map_cons, List.count_cons, beq_iff_eq]
      by_cases hxk : x = k.1
      · have hk' : (⟨x, hx⟩ : {x : R.X // x ≠ e}) = k := Subtype.ext hxk
        rw [ite_eq_left hk', ite_eq_left hxk]
      · have hk' : (⟨x, hx⟩ : {x : R.X // x ≠ e}) ≠ k := fun h' => hxk (congrArg Subtype.val h')
        rw [ite_eq_right hk', ite_eq_right hxk]

private theorem count_invRev {X : Type} [DecidableEq X] (l : List (X × Bool)) (k : X) :
    cnt (FreeGroup.invRev l) k = cnt l k := by
  simp [cnt, FreeGroup.invRev, List.map_reverse, List.map_map, Function.comp_def]

omit hev hloop hvo hw in
private theorem count_imgE (k : {x : R.X // x ≠ e}) :
    cnt (imgE R e v) k = incidence R.f e k.1 := by
  rw [imgE, count_cut]
  unfold dirWord
  split_ifs
  · rfl
  · exact count_invRev _ _

omit hev hloop hvo hw in
private theorem incidence_newF (x k : {x : R.X // x ≠ e}) :
    incidence (newF R e v) x k = incidence R.f x.1 k.1 +
      ((if R.ι x.1 = v then 1 else 0) + (if R.τ x.1 = v then 1 else 0)) * incidence R.f e k.1 := by
  change cnt (newF R e v x) k = _
  rw [newF, cnt_append, cnt_append, count_cut]
  change _ = cnt (R.f x.1) k.1 + _
  split_ifs <;> simp only [count_imgE, count_invRev, cnt_nil] <;> ring

omit hev hloop hvo hw in
private theorem cert_cut {X : Type} [Fintype X] [DecidableEq X] {B : X → X → ℕ} {t : ℝ} {m : ℕ}
    (e : X) (B' : {x // x ≠ e} → {x // x ≠ e} → ℕ) (μ : {x // x ≠ e} → ℕ)
    (hB : ∀ x k, B' x k = B x.1 k.1 + μ x * B e k.1)
    {r : X → ℕ} {u : X → ℝ} {s : ℝ} {S : Finset ℕ} (hs : 0 ≤ s) (hst : s < t) (hu : ∀ x, 0 < u x)
    (hle : ∀ x y, B x y ≠ 0 → r y ≤ r x)
    (hcol : ∀ y, ∑ x with r x = r y, u x * B x y ≤ (if r y ∈ S then t else s) * u y)
    (hS : (Finset.univ.filter fun x => r x ∈ S).card ≤ m)
    (h1 : ∀ x, μ x ≠ 0 → r e ≤ r x.1)
    (h2 : ∑ x : {x // x ≠ e}, (if r x.1 = r e then u x.1 * μ x else 0) ≤ u e) :
    Cert B' t m := by
  refine ⟨fun x => r x.1, fun x => u x.1, s, S, hs, hst, fun x => hu x.1, ?_, ?_, ?_⟩
  · intro x k hxk
    rw [hB] at hxk
    by_cases h : B x.1 k.1 = 0
    · rw [h, zero_add] at hxk
      have hμ : μ x ≠ 0 := fun h' => hxk (by rw [h', zero_mul])
      have he : B e k.1 ≠ 0 := fun h' => hxk (by rw [h', mul_zero])
      exact (hle e k.1 he).trans (h1 x hμ)
    · exact hle x.1 k.1 h
  · intro k
    have hsub : ∀ F : X → ℝ, ∑ x : {x // x ≠ e}, F x.1 = ∑ x, F x - F e := by
      intro F
      rw [Fintype.sum_eq_add_sum_subtype_ne F e, add_sub_cancel_left]
    have hmain := hcol k.1
    rw [Finset.sum_filter] at hmain ⊢
    simp only [hB, Nat.cast_add, Nat.cast_mul]
    have hsplit : ∑ x : {x // x ≠ e}, (if r x.1 = r k.1 then
        u x.1 * ((B x.1 k.1 : ℝ) + (μ x : ℝ) * (B e k.1 : ℝ)) else 0) =
        ∑ x : {x // x ≠ e}, (if r x.1 = r k.1 then u x.1 * (B x.1 k.1 : ℝ) else 0) +
        ∑ x : {x // x ≠ e}, (if r x.1 = r k.1 then u x.1 * ((μ x : ℝ) * (B e k.1 : ℝ)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    have hA := hsub (fun x => if r x = r k.1 then u x * (B x k.1 : ℝ) else 0)
    have hBnd : ∑ x : {x // x ≠ e}, (if r x.1 = r k.1 then u x.1 * ((μ x : ℝ) * (B e k.1 : ℝ))
        else 0) ≤ (if r e = r k.1 then u e * (B e k.1 : ℝ) else 0) := by
      by_cases hBe : B e k.1 = 0
      · simp [hBe]
      have hrk : r k.1 ≤ r e := hle e k.1 hBe
      by_cases hre : r e = r k.1
      · rw [ite_eq_left hre]
        have he : ∑ x : {x // x ≠ e}, (if r x.1 = r k.1 then u x.1 * ((μ x : ℝ) * (B e k.1 : ℝ))
            else 0) = (∑ x : {x // x ≠ e}, (if r x.1 = r e then u x.1 * μ x else 0)) *
              (B e k.1 : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hre]
          split_ifs <;> ring
        rw [he]
        exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      · rw [ite_eq_right hre]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro x _
        split_ifs with hx
        · have hμ : μ x = 0 := by
            by_contra hμ
            have := h1 x hμ
            omega
          simp [hμ]
        · rfl
    rw [hsplit]
    calc _ ≤ (∑ x, (if r x = r k.1 then u x * (B x k.1 : ℝ) else 0) -
          (if r e = r k.1 then u e * (B e k.1 : ℝ) else 0)) +
          (if r e = r k.1 then u e * (B e k.1 : ℝ) else 0) := by
            rw [hA]
            exact add_le_add le_rfl hBnd
      _ = ∑ x, (if r x = r k.1 then u x * (B x k.1 : ℝ) else 0) := by ring
      _ ≤ _ := hmain
  · refine le_trans ?_ hS
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact hx
    · intro x _ y _ h
      exact Subtype.ext h

end Collapse

section Normalize

variable {G : Type} [Group G] {φ : MulAut G} {K : ℕ}

/- The number of ends of the edge `x` at the vertex `v`. -/
private def mult (R : Rep φ K) (v : R.V) (x : R.X) : ℕ :=
  (if R.ι x = v then 1 else 0) + (if R.τ x = v then 1 else 0)

private theorem sum_mult (R : Rep φ K) : ∑ v, ∑ x, mult R v x = 2 * Fintype.card R.X := by
  rw [Finset.sum_comm]
  simp [mult, Finset.sum_add_distrib, Finset.sum_ite_eq]
  ring

private theorem low_vertex (R : Rep φ K) (hX : 3 * (K + 1) < Fintype.card R.X) :
    ∃ v, v ≠ R.o ∧ ∑ x, mult R v x ≤ 2 := by
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  have h1 : ∑ v : R.V, (if v = R.o then 0 else 3) ≤ ∑ v, ∑ x, mult R v x := by
    apply Finset.sum_le_sum
    intro v _
    split_ifs with h
    · exact Nat.zero_le _
    · exact hno v h
  have h2 : ∑ v : R.V, (if v = R.o then 0 else 3) + 3 = 3 * Fintype.card R.V := by
    have : ∑ v : R.V, (if v = R.o then 0 else 3) + ∑ v : R.V, (if v = R.o then 3 else 0) =
        ∑ v : R.V, 3 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
    rw [Finset.sum_ite_eq' Finset.univ R.o (fun _ => 3), ite_eq_left (Finset.mem_univ _)] at this
    rw [this]
    simp [mul_comm]
  rw [sum_mult] at h1
  have h3 := R.size
  omega

private theorem walk_nonloop {V X : Type} {ι τ : X → V} {a b : V} {l : List (X × Bool)}
    (h : Walk ι τ a l b) (hab : a ≠ b) : ∃ x, (ι x = b ∨ τ x = b) ∧ ι x ≠ τ x := by
  induction l generalizing a with
  | nil => exact absurd h hab
  | cons h' l ih =>
    rw [walk_cons_iff] at h
    obtain ⟨rfl, h⟩ := h
    by_cases hb : lfinish ι τ h' = b
    · refine ⟨h'.1, ?_, ?_⟩
      · rcases h' with ⟨x, _ | _⟩ <;> simp_all [lfinish]
      · rcases h' with ⟨x, _ | _⟩
        · simp only [lstart, lfinish, Bool.false_eq_true, ite_false] at hab hb ⊢
          exact fun h'' => hab (h''.symm.trans hb)
        · simp only [lstart, lfinish, ite_true] at hab hb ⊢
          exact fun h'' => hab (h''.trans hb)
    · exact ih h hb

private theorem nonloop_at (R : Rep φ K) {v : R.V} (hvo : v ≠ R.o) :
    ∃ x, (R.ι x = v ∨ R.τ x = v) ∧ R.ι x ≠ R.τ x := by
  obtain ⟨p, hp⟩ := R.conn v
  exact walk_nonloop hp (Ne.symm hvo)

private theorem collapse_step (R : Rep φ K) {t : ℝ} {m : ℕ} (h : Cert (incidence R.f) t m)
    (hX : 3 * (K + 1) < Fintype.card R.X) :
    ∃ R' : Rep φ K, Fintype.card R'.X < Fintype.card R.X ∧ Cert (incidence R'.f) t m := by
  obtain ⟨r, u, s, S, hs, hst, hu, hle, hcol, hS⟩ := h
  obtain ⟨v, hvo, hval⟩ := low_vertex R hX
  obtain ⟨x0, hx0, hx0l⟩ := nonloop_at R hvo
  let T := Finset.univ.filter fun x => mult R v x ≠ 0
  have hmx0 : mult R v x0 = 1 := by
    unfold mult
    rcases hx0 with h | h
    · have : R.τ x0 ≠ v := fun h' => hx0l (h.trans h'.symm)
      simp [h, this]
    · have : R.ι x0 ≠ v := fun h' => hx0l (h'.trans h.symm)
      simp [h, this]
  have hx0T : x0 ∈ T := by simp [T, hmx0]
  obtain ⟨e0, he0T, he0⟩ := T.exists_min_image r ⟨x0, hx0T⟩
  let T' := T.filter fun x => r x = r e0
  obtain ⟨e, heT', he⟩ := T'.exists_max_image u ⟨e0, by simp [T', he0T]⟩
  simp only [T', T, Finset.mem_filter, Finset.mem_univ, true_and] at heT' he
  obtain ⟨hme, hre⟩ := heT'
  have hev : R.ι e = v ∨ R.τ e = v := by
    by_contra hc
    push Not at hc
    exact hme (by simp [mult, hc.1, hc.2])
  have hsum := Fintype.sum_eq_add_sum_subtype_ne (mult R v) e
  have hme1 : mult R v e = 1 := by
    by_cases hex : e = x0
    · rw [hex]; exact hmx0
    · have h2 := Fintype.sum_eq_add_sum_subtype_ne (mult R v) x0
      have h3 : mult R v e ≤ ∑ x : {x // x ≠ x0}, mult R v x.1 :=
        Finset.single_le_sum (f := fun x : {x // x ≠ x0} => mult R v x.1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨e, hex⟩ : {x // x ≠ x0}))
      have h4 : mult R v e ≤ 2 := by unfold mult; split_ifs <;> omega
      omega
  have hloop : R.ι e ≠ R.τ e := by
    intro hl
    unfold mult at hme1
    rcases hev with h | h
    · rw [← hl] at hme1; simp [h] at hme1
    · rw [hl] at hme1; simp [h] at hme1
  refine ⟨collapse hev hloop hvo, ?_, ?_⟩
  · change Fintype.card {x : R.X // x ≠ e} < _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  · refine cert_cut e _ (fun x => mult R v x.1) (fun x k => incidence_newF x k) hs hst hu hle
      hcol hS ?_ ?_
    · intro x hx
      rw [hre]
      exact he0 x.1 (by simpa [T] using hx)
    · have hrest : ∑ x : {x // x ≠ e}, mult R v x.1 ≤ 1 := by omega
      calc ∑ x : {x // x ≠ e}, (if r x.1 = r e then u x.1 * (mult R v x.1 : ℝ) else 0)
          ≤ ∑ x : {x // x ≠ e}, u e * (mult R v x.1 : ℝ) := by
            apply Finset.sum_le_sum
            intro x _
            split_ifs with hx
            · by_cases hm : mult R v x.1 = 0
              · simp [hm]
              · exact mul_le_mul_of_nonneg_right (he x.1 ⟨hm, hx.trans hre⟩)
                  (Nat.cast_nonneg _)
            · exact mul_nonneg (hu e).le (Nat.cast_nonneg _)
        _ = u e * ((∑ x : {x // x ≠ e}, mult R v x.1 : ℕ) : ℝ) := by
            push_cast; rw [Finset.mul_sum]
        _ ≤ u e * 1 := by
            apply mul_le_mul_of_nonneg_left _ (hu e).le
            exact_mod_cast hrest
        _ = u e := mul_one _

end Normalize

section Turns

variable {X : Type} [DecidableEq X] {w : X → ℝ}

omit [DecidableEq X] in
-- Split a word of positive weight at its first positive letter, assuming nonnegative letter
-- weights.
public theorem first_letter (hw : ∀ x, 0 ≤ w x) {l : List (X × Bool)} (h : 0 < wt w l) :
    ∃ P c T, l = P ++ c :: T ∧ (∀ a ∈ P, w a.1 = 0) ∧ 0 < w c.1 := by
  induction l with
  | nil => simp [wt] at h
  | cons a l ih =>
    rcases (hw a.1).eq_or_lt with h0 | h0
    · rw [wt_cons, ← h0, zero_add] at h
      obtain ⟨P, c, T, rfl, hP, hc⟩ := ih h
      exact ⟨a :: P, c, T, rfl, by simpa [h0.symm] using hP, hc⟩
    · exact ⟨[], a, l, rfl, by simp, h0⟩

private theorem mem_reduce {l : List (X × Bool)} {a : X × Bool} (h : a ∈ FreeGroup.reduce l) :
    a ∈ l := (FreeGroup.Red.sublist FreeGroup.reduce.red).mem h

end Turns

section Survival

variable {Y : Type} [DecidableEq Y] {w : Y → ℝ}

omit [DecidableEq Y] in
private theorem red_mk {A A' : List (Y × Bool)} (h : FreeGroup.Red A A') :
    FreeGroup.mk A = FreeGroup.mk A' := by
  exact FreeGroup.Red.exact.mpr ⟨_, h, .refl⟩

omit [DecidableEq Y] in
/- A reduction step deletes a pair of mutually inverse letters. -/
private theorem step_wt {a b : List (Y × Bool)} (h : FreeGroup.Red.Step a b) :
    ∃ L₁ L₂ x β, a = L₁ ++ (x, β) :: (x, !β) :: L₂ ∧ b = L₁ ++ L₂ ∧
      wt w a = wt w b + 2 * w x := by
  obtain ⟨⟩ := h
  rename_i L₁ L₂ x β
  refine ⟨L₁, L₂, x, β, rfl, rfl, ?_⟩
  simp only [wt_append, wt_cons]
  ring

omit [DecidableEq Y] in
private theorem step_single {a b : List (Y × Bool)} {x : Y}
    {β : Bool} {L₁ L₂ : List (Y × Bool)} (ha : a = L₁ ++ (x, β) :: (x, !β) :: L₂)
    (hb : b = L₁ ++ L₂) {A B : List (Y × Bool)} {p : Y × Bool}
    (he : a = A ++ p :: B) (hp : x ≠ p.1) :
    ∃ A' B', b = A' ++ p :: B' ∧ FreeGroup.Red A A' ∧ FreeGroup.Red B B' := by
  have hp' : ∀ γ, (x, γ) ≠ p := fun γ e => hp (by rw [← e])
  subst hb
  rw [ha] at he
  rcases List.append_eq_append_iff.mp he with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · rcases a' with _ | ⟨c, _ | ⟨c₂, a₂⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h2
      exact absurd h2.1 (hp' _)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      exact absurd h2.2.1 (hp' _)
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact ⟨L₁ ++ a₂, B, by simp, .single (FreeGroup.Red.Step.not), .refl⟩
  · rcases c' with _ | ⟨c, c₁⟩
    · simp only [List.nil_append, List.cons.injEq] at h2
      exact absurd h2.1.symm (hp' _)
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨A, c₁ ++ L₂, by simp, .refl, .single (FreeGroup.Red.Step.not)⟩

omit [DecidableEq Y] in
/- If the total weight is preserved, reduction splits at each positive letter. -/
private theorem survive_red (hw : ∀ y, 0 ≤ w y) {l l' A B : List (Y × Bool)} {a : Y × Bool}
    (he : l = A ++ a :: B) (ha : 0 < w a.1) (hr : FreeGroup.Red l l')
    (hwt : wt w l' = wt w l) :
    ∃ A' B', l' = A' ++ a :: B' ∧ FreeGroup.Red A A' ∧ FreeGroup.Red B B' := by
  induction hr with
  | refl => exact ⟨A, B, he, .refl, .refl⟩
  | @tail c d hcd hstep ih =>
    obtain ⟨L₁, L₂, x, β, hc, hd, hw'⟩ := step_wt (w := w) hstep
    have hle := wt_sublist hw (FreeGroup.Red.sublist hcd)
    have hc' : wt w c = wt w l := by linarith [hw x]
    have hx : w x = 0 := by linarith
    obtain ⟨A₁, B₁, hc₁, h1, h2⟩ := ih hc'
    obtain ⟨A₂, B₂, hd₂, h4, h5⟩ := step_single hc hd hc₁
      (fun e => by rw [e] at hx; linarith)
    exact ⟨A₂, B₂, hd₂, h1.trans h4, h2.trans h5⟩

-- For nonnegative weights, if free reduction loses no weight, two positive letters separated by a
-- gap of weight zero survive. The words before, between and after them represent the same elements
-- as before. The new gap still has weight zero.
public theorem survive_pair (hw : ∀ y, 0 ≤ w y) {l A M B : List (Y × Bool)} {a b : Y × Bool}
    (hl : len w (FreeGroup.mk l) = wt w l) (he : l = A ++ a :: (M ++ b :: B))
    (ha : 0 < w a.1) (hb : 0 < w b.1) (hM : wt w M = 0) :
    ∃ A' M' B', (FreeGroup.mk l).toWord = A' ++ a :: (M' ++ b :: B') ∧ wt w M' = 0 ∧
      FreeGroup.mk A' = FreeGroup.mk A ∧ FreeGroup.mk M' = FreeGroup.mk M ∧
      FreeGroup.mk B' = FreeGroup.mk B := by
  have hr : FreeGroup.Red l (FreeGroup.mk l).toWord := by
    rw [FreeGroup.toWord_mk]; exact FreeGroup.reduce.red
  obtain ⟨A', T, he', h1, ht⟩ := survive_red hw he ha hr hl
  have heq : wt w T = wt w (M ++ b :: B) := by
    rw [len, he', he, wt_append, wt_cons, wt_append, wt_cons] at hl
    linarith [wt_sublist hw h1.sublist, wt_sublist hw ht.sublist]
  obtain ⟨M', B', ht', h2, h3⟩ := survive_red hw rfl hb ht heq
  refine ⟨A', M', B', by rw [he', ht'], le_antisymm ?_ (wt_nonneg hw M'), (red_mk h1).symm,
    (red_mk h2).symm, (red_mk h3).symm⟩
  exact hM ▸ wt_sublist hw h2.sublist

-- For nonnegative weights, if free reduction loses no weight, the first positive letter survives,
-- with the same group elements before and after it.
public theorem survive_first (hw : ∀ y, 0 ≤ w y) {l A B : List (Y × Bool)} {a : Y × Bool}
    (hl : len w (FreeGroup.mk l) = wt w l) (he : l = A ++ a :: B) (hA : wt w A = 0)
    (ha : 0 < w a.1) :
    ∃ A' B', (FreeGroup.mk l).toWord = A' ++ a :: B' ∧ wt w A' = 0 ∧
      FreeGroup.mk A' = FreeGroup.mk A ∧ FreeGroup.mk B' = FreeGroup.mk B := by
  have hr : FreeGroup.Red l (FreeGroup.mk l).toWord := by
    rw [FreeGroup.toWord_mk]; exact FreeGroup.reduce.red
  obtain ⟨A', B', he', h1, h2⟩ := survive_red hw he ha hr hl
  refine ⟨A', B', he', le_antisymm ?_ (wt_nonneg hw A'), (red_mk h1).symm, (red_mk h2).symm⟩
  exact hA ▸ wt_sublist hw h1.sublist

end Survival

section TurnData

variable {G : Type} [Group G] {φ : MulAut G} {K : ℕ}

-- An edge path starts where its first direction starts.
public theorem walk_head (R : Rep φ K) {v w : R.V} {d : R.X × Bool} {l : List (R.X × Bool)}
    (h : Walk R.ι R.τ v (d :: l) w) : v = dsrc R d := by
  rcases d with ⟨x, _ | _⟩ <;> exact h.1

-- A direction is an edge path.
public theorem walk_single (R : Rep φ K) (d : R.X × Bool) :
    Walk R.ι R.τ (dsrc R d) [d] (dsrc R (dflip d)) := by
  rcases d with ⟨x, _ | _⟩ <;> exact ⟨rfl, rfl⟩

-- A loop whose image dies is trivial.
public theorem loop_dies (R : Rep φ K) {v : R.V} {l : List (R.X × Bool)}
    (hl : Walk R.ι R.τ v l v) (h : wordHom R.f (FreeGroup.mk l) = 1) : FreeGroup.mk l = 1 := by
  obtain ⟨p, hp⟩ := R.conn v
  obtain ⟨g, hg⟩ := R.surj _ (walk_append (walk_append hp hl) (walk_rev hp))
  have hm : FreeGroup.mk (p ++ l ++ FreeGroup.invRev p) =
      FreeGroup.mk p * FreeGroup.mk l * (FreeGroup.mk p)⁻¹ := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.inv_mk]
  have h1 := R.map_mark g
  rw [hg, hm, map_mul, map_mul, map_inv, h, mul_one, mul_inv_cancel] at h1
  have h2 : R.j (φ g) = 1 := by
    have := congrArg (fun z => R.c⁻¹ * z * R.c) h1
    simpa [mul_assoc] using this.symm
  have h3 : g = 1 := φ.injective (R.inj (h2.trans (map_one _).symm) |>.trans (map_one φ).symm)
  rw [h3, map_one, hm] at hg
  calc FreeGroup.mk l = (FreeGroup.mk p)⁻¹ * (FreeGroup.mk p * FreeGroup.mk l *
        (FreeGroup.mk p)⁻¹) * FreeGroup.mk p := by group
    _ = 1 := by rw [← hg]; group

-- Turns at the level `h`: two directions of the level joined by a path in lower levels.
@[expose, nolint docBlame] public def TurnOK (R : Rep φ K) (r : R.X → ℕ) (h : ℕ)
    (z : (R.X × Bool) × FreeGroup R.X × (R.X × Bool)) : Prop :=
  r z.1.1 = h ∧ r z.2.2.1 = h ∧ (∀ a ∈ z.2.1.toWord, r a.1 < h) ∧
    Walk R.ι R.τ (dsrc R z.1) z.2.1.toWord (dsrc R z.2.2)

private theorem lower_of_mem {X : Type} [DecidableEq X] {r : X → ℕ} {h : ℕ}
    {l : List (X × Bool)} (hl : ∀ a ∈ l, r a.1 < h) : ∀ a ∈ (FreeGroup.mk l).toWord, r a.1 < h :=
  fun a ha => hl a (by rw [FreeGroup.toWord_mk] at ha; exact mem_reduce ha)

-- If images do not raise levels and `P`, `D` select the prefix below `h` and the first letter at
-- level `h`, the turn map preserves turns at that level.
public theorem turnOK_step (R : Rep φ K) {r : R.X → ℕ} {h : ℕ}
    (hdown : ∀ x, ∀ a ∈ R.f x, r a.1 ≤ r x)
    {P : R.X × Bool → List (R.X × Bool)} {D : R.X × Bool → R.X × Bool}
    (hPD : ∀ d : R.X × Bool, r d.1 = h →
      ∃ rest, dirWord R.f d = P d ++ D d :: rest ∧ (∀ a ∈ P d, r a.1 < h) ∧ r (D d).1 = h)
    {z : (R.X × Bool) × FreeGroup R.X × (R.X × Bool)} (hz : TurnOK R r h z) :
    TurnOK R r h (graphTurn R.toGraphRepresentative P D z) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨rest₁, e₁, p₁, d₁⟩ := hPD _ h1
  obtain ⟨rest₂, e₂, p₂, d₂⟩ := hPD _ h2
  have hw : ∀ d : R.X × Bool, ∀ rest, dirWord R.f d = P d ++ D d :: rest →
      Walk R.ι R.τ (R.F (dsrc R d)) (P d) (dsrc R (D d)) := by
    intro d rest he
    have := walk_dirWord R d
    rw [he] at this
    obtain ⟨v, hv, hv'⟩ := walk_split this
    rwa [walk_head R hv'] at hv
  let gw := z.2.1.toWord
  have hσ : Walk R.ι R.τ (R.F (dsrc R z.1)) (gw.flatMap (dirWord R.f)) (R.F (dsrc R z.2.2)) :=
    walk_map (π := R.F) R.walk h4
  have hlow : ∀ a ∈ gw.flatMap (dirWord R.f), r a.1 < h := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
    have hb' := h3 b hb
    rcases b with ⟨y, _ | _⟩
    · simp only [dirWord, Bool.false_eq_true, ite_false, FreeGroup.invRev, List.mem_reverse,
        List.mem_map] at hab
      obtain ⟨c, hc, rfl⟩ := hab
      exact (hdown y c hc).trans_lt hb'
    · exact (hdown y a hab).trans_lt hb'
  let W := FreeGroup.invRev (P z.1) ++ gw.flatMap (dirWord R.f) ++ P z.2.2
  have hW : FreeGroup.mk W = (FreeGroup.mk (P z.1))⁻¹ * wordHom R.f z.2.1 *
      FreeGroup.mk (P z.2.2) := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.inv_mk, wordHom_mk,
      FreeGroup.mk_toWord]
  refine ⟨d₁, d₂, ?_, ?_⟩
  · change ∀ a ∈ ((FreeGroup.mk (P z.1))⁻¹ * wordHom R.f z.2.1 *
      FreeGroup.mk (P z.2.2)).toWord, r a.1 < h
    rw [← hW]
    refine lower_of_mem fun a ha => ?_
    simp only [W, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at ha
      obtain ⟨c, hc, rfl⟩ := ha
      exact p₁ c hc
    · exact hlow a ha
    · exact p₂ a ha
  · change Walk R.ι R.τ (dsrc R (D z.1)) ((FreeGroup.mk (P z.1))⁻¹ * wordHom R.f z.2.1 *
      FreeGroup.mk (P z.2.2)).toWord (dsrc R (D z.2.2))
    rw [← hW, FreeGroup.toWord_mk]
    exact walk_reduce (walk_append (walk_append (walk_rev (hw _ _ e₁)) hσ) (hw _ _ e₂))

-- Two consecutive letters of the level `h` in the image of a letter of this level give a turn at
-- the level `h`.
public theorem turnOK_init (R : Rep φ K) {r : R.X → ℕ} {h : ℕ} {wH : R.X → ℝ}
    (hw0 : ∀ x, 0 ≤ wH x) (hpos : ∀ x, 0 < wH x ↔ r x = h)
    (hdown : ∀ x, ∀ a ∈ R.f x, r a.1 ≤ r x) {x : R.X} (hx : r x = h)
    {pre : List (R.X × Bool)} {a : R.X × Bool} {v : List (R.X × Bool)} {b : R.X × Bool}
    {post : List (R.X × Bool)} (he : R.f x = pre ++ a :: (v ++ b :: post)) (ha : r a.1 = h)
    (hv : wt wH v = 0) (hb : r b.1 = h) :
    TurnOK R r h ((a.1, !a.2), FreeGroup.mk v, b) := by
  have hv' : ∀ c ∈ v, r c.1 < h := by
    intro c hc
    have h1 : r c.1 ≤ h := hx ▸ hdown x c (by rw [he]; simp [hc])
    refine lt_of_le_of_ne h1 fun h2 => ?_
    have := (wt_eq_zero hw0).mp hv c hc
    exact (lt_irrefl _ (this ▸ (hpos _).mpr h2))
  refine ⟨ha, hb, lower_of_mem hv', ?_⟩
  have hw := R.walk x
  rw [he, show pre ++ a :: (v ++ b :: post) = (pre ++ [a]) ++ (v ++ (b :: post)) by simp] at hw
  obtain ⟨m₁, h1, h2⟩ := walk_split hw
  obtain ⟨m₂, h3, h4⟩ := walk_split h2
  obtain ⟨m₃, _, h6⟩ := walk_split h1
  have e1 : m₁ = dsrc R (a.1, !a.2) := by
    rw [walk_head R h6] at h6
    have := walk_unique h6 (walk_single R a)
    rw [this]; rcases a with ⟨y, _ | _⟩ <;> rfl
  have e2 : m₂ = dsrc R b := walk_head R h4
  rw [FreeGroup.toWord_mk]
  rw [e1, e2] at h3
  exact walk_reduce h3

-- If images do not raise levels and `P`, `D` select the prefix below `h` and first letter at level
-- `h`, every iterate of the turn map preserves turns at that level.
public theorem turnOK_iter (R : Rep φ K) {r : R.X → ℕ} {h : ℕ}
    (hdown : ∀ x, ∀ a ∈ R.f x, r a.1 ≤ r x)
    {P : R.X × Bool → List (R.X × Bool)} {D : R.X × Bool → R.X × Bool}
    (hPD : ∀ d : R.X × Bool, r d.1 = h →
      ∃ rest, dirWord R.f d = P d ++ D d :: rest ∧ (∀ a ∈ P d, r a.1 < h) ∧ r (D d).1 = h)
    {z : (R.X × Bool) × FreeGroup R.X × (R.X × Bool)} (hz : TurnOK R r h z) (k : ℕ) :
    TurnOK R r h ((graphTurn R.toGraphRepresentative P D)^[k] z) := by
  induction k with
  | zero => exact hz
  | succ k ih => rw [Function.iterate_succ_apply']; exact turnOK_step R hdown hPD ih

-- Suppose that on a level with Perron factor `t > 0` a nonnegative vector `v` satisfies `B v ≤ t
-- v`. Then `v` vanishes on this level or is positive on it.
public theorem canon_sub {X : Type} [Fintype X] {B : X → X → ℕ} {r : X → ℕ} {p : ℕ → ℝ}
    {u w : X → ℝ} (hc : Levels B r p u w) {t : ℝ} (ht : 0 < t) (v : X → ℝ) (hv : ∀ x, 0 ≤ v x)
    {k : ℕ} (hk : p k = t) (hsub : ∀ x, r x = k → ∑ y, (B x y : ℝ) * v y ≤ t * v x) :
    (∀ x, r x = k → v x = 0) ∨ ∀ x, r x = k → 0 < v x := by
  by_cases hall : ∀ x, r x = k → 0 < v x
  · exact .inr hall
  left
  push Not at hall
  obtain ⟨x, hx, hvx⟩ := hall
  have hf (y z : X) : 0 ≤ (B y z : ℝ) * v z := mul_nonneg (Nat.cast_nonneg _) (hv z)
  have h := level_closed hc x (by rwa [hx, hk]) {z | r z = k ∧ v z = 0}
    ⟨hx, hvx.antisymm (hv x)⟩ (by
    rintro y ⟨hy, hvy⟩ z hz hyz
    refine ⟨hz.trans hx, ?_⟩
    have h := hsub y hy
    rw [hvy, mul_zero] at h
    have h' : (B y z : ℝ) * v z ≤ 0 :=
      (Finset.single_le_sum (fun i _ => hf y i) (Finset.mem_univ z)).trans h
    exact (mul_eq_zero.mp (h'.antisymm (hf y z))).resolve_left (by exact_mod_cast hyz))
  exact fun z hz => (h z (hz.trans hx.symm)).2

end TurnData

section Improve

variable {G : Type} [Group G] {φ : MulAut G} {K : ℕ}

-- A representative with a certificate for `t` and `m` can be replaced by one with at most `3 * (K +
-- 1)` edges and a certificate for the same `t` and `m`.
public theorem rep_normalize (R : Rep φ K) {t : ℝ} {m : ℕ} (h : Cert (incidence R.f) t m) :
    ∃ R' : Rep φ K, Fintype.card R'.X ≤ 3 * (K + 1) ∧ Cert (incidence R'.f) t m := by
  induction hN : Fintype.card R.X using Nat.strong_induction_on generalizing R with
  | _ N ih =>
  by_cases hs : N ≤ 3 * (K + 1)
  · exact ⟨R, hN ▸ hs, h⟩
  obtain ⟨R', hR', hc⟩ := collapse_step R h (by omega)
  exact ih _ (by omega) R' hc rfl

end Improve

end MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal
