/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Tactic.Linarith

/-!
# Vertical rays in the fan construction

Use vertical ray intersections to keep track of the boundary when removing vertices. The
calculation for disjoint edges uses the signed ray difference formula. For incident edges
the same comparisons give the order of their slopes on either side of the common vertex.
-/

@[expose] public section

namespace SimpleGraph.PlanarFan

open MetaMathlibExt.FiveColor

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- Strict left-to-right order of the drawing. -/
noncomputable def west (a b : V) : Bool := decide (D.x a < D.x b)

/-- The upward vertical ray from `z` hits the relative interior of the segment `ab` strictly
above `z`. Ray hits are used only on vertices other than the endpoints. -/
noncomputable def hit (a b z : V) : Bool :=
  (west D a z ^^ west D b z) && decide (D.y z < D.height a b (D.x z))

/-- Compare two neighbors of `v`, with the left group first and each group in increasing
slope order. The expression uses only the horizontal order and the ray bits. -/
noncomputable def precedes (v a b : V) : Bool :=
  (hit D v a b ^^ hit D v b a) ^^ (west D a b ^^ (west D v b ^^ west D a v))

/-- For distinct vertices `a` and `b` in a drawing `D`, exactly one is west of the other. -/
theorem west_flip {a b : V} (h : a ≠ b) : west D a b = !west D b a := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with e | e <;> simp [west, e, e.not_gt]

/-- In a drawing `D`, swapping distinct endpoints `a` and `b` leaves the ray test from
every vertex `z` unchanged. -/
theorem hit_symm {a b : V} (h : a ≠ b) (z : V) : hit D a b z = hit D b a z := by
  rw [hit, hit, D.height_symm h, Bool.xor_comm]

private def oddBit (n : ℤ) := decide (n % 2 = 1)

private lemma odd_sub (a b : ℤ) : oddBit (a - b) = (oddBit a ^^ oddBit b) := by
  unfold oddBit
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;>
    simp [ha, hb] <;> omega

private lemma odd_ray {a b z : V} (ha : a ≠ z) (hb : b ≠ z) :
    oddBit (rayEdge D a b (D.x z) (D.y z)) = hit D a b z := by
  rcases lt_or_gt_of_ne (D.xinj.ne ha) with h | h <;>
    rcases lt_or_gt_of_ne (D.xinj.ne hb) with k | k <;>
    by_cases he : D.y z < D.height a b (D.x z) <;>
    simp [oddBit, rayEdge, tick, hit, west, he, h, h.le, h.not_ge, h.not_gt, k, k.le,
      k.not_ge, k.not_gt]

private lemma odd_cut {a b z : V} (hab : D.x a < D.x b) (ha : a ≠ z) (hb : b ≠ z)
    (hne : Span D a b (D.x z) → D.height a b (D.x z) ≠ D.y z) :
    oddBit (cut D a b (D.x a) (D.x b) z) = (hit D a b z ^^ (west D a z ^^ west D b z)) := by
  rcases lt_or_gt_of_ne (D.xinj.ne ha) with h | h
  · rcases lt_or_gt_of_ne (D.xinj.ne hb) with k | k
    · simp [oddBit, cut, tick, hit, west, h, k, k.not_ge]
    have hn := hne ⟨(min_le_left _ _).trans h.le, k.le.trans (le_max_right _ _)⟩
    rcases lt_or_gt_of_ne hn with e | e <;>
      simp [oddBit, cut, tick, hit, west, h, k.le, k.not_gt, e, e.not_gt]
  · have k := h.trans hab
    simp [oddBit, cut, tick, hit, west, h.not_gt, k.not_gt]

private lemma edge_bits {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (h : D.x c < D.x d) :
    (hit D a b c ^^ hit D a b d) = ((hit D c d a ^^ (west D c a ^^ west D d a)) ^^
      (hit D c d b ^^ (west D c b ^^ west D d b))) := by
  have ne : ({a, b} : Set V) ≠ {c, d} := by
    intro e
    have ha : a ∈ ({c, d} : Set V) := by rw [← e]; simp
    simp [ac, ad] at ha
  have sep (x : ℝ) (h₁ : D.x c ≤ x) (h₂ : x ≤ D.x d) (hx : Span D a b x) :
      D.height c d x ≠ D.height a b x := by
    intro e
    have hy : Span D c d x := ⟨(min_le_left _ _).trans h₁, h₂.trans (le_max_right _ _)⟩
    obtain ⟨z, hz, hz', -⟩ := shared_of_equal D ab cd ne hx hy e.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
    rcases hz with rfl | rfl <;> simp [ac, ad, bc, bd] at hz'
  have hn (z) (hz : Span D a b (D.x z)) (hz' : Span D c d (D.x z)) :
      D.height c d (D.x z) ≠ D.height a b (D.x z) := by
    simp only [Span, min_eq_left h.le, max_eq_right h.le] at hz'
    exact sep _ hz'.1 hz'.2 hz
  have e := congrArg oddBit (edge_diff D ab.ne h.le sep)
  rw [D.height_left, D.height_right cd.ne, odd_sub, odd_sub, odd_ray D ad bd,
    odd_ray D ac bc, odd_cut D h ac.symm ad.symm (fun ha => by
      simpa using hn a ⟨min_le_left _ _, le_max_left _ _⟩ ha),
    odd_cut D h bc.symm bd.symm (fun hb => by
      simpa only [D.height_right ab.ne] using hn b ⟨min_le_right _ _, le_max_right _ _⟩ hb),
    Bool.xor_comm (hit D a b d)] at e
  exact e

/-- For two edges with no common endpoint, the changes of their ray bits agree after
accounting for the horizontal spans of the edges. -/
theorem ray_identity {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    (hit D a b c ^^ hit D a b d) = ((hit D c d a ^^ (west D c a ^^ west D d a)) ^^
      (hit D c d b ^^ (west D c b ^^ west D d b))) := by
  rcases lt_or_gt_of_ne (D.xinj.ne cd.ne) with h | h
  · exact edge_bits D ab cd ac ad bc bd h
  have e := edge_bits D ab cd.symm ad ac bd bc h
  rwa [hit_symm D cd.ne.symm, hit_symm D cd.ne.symm, Bool.xor_comm (hit D a b d),
    Bool.xor_comm (west D d a), Bool.xor_comm (west D d b)] at e

/-- For distinct neighbors `a` and `b` of `v` in a drawing `D`, exactly one precedes the
other in the comparison at `v`. -/
theorem precedes_flip {v a b : V} (va : G.Adj v a) (vb : G.Adj v b) (ne : a ≠ b) :
    precedes D v a b = !precedes D v b a := by
  unfold precedes
  rw [west_flip D ne, west_flip D va.ne.symm, west_flip D vb.ne.symm]
  simp only [Bool.xor_not, Bool.not_xor, Bool.not_not, Bool.xor_comm, Bool.xor_assoc]

private def Earlier (v a b : V) : Prop :=
  (D.x a < D.x v ∧ D.x v < D.x b) ∨
    ((D.x a < D.x v ↔ D.x b < D.x v) ∧ D.slope v a < D.slope v b)

private lemma increasing {v a b : V} (va : G.Adj v a) (vb : G.Adj v b) (h : D.x a < D.x b) :
    (precedes D v a b = true → Earlier D v a b) ∧
    (precedes D v a b = false → Earlier D v b a) := by
  have ne := ne_of_apply_ne D.x h.ne
  have sep : ({v, a} : Set V) ≠ {v, b} := by
    intro e
    have ha : a ∈ ({v, b} : Set V) := by rw [← e]; simp
    simp [ne, va.ne.symm] at ha
  rcases lt_or_gt_of_ne (D.xinj.ne va.ne) with ha | ha
  · have hb := ha.trans h
    have he : D.height v a (D.x a) ≠ D.height v b (D.x a) := by
      intro e
      obtain ⟨z, _, hz, hz'⟩ := shared_of_equal D va vb sep
        ⟨min_le_right _ _, le_max_right _ _⟩ ⟨(min_le_left _ _).trans ha.le,
          h.le.trans (le_max_right _ _)⟩ e
      obtain rfl := D.xinj hz'
      simp [va.ne.symm, ne] at hz
    have hl := D.height_lt_iff_slope (a := v) (b := a) (c := b) ha
    rw [D.height_right va.ne] at hl he
    have hr := D.height_lt_iff_slope (a := v) (b := b) (c := a) ha
    rw [D.height_right va.ne] at hr
    rcases lt_or_gt_of_ne he with e | e
    · simp [precedes, hit, west, Earlier, h, h.not_gt, ha, hb, ha.not_gt, hb.not_gt, e, hl.mp e]
    · simp [precedes, hit, west, Earlier, h, h.not_gt, ha, hb, ha.not_gt, hb.not_gt,
        e.not_gt, hr.mp e]
  rcases lt_or_gt_of_ne (D.xinj.ne vb.ne) with hb | hb
  · simp [precedes, hit, west, Earlier, h, h.not_gt, ha, hb, ha.not_gt, hb.not_gt]
  have he : D.height v a (D.x b) ≠ D.height v b (D.x b) := by
    intro e
    obtain ⟨z, hz, _, hz'⟩ := shared_of_equal D va vb sep
      ⟨(min_le_right _ _).trans h.le, hb.le.trans (le_max_left _ _)⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ e
    obtain rfl := D.xinj hz'
    simp [vb.ne.symm, ne.symm] at hz
  have hl (i j : V) : D.height v i (D.x b) < D.height v j (D.x b) ↔
      D.slope v j < D.slope v i := by
    rw [Drawing.height, Drawing.height, add_lt_add_iff_left, ← neg_lt_neg_iff, ← neg_mul,
      ← neg_mul, neg_sub, mul_lt_mul_iff_right₀ (sub_pos.mpr hb)]
  have h₁ := hl a b
  have h₂ := hl b a
  rw [D.height_right vb.ne] at he h₁ h₂
  rcases lt_or_gt_of_ne he with e | e
  · simp [precedes, hit, west, Earlier, h, h.not_gt, ha, hb, ha.not_gt, hb.not_gt,
      e.not_gt, h₁.mp e]
  · simp [precedes, hit, west, Earlier, h, h.not_gt, ha, hb, ha.not_gt, hb.not_gt, e, h₂.mp e]

private lemma earlier_of_bit {v a b : V} (va : G.Adj v a) (vb : G.Adj v b)
    (ne : a ≠ b) (e : precedes D v a b) : Earlier D v a b := by
  rcases lt_or_gt_of_ne (D.xinj.ne ne) with h | h
  · exact (increasing D va vb h).1 e
  · rw [precedes_flip D va vb ne, Bool.not_eq_true'] at e
    exact (increasing D vb va h).2 e

/-- Comparisons of distinct neighbors made with the ray bits are transitive. -/
theorem precedes_trans {v a b c : V} (va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (h₁ : precedes D v a b) (h₂ : precedes D v b c) : precedes D v a c := by
  by_contra! hn
  have h₃ : precedes D v c a := by rw [precedes_flip D vc va ac.symm]; simp [hn]
  have e := earlier_of_bit D va vb ab h₁
  have f := earlier_of_bit D vb vc bc h₂
  have g := earlier_of_bit D vc va ac.symm h₃
  unfold Earlier at e f g
  rcases e with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases f with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
    rcases g with ⟨g, g'⟩ | ⟨g, g'⟩ <;> grind

end SimpleGraph.PlanarFan
