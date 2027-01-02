/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.ThinCut
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring

/-!
# An action on a line from two complementary sides
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Paired

open SimpleGraph MulAction Subgroup CerednikDrinfeld.Mumford EndAlg Function

universe u

variable {G : Type u} [Group G]

open Classical in
private noncomputable def sign (a : EndAlg G) (g : G) : ℤ := if g • a = a then 1 else -1

private theorem sign_cases (a : EndAlg G) (g : G) : sign a g = 1 ∨ sign a g = -1 := by
  unfold sign; split <;> simp

private theorem sign_mul {a : EndAlg G} (hp : Paired a) (ha : a ≠ ⊥) (g k : G) :
    sign a (g * k) = sign a g * sign a k := by
  have hn : aᶜ ≠ a := by
    intro he
    exact ha ((inf_eq_left.mpr he.ge).symm.trans inf_compl_eq_bot)
  rcases hp g with h | h <;> rcases hp k with l | l <;>
    simp [sign, mul_smul, l, EndAlg.smul_compl, h, hn]

open Classical in
private noncomputable def sideValue (A : Set G) (x : G) : ℤ := if x ∈ A then 1 else -1

private noncomputable def changeOfSide (A : Set G) (hA : AlmostInvariant A) (g x : G) : ℤ :=
  sideValue A x - sign (EndAlg.mk A hA) g * sideValue A (g⁻¹ * x)

private noncomputable def displacement (A : Set G) (hA : AlmostInvariant A) (g : G) : ℤ :=
  ∑ᶠ x, changeOfSide A hA g x

variable {A : Set G} {hA : AlmostInvariant A} (hp : Paired (EndAlg.mk A hA))
  (ha : EndAlg.mk A hA ≠ ⊥)

include hp in
private theorem finite_change (g : G) : HasFiniteSupport (changeOfSide A hA g) := by
  by_cases h : g • EndAlg.mk A hA = EndAlg.mk A hA
  · have he := EndAlg.mk_eq_mk.mp (show EndAlg.mk _ (hA.translate g) = EndAlg.mk A hA from h)
    apply (he.1.union he.2).subset
    intro x hx
    change changeOfSide A hA g x ≠ 0 at hx
    change (g⁻¹ * x ∈ A ∧ x ∉ A) ∨ (x ∈ A ∧ g⁻¹ * x ∉ A)
    by_cases h₁ : x ∈ A <;> by_cases h₂ : g⁻¹ * x ∈ A <;>
      simp [changeOfSide, sideValue, sign, h, h₁, h₂] at hx ⊢
  · have he := EndAlg.mk_eq_mk.mp
      (show EndAlg.mk _ (hA.translate g) = EndAlg.mk _ hA.compl from (hp g).resolve_left h)
    apply (he.1.union he.2).subset
    intro x hx
    change changeOfSide A hA g x ≠ 0 at hx
    change (g⁻¹ * x ∈ A ∧ ¬ x ∉ A) ∨ (x ∉ A ∧ g⁻¹ * x ∉ A)
    by_cases h₁ : x ∈ A <;> by_cases h₂ : g⁻¹ * x ∈ A <;>
      simp [changeOfSide, sideValue, sign, h, h₁, h₂] at hx ⊢

include hp ha in
private theorem displacement_mul (g k : G) : displacement A hA (g * k) =
    displacement A hA g + sign (EndAlg.mk A hA) g * displacement A hA k := by
  let s := sign (EndAlg.mk A hA) g
  let e := Equiv.mulLeft g⁻¹
  let f := changeOfSide A hA
  have he (x) : f (g * k) x = f g x + s * f k (e x) := by
    change changeOfSide A hA (g * k) x = changeOfSide A hA g x + s * changeOfSide A hA k (g⁻¹ * x)
    unfold changeOfSide s
    rw [sign_mul hp ha, mul_inv_rev, mul_assoc k⁻¹]
    ring
  have hf : HasFiniteSupport (fun x => s * f k (e x)) := by
    apply ((show (support (f k)).Finite from finite_change hp k).preimage e.injective.injOn).subset
    intro x hx he'
    apply hx
    change f k (e x) = 0 at he'
    exact (congrArg (s * ·) he').trans (mul_zero s)
  unfold displacement
  change (∑ᶠ x, f (g * k) x) = (∑ᶠ x, f g x) + s * ∑ᶠ x, f k x
  simp_rw [he]
  rw [finsum_add_distrib (finite_change hp g) hf, ← mul_finsum, finsum_comp_equiv]

include hp in
private theorem displacement_pos (h1 : (1 : G) ∈ A) (t : G)
    (ht : t • EndAlg.mk A hA = EndAlg.mk A hA) (hn : t⁻¹ ∉ A) (hs : ∀ x ∈ A, t * x ∈ A) :
    0 < displacement A hA t := by
  apply finsum_pos _ _ (finite_change hp t)
  · intro x
    by_cases hx : t⁻¹ * x ∈ A
    · have h : x ∈ A := by simpa using hs _ hx
      simp [changeOfSide, sideValue, sign, ht, hx, h]
    · by_cases h : x ∈ A <;> simp [changeOfSide, sideValue, sign, ht, hx, h]
  · exact ⟨1, by simp [changeOfSide, sideValue, sign, ht, hn, h1]⟩

private def line : SimpleGraph (ULift.{u} ℤ) where
  Adj x y := x.down + 1 = y.down ∨ y.down + 1 = x.down
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x; omega⟩

private theorem line_bridge (x y : ULift.{u} ℤ) (he : x.down + 1 = y.down) :
    line.IsBridge s(x, y) := by
  rw [isBridge_iff, reachable_iff_reflTransGen]
  intro h
  suffices ∀ z, Relation.ReflTransGen (line.deleteEdges {s(x, y)}).Adj x z → z.down ≤ x.down by
    have hh := this y h
    omega
  intro z hz
  induction hz with
  | refl => exact le_rfl
  | @tail a b _ hab ih =>
    obtain ⟨ha, hn⟩ := deleteEdges_adj.mp hab
    change a.down + 1 = b.down ∨ b.down + 1 = a.down at ha
    by_contra! h
    have h₁ : a = x := ULift.ext (by omega)
    have h₂ : b = y := ULift.ext (by omega)
    exact hn (by rw [h₁, h₂]; rfl)

private theorem line_tree : line.{u}.IsTree := by
  constructor
  · refine line.connected_iff_exists_forall_reachable.mpr ⟨⟨0⟩, ?_⟩
    rintro ⟨i⟩
    induction i using Int.induction_on with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (Adj.reachable (Or.inl rfl))
    | pred i ih => exact ih.trans (Adj.reachable (Or.inr (by dsimp; omega)))
  · apply isAcyclic_iff_forall_adj_isBridge.mpr
    rintro x y (h | h)
    · exact line_bridge x y h
    · rw [Sym2.eq_swap]; exact line_bridge y x h

/- Signs and translation lengths forming a cocycle, with sign `1` and positive length on an element
generating a subgroup of finite index, give a splitting over a finite group. -/
theorem line_action (s b : G → ℤ) (hs : ∀ g, s g = 1 ∨ s g = -1)
    (hm : ∀ g k, s (g * k) = s g * s k)
    (hb : ∀ g k, b (g * k) = b g + s g * b k)
    (t : G) (ht : (zpowers t).FiniteIndex) (hst : s t = 1) (hbt : 0 < b t) :
    SplitsOverFinite G := by
  have hs₁ : s 1 = 1 := by simpa [hst] using (hm 1 t).symm
  have h₁ : b 1 = 0 := by
    have h := hb 1 1
    rw [one_mul, hs₁, one_mul] at h
    omega
  let : MulAction G (ULift.{u} ℤ) :=
    { smul g x := ⟨2 * b g + s g * x.down⟩
      one_smul x := ULift.ext (by change 2 * b 1 + s 1 * x.down = x.down; simp [h₁, hs₁])
      mul_smul g k x := ULift.ext (by
        change 2 * b (g * k) + s (g * k) * x.down = 2 * b g + s g * (2 * b k + s k * x.down)
        rw [hb, hm]; ring) }
  have act (g : G) (x : ULift.{u} ℤ) : (g • x).down = 2 * b g + s g * x.down := rfl
  have move (x : ULift.{u} ℤ) : (t • x).down = 2 * b t + x.down := by
    rw [act, hst, one_mul]
  have pw (x : ULift.{u} ℤ) (k : ℤ) : (t ^ k • x).down = k * (2 * b t) + x.down := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ), zpow_add, zpow_one, mul_smul, move, ih]
      ring
    | pred k ih =>
      have eq := move (t ^ (-(k : ℤ) - 1) • x)
      have e : t * t ^ (-(k : ℤ) - 1) = t ^ (-(k : ℤ)) := by
        calc
          _ = t ^ (1 : ℤ) * t ^ (-(k : ℤ) - 1) := by rw [zpow_one]
          _ = _ := by rw [← zpow_add]; congr 1; omega
      rw [← mul_smul, e, ih] at eq
      rw [sub_mul, one_mul]
      omega
  have fin (x : ULift.{u} ℤ) : Finite (stabilizer G x) := by
    apply Finite.of_injective (fun g : stabilizer G x => (QuotientGroup.mk g.val : G ⧸ zpowers t))
    intro g h he
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (QuotientGroup.eq.mp he)
    have eq : t ^ n • x = x := by
      rw [hn, mul_smul, mem_stabilizer_iff.mp h.property, inv_smul_eq_iff]
      exact (mem_stabilizer_iff.mp g.property).symm
    have hz := pw x n
    rw [eq] at hz
    have hn₀ : n = 0 := (mul_eq_zero.mp (show n * (2 * b t) = 0 by omega)).resolve_right (by omega)
    rw [hn₀, zpow_zero, eq_comm, inv_mul_eq_one] at hn
    exact Subtype.ext hn
  have graph : GraphAction G line.{u} := by
    constructor
    intro g x y h
    change x.down + 1 = y.down ∨ y.down + 1 = x.down at h
    change (g • x).down + 1 = (g • y).down ∨ (g • y).down + 1 = (g • x).down
    rw [act, act]
    rcases hs g with e | e <;> rw [e] <;> simp only [neg_mul, one_mul] <;> omega
  refine ⟨ULift.{u} ℤ, inferInstance, line, graph, line_tree, ?_, ?_, ?_⟩
  · intro x
    refine ⟨t, fun h => ?_⟩
    have hh := move x
    rw [h] at hh
    omega
  · intro x y h g hg
    change x.down + 1 = y.down ∨ y.down + 1 = x.down at h
    have he := act g x
    rw [hg] at he
    rcases hs g with e | e <;> rw [e] at he <;> simp only [neg_mul, one_mul] at he <;> omega
  · intro x y _
    have := fin x
    exact Finite.of_injective (inclusion (inf_le_left :
      stabilizer G x ⊓ stabilizer G y ≤ stabilizer G x)) (inclusion_injective _)

include hp ha in
private theorem origin_splits [Group.FG G] (h1 : (1 : G) ∈ A) (ha' : EndAlg.mk A hA ≠ ⊤) :
    SplitsOverFinite G := by
  obtain ⟨t, ht, he, hn, hs⟩ := hp.shift h1 ha ha'
  exact line_action (sign (EndAlg.mk A hA)) (displacement A hA) (sign_cases _)
    (sign_mul hp ha) (displacement_mul hp ha) t ht (by simp [sign, he])
    (displacement_pos hp h1 t he hn hs)

/- A nontrivial invariant pair of complementary sides in a finitely generated group gives a
splitting over finite groups. -/
theorem splits [Group.FG G] {a : EndAlg G} (h : Paired a) (hb : a ≠ ⊥) (ht : a ≠ ⊤) :
    SplitsOverFinite G := by
  obtain ⟨A, hA, rfl⟩ := exists_rep a
  by_cases h1 : (1 : G) ∈ A
  · exact origin_splits h hb h1 ht
  · have h₂ : (EndAlg.mk A hA)ᶜ ≠ ⊥ := mt compl_eq_bot.mp ht
    have h₃ : (EndAlg.mk A hA)ᶜ ≠ ⊤ := mt compl_eq_top.mp hb
    exact origin_splits (hA := hA.compl) h.compl h₂ h1 h₃

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Paired
