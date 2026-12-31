/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.BinaryRec
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.List.TakeDrop
import Mathlib.Logic.Equiv.Nat

/-!
# Binary cylinders on the natural numbers

Read a natural number from the low bit upward, allowing arbitrarily many trailing zeros.
A patch is decided by finitely many initial bits. A table replaces the prefix of each
sufficiently small input cylinder and leaves its tail unchanged.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PrefixPerm

local notation "Word" => List Bool
local notation "R" => Set.range

/-- Insert a word of low bits in list order. -/
def put : Word → ℕ → ℕ
  | [] => id
  | b :: u => Nat.bit b ∘ put u

variable {u v : Word} {f g : ℕ → ℕ} {U V : Set ℕ}

/-- Two natural numbers built with `Nat.bit` agree exactly when both the low bits and
the remaining natural numbers agree. This is injectivity of `Equiv.boolProdNatEquivNat`. -/
theorem bit_eq {b c : Bool} {x y : ℕ} : Nat.bit b x = Nat.bit c y ↔ b = c ∧ x = y := by
  rw [← Prod.mk.injEq]
  exact Equiv.boolProdNatEquivNat.apply_eq_iff_eq (x := (b, x)) (y := (c, y))

/-- Inserting a fixed word of low bits is injective on the natural numbers. -/
theorem put_inj (u : Word) : Function.Injective (put u) := by
  induction u with
  | nil => exact Function.injective_id
  | cons b u ih => exact fun _ _ h ↦ ih (bit_eq.mp h).2

/-- Inserting `u ++ v` as low bits amounts to inserting `v` first and then `u`. -/
theorem put_append (u v : Word) : put (u ++ v) = put u ∘ put v := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append, put, ih]; rfl

/-- The cylinder of `u ++ v` is contained in the cylinder of `u`. -/
theorem child_sub (u v : Word) : R (put (u ++ v)) ⊆ R (put u) := by
  rw [put_append]
  exact Set.range_comp_subset_range _ _

/-- The range of `f : ℕ → ℕ` is the union of its images of even and odd inputs. -/
theorem split_range (f : ℕ → ℕ) :
    R f = R (f ∘ Nat.bit false) ∪ R (f ∘ Nat.bit true) := by
  refine Set.Subset.antisymm ?_ (Set.union_subset (Set.range_comp_subset_range _ _)
    (Set.range_comp_subset_range _ _))
  rintro _ ⟨x, rfl⟩
  cases x using Nat.bitCasesOn
  rename_i b y
  cases b
  · exact .inl ⟨y, rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- An injection `ℕ → ℕ` has disjoint images on even and odd inputs. -/
theorem halves (hf : Function.Injective f) :
    Disjoint (R (f ∘ Nat.bit false)) (R (f ∘ Nat.bit true)) :=
  Set.disjoint_range_iff.mpr fun _ _ h ↦ Bool.false_ne_true (bit_eq.mp (hf h)).1

/-- If `u` is no longer than `v`, then `u` is a prefix of `v` or their cylinders are disjoint. -/
theorem compare_words (h : u.length ≤ v.length) :
    (∃ w, v = u ++ w) ∨ Disjoint (R (put u)) (R (put v)) := by
  induction u generalizing v with
  | nil => exact .inl ⟨v, rfl⟩
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      by_cases e : b = c
      · subst c
        rcases ih (v := v) (by simpa using h) with ⟨w, rfl⟩ | d
        · exact .inl ⟨w, rfl⟩
        exact .inr (Set.disjoint_range_iff.mpr fun i j hij ↦
          Set.disjoint_range_iff.mp d i j (bit_eq.mp hij).2)
      · exact .inr (Set.disjoint_range_iff.mpr fun _ _ hij ↦ e (bit_eq.mp hij).1)

/-- The property holds for every binary word of sufficiently large length. -/
def Fine (P : Word → Prop) : Prop := ∃ n : ℕ, ∀ w : Word, n ≤ w.length → P w

variable {P Q : Word → Prop}

/-- If `P` holds on all sufficiently long words and implies `Q` on every word, then `Q`
holds on all sufficiently long words. -/
theorem Fine.imp (h : Fine P) (k : ∀ w, P w → Q w) : Fine Q := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, fun w hw ↦ k _ (h w hw)⟩

/-- Two properties that each hold on all sufficiently long words hold together beyond
a common length bound. -/
theorem Fine.and (h : Fine P) (k : Fine Q) : Fine (fun w ↦ P w ∧ Q w) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, k⟩ := k
  exact ⟨max n m, fun w hw ↦ ⟨h w (by omega), k w (by omega)⟩⟩

/-- If a property holds on all sufficiently long words and passes from both children
to their parent, it holds on the empty word. -/
theorem Fine.root (h : Fine P) (step : ∀ u, P (u ++ [false]) → P (u ++ [true]) → P u) :
    P [] := by
  obtain ⟨n, hn⟩ := h
  suffices ∀ (k : ℕ) (u : Word), n ≤ u.length + k → P u from this n [] (by simp)
  intro k
  induction k with
  | zero => exact hn
  | succ k ih =>
    intro u hu
    apply step <;> apply ih <;> simp only [List.length_append, List.length_cons,
      List.length_nil] <;> omega

/-- Membership is constant on each cylinder at every sufficiently large depth. -/
def Patch (U : Set ℕ) : Prop := Fine fun w ↦ R (put w) ⊆ U ∨ R (put w) ⊆ Uᶜ

/-- Every binary cylinder is a patch. -/
theorem patch_put (u : Word) : Patch (R (put u)) := by
  refine ⟨u.length, fun w hw ↦ ?_⟩
  rcases compare_words hw with ⟨v, rfl⟩ | hd
  · exact .inl (child_sub u v)
  · exact .inr fun _ hy ↦ Set.disjoint_left.mp hd.symm hy

/-- The complement of a patch in `ℕ` is a patch. -/
theorem Patch.compl (h : Patch U) : Patch Uᶜ := by
  unfold Patch at *
  simpa only [compl_compl, or_comm] using h

/-- The union of two patches is a patch. -/
theorem Patch.union (h : Patch U) (k : Patch V) : Patch (U ∪ V) := by
  apply Fine.imp (Fine.and h k)
  rintro w ⟨a | a, b | b⟩
  · exact .inl (a.trans Set.subset_union_left)
  · exact .inl (a.trans Set.subset_union_left)
  · exact .inl (b.trans Set.subset_union_right)
  · exact .inr fun _ hx h' ↦ h'.elim (a hx) (b hx)

/-- The intersection of two patches is a patch. -/
theorem Patch.inter (h : Patch U) (k : Patch V) : Patch (U ∩ V) := by
  simpa using (h.compl.union k.compl).compl

/-- On every sufficiently long input word, the map replaces that word by a fixed
output word, preserving the tail. -/
def Table (f : ℕ → ℕ) : Prop := Fine fun w ↦ ∃ v, f ∘ put w = put v

/-- Inserting a fixed word of low bits defines a prefix replacement table. -/
theorem table_put (u : Word) : Table (put u) := ⟨0, fun w _ ↦ ⟨u ++ w, (put_append u w).symm⟩⟩

private theorem Table.refine (h : Table f) (k : Fine P) :
    Fine (fun w ↦ ∃ v, f ∘ put w = put v ∧ P v) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  refine ⟨n + m, fun w hw ↦ ?_⟩
  obtain ⟨v, hv⟩ := hn (w.take n) (by simp; omega)
  refine ⟨v ++ w.drop n, ?_, hm _ (by simp; omega)⟩
  rw [put_append, ← hv, Function.comp_assoc, ← put_append, List.take_append_drop]

/-- Composing two prefix replacement tables gives a prefix replacement table. -/
theorem Table.comp (h : Table f) (k : Table g) : Table (f ∘ g) := by
  apply (k.refine h).imp
  rintro w ⟨v, hv, t, ht⟩
  exact ⟨t, by rw [Function.comp_assoc, hv, ht]⟩

/-- The preimage of a patch under a prefix replacement table is a patch. -/
theorem Patch.preimage (h : Patch U) (k : Table f) : Patch (f ⁻¹' U) := by
  apply (k.refine h).imp
  rintro w ⟨v, hv, a | a⟩
  · left
    rw [← hv, Set.range_comp] at a
    exact Set.image_subset_iff.mp a
  · right
    rw [← hv, Set.range_comp] at a
    exact Set.image_subset_iff.mp a

/-- The range of a prefix replacement table is a patch. -/
theorem Table.patch (h : Table f) : Patch (R f) := by
  have k : Fine (fun w ↦ Patch (R (f ∘ put w))) := by
    apply Fine.imp h
    rintro w ⟨v, hv⟩
    rw [hv]
    exact patch_put v
  apply k.root
  intro u a b
  rw [put_append, ← Function.comp_assoc] at a b
  rw [split_range]
  exact a.union b

/-- For distinct natural numbers `x` and `y`, some binary cylinder contains `x` but not `y`. -/
theorem separate (x y : ℕ) (hne : x ≠ y) : ∃ u, x ∈ R (put u) ∧ y ∉ R (put u) := by
  cases x using Nat.bitCasesOn
  rename_i b z
  cases y using Nat.bitCasesOn
  rename_i c t
  by_cases bc : b = c
  · subst c
    have ne : z ≠ t := fun h ↦ hne (congrArg _ h)
    have lt : z + t < Nat.bit b z + Nat.bit b t := by rw [Nat.bit_val, Nat.bit_val]; omega
    obtain ⟨u, ⟨a, ha⟩, hu⟩ := separate z t ne
    exact ⟨b :: u, ⟨a, congrArg (Nat.bit b) ha⟩,
      fun ⟨k, hk⟩ ↦ hu ⟨k, (bit_eq.mp hk).2⟩⟩
  · exact ⟨[b], ⟨z, rfl⟩, fun ⟨_, h⟩ ↦ bc (bit_eq.mp h).1⟩
termination_by x + y

private theorem combine (f g : ℕ ↪ ℕ) (hf : Table f) (hg : Table g)
    (hd : Disjoint (R f) (R g)) : ∃ e : ℕ ↪ ℕ, Table e ∧ R e = R f ∪ R g := by
  let e : ℕ → ℕ := fun x ↦ Nat.bitCasesOn (motive := fun _ ↦ ℕ) x fun b ↦ cond b g f
  have left (x : ℕ) : e (Nat.bit false x) = f x := Nat.bitCasesOn_bit _ _ _
  have right (x : ℕ) : e (Nat.bit true x) = g x := Nat.bitCasesOn_bit _ _ _
  have hi : Function.Injective e := by
    intro x y h
    cases x using Nat.bitCasesOn
    rename_i b z
    cases y using Nat.bitCasesOn
    rename_i c t
    cases b <;> cases c <;> simp only [left, right] at h
    · rw [f.injective h]
    · exact (Set.disjoint_range_iff.mp hd z t h).elim
    · exact (Set.disjoint_range_iff.mp hd t z h.symm).elim
    · rw [g.injective h]
  refine ⟨⟨_, hi⟩, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := Fine.and hf hg
    refine ⟨n + 1, ?_⟩
    rintro (_ | ⟨b, w⟩) hw
    · simp at hw
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hn w (by simpa using hw)
    cases b
    · exact ⟨u, (funext fun x ↦ left (put w x)).trans hu⟩
    · exact ⟨v, (funext fun x ↦ right (put w x)).trans hv⟩
  · exact (split_range e).trans (by
      rw [show e ∘ Nat.bit false = f from funext left, show e ∘ Nat.bit true = g from funext right])

private def Charted (U : Set ℕ) := U = ∅ ∨ ∃ e : ℕ ↪ ℕ, Table e ∧ R e = U

private theorem Charted.union (h : Charted U) (k : Charted V) (hd : Disjoint U V) :
    Charted (U ∪ V) := by
  rcases h with rfl | ⟨f, hf, rfl⟩
  · simpa using k
  rcases k with rfl | ⟨g, hg, rfl⟩
  · rw [Set.union_empty]
    exact .inr ⟨f, hf, rfl⟩
  exact .inr (combine f g hf hg hd)

/-- Every nonempty patch is the range of an injective prefix replacement table. -/
theorem Patch.chart (h : Patch U) (hu : U.Nonempty) :
    ∃ e : ℕ ↪ ℕ, Table e ∧ R e = U := by
  have k : Fine (fun w ↦ Charted (R (put w) ∩ U)) := by
    apply Fine.imp h
    rintro w (hw | hw)
    · exact .inr ⟨⟨_, put_inj w⟩, table_put w, (Set.inter_eq_self_of_subset_left hw).symm⟩
    · exact .inl (Set.eq_empty_of_forall_notMem fun _ hx ↦ hw hx.1 hx.2)
  have root : Charted (R (put []) ∩ U) := by
    apply k.root
    intro u a b
    rw [put_append] at a b
    rw [split_range, Set.union_inter_distrib_right]
    exact a.union b ((halves (put_inj u)).mono Set.inter_subset_left Set.inter_subset_left)
  rw [put, Set.range_id, Set.univ_inter] at root
  exact root.resolve_left hu.ne_empty

end MathlibExt.GroupTheory.PrefixPerm
