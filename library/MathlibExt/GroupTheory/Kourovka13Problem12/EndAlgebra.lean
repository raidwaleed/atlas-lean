/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Incident
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Almost invariant subsets of a group modulo finite sets
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u

variable {G : Type u} [Group G]

attribute [local instance] normalConj

/- Every right translation moves only finitely many members out of this set. -/
def AlmostInvariant (A : Set G) : Prop := ∀ g : G, {x | x ∈ A ∧ x * g ∉ A}.Finite

namespace AlmostInvariant

variable {A B : Set G}

/- The empty set is almost invariant. -/
theorem empty : AlmostInvariant (∅ : Set G) := fun _ => Set.finite_empty.subset fun _ h => h.1

/- The whole group is almost invariant. -/
private theorem univ : AlmostInvariant (Set.univ : Set G) :=
  fun _ => Set.finite_empty.subset fun _ h => h.2 trivial

/- The complement of an almost invariant set is almost invariant. -/
theorem compl (h : AlmostInvariant A) : AlmostInvariant Aᶜ := by
  intro g
  refine ((h g⁻¹).preimage (f := (· * g)) (mul_left_injective g).injOn).subset ?_
  rintro x ⟨h₁, h₂⟩
  exact ⟨not_not.mp h₂, by simpa using h₁⟩

/- The intersection of two almost invariant sets is almost invariant. -/
theorem inter (hA : AlmostInvariant A) (hB : AlmostInvariant B) : AlmostInvariant (A ∩ B) := by
  intro g
  refine ((hA g).union (hB g)).subset ?_
  rintro x ⟨⟨h₁, h₂⟩, h₃⟩
  by_cases h : x * g ∈ A
  · exact Or.inr ⟨h₂, fun h' => h₃ ⟨h, h'⟩⟩
  · exact Or.inl ⟨h₁, h⟩

/- The union of two almost invariant sets is almost invariant. -/
theorem union (hA : AlmostInvariant A) (hB : AlmostInvariant B) : AlmostInvariant (A ∪ B) := by
  intro g
  refine ((hA g).union (hB g)).subset ?_
  rintro x ⟨h₁ | h₁, h₂⟩
  · exact Or.inl ⟨h₁, fun h => h₂ (Or.inl h)⟩
  · exact Or.inr ⟨h₁, fun h => h₂ (Or.inr h)⟩

/- A left translate of an almost invariant set is almost invariant. -/
theorem translate (g : G) (h : AlmostInvariant A) :
    AlmostInvariant ((fun x => g⁻¹ * x) ⁻¹' A) := by
  intro k
  refine ((h k).preimage (f := fun x => g⁻¹ * x) (mul_right_injective _).injOn).subset ?_
  rintro x ⟨h₁, h₂⟩
  exact ⟨h₁, by simpa [mul_assoc] using h₂⟩

/- The image of an almost invariant set under an automorphism is almost invariant. -/
theorem image (φ : MulAut G) (h : AlmostInvariant A) :
    AlmostInvariant ((fun x => φ⁻¹ x) ⁻¹' A) := by
  intro k
  refine ((h (φ⁻¹ k)).preimage (f := fun x => φ⁻¹ x) (φ⁻¹ : MulAut G).injective.injOn).subset ?_
  rintro x ⟨h₁, h₂⟩
  exact ⟨h₁, by simpa only [Set.mem_preimage, map_mul] using h₂⟩

/- A right translate of an almost invariant set differs from it by a finite set. -/
theorem symmDiff_finite (h : AlmostInvariant A) (g : G) :
    ({x | x ∈ A ∧ x * g ∉ A} ∪ {x | x ∉ A ∧ x * g ∈ A}).Finite :=
  (h g).union ((h.compl g).subset fun _ hx => ⟨hx.1, fun h' => h' hx.2⟩)

end AlmostInvariant

/- Almost invariant sets are identified if they differ by finitely many points. -/
def endSetoid (G : Type u) [Group G] : Setoid {A : Set G // AlmostInvariant A} where
  r A B := (A.val \ B.val).Finite ∧ (B.val \ A.val).Finite
  iseqv :=
    { refl A := by simp
      symm h := ⟨h.2, h.1⟩
      trans {A B C} h k :=
        ⟨(h.1.union k.1).subset fun x hx => by
            by_cases hb : x ∈ B.val
            · exact Or.inr ⟨hb, hx.2⟩
            · exact Or.inl ⟨hx.1, hb⟩,
          (h.2.union k.2).subset fun x hx => by
            by_cases hb : x ∈ B.val
            · exact Or.inl ⟨hb, hx.2⟩
            · exact Or.inr ⟨hx.1, hb⟩⟩ }

/- The Boolean algebra of almost invariant subsets of a group modulo finite sets. -/
def EndAlg (G : Type u) [Group G] : Type u := Quotient (endSetoid G)

namespace EndAlg

/- The class of an almost invariant set. -/
def mk (A : Set G) (h : AlmostInvariant A) : EndAlg G := Quotient.mk (endSetoid G) ⟨A, h⟩

/- To prove a statement for all classes it suffices to prove it for classes of sets. -/
theorem ind {p : EndAlg G → Prop} (h : ∀ A hA, p (mk A hA)) (a : EndAlg G) : p a :=
  Quotient.inductionOn a fun A => h A.val A.property

/- Every class is the class of an almost invariant set. -/
theorem exists_rep (a : EndAlg G) : ∃ A hA, mk A hA = a := by
  induction a using ind with
  | h A hA => exact ⟨A, hA, rfl⟩

omit [Group G] in
private theorem finite_diff_mono {A A' B B' : Set G} (hA : (A' \ A).Finite) (hB : (B \ B').Finite)
    (h : (A \ B).Finite) : (A' \ B').Finite := by
  refine ((hA.union hB).union h).subset ?_
  rintro x ⟨h₁, h₂⟩
  by_cases ha : x ∈ A
  · by_cases hb : x ∈ B
    · exact Or.inl (Or.inr ⟨hb, h₂⟩)
    · exact Or.inr ⟨ha, hb⟩
  · exact Or.inl (Or.inl ⟨h₁, ha⟩)

/- Classes are ordered by inclusion up to finitely many points. -/
instance instLE : LE (EndAlg G) where
  le a b := Quotient.liftOn₂ a b (fun A B => (A.val \ B.val).Finite) (by
    rintro A B A' B' ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact propext ⟨finite_diff_mono h₂ h₃, finite_diff_mono h₁ h₄⟩)

/- The order on classes is inclusion up to finitely many points. -/
theorem mk_le_mk {A B : Set G} {hA : AlmostInvariant A} {hB : AlmostInvariant B} :
    mk A hA ≤ mk B hB ↔ (A \ B).Finite := Iff.rfl

/- Two classes agree when the sets differ by finitely many points. -/
theorem mk_eq_mk {A B : Set G} {hA : AlmostInvariant A} {hB : AlmostInvariant B} :
    mk A hA = mk B hB ↔ (A \ B).Finite ∧ (B \ A).Finite :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/- Inclusion up to finitely many points is a partial order on classes. -/
instance instPartialOrder : PartialOrder (EndAlg G) where
  le_refl a := by induction a using ind; simp [mk_le_mk]
  le_trans a b c := by
    induction a using ind with | h A hA => ?_
    induction b using ind with | h B hB => ?_
    induction c using ind with | h C hC => ?_
    intro h k
    exact ((endSetoid G).iseqv.refl ⟨A, hA⟩).1 |> fun h₀ => finite_diff_mono h₀ k h
  le_antisymm a b := by
    induction a using ind with | h A hA => ?_
    induction b using ind with | h B hB => ?_
    exact fun h k => mk_eq_mk.mpr ⟨h, k⟩

/- Inclusions of sets pass to classes. -/
private theorem subset_le {A B : Set G} {hA : AlmostInvariant A} {hB : AlmostInvariant B}
    (h : A ⊆ B) : mk A hA ≤ mk B hB := by
  rw [mk_le_mk, Set.sdiff_eq_empty.mpr h]; exact Set.finite_empty

/- The join of two classes is given by the union. -/
instance instMax : Max (EndAlg G) where
  max a b := Quotient.liftOn₂ a b (fun A B => mk (A.val ∪ B.val) (A.property.union B.property)) (by
    rintro A B A' B' ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    refine mk_eq_mk.mpr ⟨(h₁.union h₃).subset ?_, (h₂.union h₄).subset ?_⟩
    · rintro x ⟨h | h, h'⟩
      · exact Or.inl ⟨h, fun k => h' (Or.inl k)⟩
      · exact Or.inr ⟨h, fun k => h' (Or.inr k)⟩
    · rintro x ⟨h | h, h'⟩
      · exact Or.inl ⟨h, fun k => h' (Or.inl k)⟩
      · exact Or.inr ⟨h, fun k => h' (Or.inr k)⟩)

/- The meet of two classes is given by the intersection. -/
instance instMin : Min (EndAlg G) where
  min a b := Quotient.liftOn₂ a b (fun A B => mk (A.val ∩ B.val) (A.property.inter B.property)) (by
    rintro A B A' B' ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    refine mk_eq_mk.mpr ⟨(h₁.union h₃).subset ?_, (h₂.union h₄).subset ?_⟩
    · rintro x ⟨⟨h, k⟩, h'⟩
      by_cases ha : x ∈ A'.val
      · exact Or.inr ⟨k, fun hb => h' ⟨ha, hb⟩⟩
      · exact Or.inl ⟨h, ha⟩
    · rintro x ⟨⟨h, k⟩, h'⟩
      by_cases ha : x ∈ A.val
      · exact Or.inr ⟨k, fun hb => h' ⟨ha, hb⟩⟩
      · exact Or.inl ⟨h, ha⟩)

/- The complement of a class is given by the complement. -/
instance instCompl : Compl (EndAlg G) where
  compl a := Quotient.liftOn a (fun A => mk A.valᶜ A.property.compl) (by
    rintro A A' ⟨h₁, h₂⟩
    refine mk_eq_mk.mpr ⟨h₂.subset ?_, h₁.subset ?_⟩
    · exact fun x hx => ⟨not_not.mp hx.2, hx.1⟩
    · exact fun x hx => ⟨not_not.mp hx.2, hx.1⟩)

/- The largest class is that of the whole group. -/
instance instTop : Top (EndAlg G) := ⟨mk Set.univ (by exact AlmostInvariant.univ)⟩

/- The smallest class is that of the empty set. -/
instance instBot : Bot (EndAlg G) := ⟨mk ∅ .empty⟩

variable {A B : Set G} {hA : AlmostInvariant A} {hB : AlmostInvariant B}

/- The join of two classes is the class of the union. -/
theorem mk_sup_mk : mk A hA ⊔ mk B hB = mk (A ∪ B) (hA.union hB) := rfl

/- The meet of two classes is the class of the intersection. -/
theorem mk_inf_mk : mk A hA ⊓ mk B hB = mk (A ∩ B) (hA.inter hB) := rfl

/- The complement of a class is the class of the complement. -/
theorem compl_mk : (mk A hA)ᶜ = mk Aᶜ hA.compl := rfl

/- The smallest class is that of the empty set. -/
private theorem bot_def : (⊥ : EndAlg G) = mk ∅ .empty := rfl

/- Almost invariant sets modulo finite sets form a Boolean algebra. -/
instance instBooleanAlgebra : BooleanAlgebra (EndAlg G) where
  sup a b := a ⊔ b
  inf a b := a ⊓ b
  le_sup_left a b := by
    induction a using ind; induction b using ind
    exact subset_le Set.subset_union_left
  le_sup_right a b := by
    induction a using ind; induction b using ind
    exact subset_le Set.subset_union_right
  sup_le a b c := by
    induction a using ind; induction b using ind; induction c using ind
    intro h k
    rw [mk_sup_mk, mk_le_mk, Set.union_sdiff_distrib]
    exact Set.Finite.union h k
  inf_le_left a b := by
    induction a using ind; induction b using ind
    exact subset_le Set.inter_subset_left
  inf_le_right a b := by
    induction a using ind; induction b using ind
    exact subset_le Set.inter_subset_right
  le_inf a b c := by
    induction a using ind; induction b using ind; induction c using ind
    intro h k
    rw [mk_inf_mk, mk_le_mk, Set.sdiff_inter]
    exact Set.Finite.union h k
  le_sup_inf a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact subset_le (Set.union_inter_distrib_left _ _ _).ge
  inf_compl_le_bot a := by
    induction a using ind
    exact subset_le (Set.inter_compl_self _).le
  top_le_sup_compl a := by
    induction a using ind
    exact subset_le (Set.union_compl_self _).ge
  le_top a := by
    induction a using ind
    exact subset_le (Set.subset_univ _)
  bot_le a := by
    induction a using ind
    exact subset_le (Set.empty_subset _)

/- A class is zero exactly when the set is finite. -/
theorem mk_eq_bot : mk A hA = ⊥ ↔ A.Finite := by
  rw [bot_def, mk_eq_mk]
  simp

/- A class is the largest one exactly when the complement of the set is finite. -/
theorem mk_eq_top : mk A hA = ⊤ ↔ Aᶜ.Finite := by
  rw [← mk_eq_bot (hA := hA.compl), ← compl_mk, compl_eq_bot]

/- The action of the automorphism group. -/
instance instMulActionMulAut : MulAction (MulAut G) (EndAlg G) where
  smul φ a := Quotient.liftOn a (fun A => mk ((fun x => φ⁻¹ x) ⁻¹' A.val) (A.property.image φ)) (by
    rintro A A' ⟨h₁, h₂⟩
    exact mk_eq_mk.mpr ⟨h₁.preimage (φ⁻¹ : MulAut G).injective.injOn,
      h₂.preimage (φ⁻¹ : MulAut G).injective.injOn⟩)
  one_smul a := by induction a using ind; rfl
  mul_smul φ ψ a := by
    induction a using ind with | h A hA => ?_
    change mk _ _ = mk _ _
    congr 1

/- The action of the group by left translations. -/
instance instMulAction : MulAction G (EndAlg G) where
  smul g a := Quotient.liftOn a (fun A =>
      mk ((fun x => g⁻¹ * x) ⁻¹' A.val) (A.property.translate g)) (by
    rintro A A' ⟨h₁, h₂⟩
    exact mk_eq_mk.mpr ⟨h₁.preimage (mul_right_injective _).injOn,
      h₂.preimage (mul_right_injective _).injOn⟩)
  one_smul a := by
    induction a using ind with | h A hA => ?_
    change mk _ _ = mk _ _
    congr 1
    ext x
    simp
  mul_smul g h a := by
    induction a using ind with | h A hA => ?_
    change mk _ _ = mk _ _
    congr 1
    ext x
    simp [mul_assoc]

/- A translate of a class is the class of the translate. -/
theorem smul_mk (g : G) : g • mk A hA = mk ((fun x => g⁻¹ * x) ⁻¹' A) (hA.translate g) := rfl

/- The image of a class under an automorphism is the class of the image. -/
theorem aut_smul_mk (φ : MulAut G) :
    φ • mk A hA = mk ((fun x => φ⁻¹ x) ⁻¹' A) (hA.image φ) := rfl

/- Translations preserve meets. -/
theorem smul_inf (g : G) (a b : EndAlg G) : g • (a ⊓ b) = g • a ⊓ g • b := by
  induction a using ind; induction b using ind; rfl

/- Translations preserve complements. -/
theorem smul_compl (g : G) (a : EndAlg G) : g • aᶜ = (g • a)ᶜ := by
  induction a using ind; rfl

/- Translations fix the zero class. -/
private theorem smul_bot (g : G) : g • (⊥ : EndAlg G) = ⊥ := rfl

/- Translations fix the largest class. -/
private theorem smul_top (g : G) : g • (⊤ : EndAlg G) = ⊤ := rfl

/- Automorphisms preserve meets. -/
theorem aut_smul_inf (φ : MulAut G) (a b : EndAlg G) : φ • (a ⊓ b) = φ • a ⊓ φ • b := by
  induction a using ind; induction b using ind; rfl

/- Automorphisms preserve complements. -/
theorem aut_smul_compl (φ : MulAut G) (a : EndAlg G) : φ • aᶜ = (φ • a)ᶜ := by
  induction a using ind; rfl

/- Automorphisms fix the zero class. -/
private theorem aut_smul_bot (φ : MulAut G) : φ • (⊥ : EndAlg G) = ⊥ := rfl

/- Automorphisms fix the largest class. -/
private theorem aut_smul_top (φ : MulAut G) : φ • (⊤ : EndAlg G) = ⊤ := rfl

/- A translate of a class is zero exactly when the class is. -/
theorem smul_eq_bot {g : G} {a : EndAlg G} : g • a = ⊥ ↔ a = ⊥ :=
  ⟨fun h => MulAction.injective g (h.trans (smul_bot g).symm), fun h => h ▸ smul_bot g⟩

/- A translate of a class is the largest class exactly when the class is. -/
theorem smul_eq_top {g : G} {a : EndAlg G} : g • a = ⊤ ↔ a = ⊤ :=
  ⟨fun h => MulAction.injective g (h.trans (smul_top g).symm), fun h => h ▸ smul_top g⟩

/- The image of a class under an automorphism is zero exactly when the class is. -/
private theorem aut_smul_eq_bot {φ : MulAut G} {a : EndAlg G} : φ • a = ⊥ ↔ a = ⊥ :=
  ⟨fun h => MulAction.injective φ (h.trans (aut_smul_bot φ).symm), fun h => h ▸ aut_smul_bot φ⟩

/- The image of a class under an automorphism is the largest class exactly when the class is. -/
private theorem aut_smul_eq_top {φ : MulAut G} {a : EndAlg G} : φ • a = ⊤ ↔ a = ⊤ :=
  ⟨fun h => MulAction.injective φ (h.trans (aut_smul_top φ).symm), fun h => h ▸ aut_smul_top φ⟩

/- Translations preserve and reflect the order. -/
theorem smul_le_smul_iff {g : G} {a b : EndAlg G} : g • a ≤ g • b ↔ a ≤ b := by
  rw [← inf_eq_left, ← smul_inf, (MulAction.injective g).eq_iff, inf_eq_left]

/- Automorphisms preserve and reflect the order. -/
theorem aut_smul_le_smul_iff {φ : MulAut G} {a b : EndAlg G} : φ • a ≤ φ • b ↔ a ≤ b := by
  rw [← inf_eq_left, ← aut_smul_inf, (MulAction.injective φ).eq_iff, inf_eq_left]

/- Automorphisms intertwine left translations. -/
theorem aut_smul_smul (φ : MulAut G) (g : G) (a : EndAlg G) : φ • g • a = φ g • φ • a := by
  induction a using ind with | h A hA => ?_
  change mk _ _ = mk _ _
  congr 1
  ext x
  simp

/- An inner automorphism acts as a left translation. -/
theorem conj_smul (g : G) (a : EndAlg G) : MulAut.conj g • a = g • a := by
  induction a using ind with | h A hA => ?_
  rw [aut_smul_mk, smul_mk, mk_eq_mk]
  have h := (hA.translate g).symmDiff_finite g
  have e (x : G) : (MulAut.conj g)⁻¹ x = g⁻¹ * (x * g) := by
    rw [← map_inv, MulAut.conj_apply, inv_inv, mul_assoc]
  constructor
  · refine h.subset ?_
    rintro x ⟨h₁, h₂⟩
    exact Or.inr ⟨h₂, by simpa only [Set.mem_preimage, e] using h₁⟩
  · refine h.subset ?_
    rintro x ⟨h₁, h₂⟩
    exact Or.inl ⟨h₁, by simpa only [Set.mem_preimage, e] using h₂⟩

/- Nested classes: one of the four intersections of them and their complements is zero. -/
def Nested (a b : EndAlg G) : Prop := a ≤ b ∨ a ≤ bᶜ ∨ aᶜ ≤ b ∨ aᶜ ≤ bᶜ

namespace Nested

variable {a b : EndAlg G}

/- Every class is nested with itself. -/
theorem refl (a : EndAlg G) : Nested a a := Or.inl le_rfl

/- Nestedness is symmetric. -/
theorem symm (h : Nested a b) : Nested b a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (compl_le_compl h)))
  · exact Or.inr (Or.inl (le_compl_comm.mp h))
  · exact Or.inr (Or.inr (Or.inl (compl_le_iff_compl_le.mp h)))
  · exact Or.inl (compl_le_compl_iff_le.mp h)

/- Nestedness is symmetric, as an equivalence. -/
theorem comm : Nested a b ↔ Nested b a := ⟨symm, symm⟩

/- Replacing the first class by its complement does not change nestedness. -/
theorem compl_left : Nested aᶜ b ↔ Nested a b := by
  unfold Nested
  rw [compl_compl]
  tauto

/- Replacing the second class by its complement does not change nestedness. -/
theorem compl_right : Nested a bᶜ ↔ Nested a b := by
  unfold Nested
  rw [compl_compl]
  tauto

/- Translations preserve and reflect nestedness. -/
theorem smul_iff (g : G) : Nested (g • a) (g • b) ↔ Nested a b := by
  unfold Nested
  simp only [← smul_compl, smul_le_smul_iff]

/- Automorphisms preserve and reflect nestedness. -/
private theorem aut_smul_iff (φ : MulAut G) : Nested (φ • a) (φ • b) ↔ Nested a b := by
  unfold Nested
  simp only [← aut_smul_compl, aut_smul_le_smul_iff]

end Nested

/- The translates of a class and of its complement. -/
def family (a : EndAlg G) : Set (EndAlg G) := {b | ∃ g : G, b = g • a ∨ b = g • aᶜ}

/- A class belongs to its family. -/
private theorem mem_family_self (a : EndAlg G) : a ∈ family a := ⟨1, Or.inl (one_smul _ _).symm⟩

/- The family of a class is closed under complements. -/
private theorem compl_mem_family {a b : EndAlg G} (h : b ∈ family a) : bᶜ ∈ family a := by
  obtain ⟨g, rfl | rfl⟩ := h
  · exact ⟨g, Or.inr (smul_compl _ _).symm⟩
  · exact ⟨g, Or.inl (by rw [smul_compl, compl_compl])⟩

/- The family of a class is closed under translations. -/
private theorem smul_mem_family {a b : EndAlg G} (g : G) (h : b ∈ family a) : g • b ∈ family a := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact ⟨g * k, Or.inl (mul_smul _ _ _).symm⟩
  · exact ⟨g * k, Or.inr (mul_smul _ _ _).symm⟩

/- Every member of a family has the same family. -/
private theorem family_eq {a b : EndAlg G} (h : b ∈ family a) : family b = family a := by
  have sub {a b : EndAlg G} (h : b ∈ family a) : family b ⊆ family a := by
    rintro _ ⟨g, rfl | rfl⟩
    · exact smul_mem_family g h
    · exact smul_mem_family g (compl_mem_family h)
  refine (sub h).antisymm (sub ?_)
  obtain ⟨g, rfl | rfl⟩ := h
  · exact ⟨g⁻¹, Or.inl (inv_smul_smul _ _).symm⟩
  · exact ⟨g⁻¹, Or.inr (by rw [smul_compl, inv_smul_smul, compl_compl])⟩

/- Automorphisms map families to families. -/
private theorem image_family (φ : MulAut G) (a : EndAlg G) :
    (fun b => φ • b) '' family a = family (φ • a) := by
  ext b
  constructor
  · rintro ⟨_, ⟨g, rfl | rfl⟩, rfl⟩
    · exact ⟨φ g, Or.inl (aut_smul_smul _ _ _)⟩
    · exact ⟨φ g, Or.inr (by rw [← aut_smul_compl]; exact aut_smul_smul _ _ _)⟩
  · rintro ⟨g, rfl | rfl⟩
    · exact ⟨φ⁻¹ g • a, ⟨_, Or.inl rfl⟩, by
        change φ • φ⁻¹ g • a = _
        rw [aut_smul_smul, MulAut.apply_inv_self]⟩
    · exact ⟨φ⁻¹ g • aᶜ, ⟨_, Or.inr rfl⟩, by
        change φ • φ⁻¹ g • aᶜ = _
        rw [aut_smul_smul, MulAut.apply_inv_self, aut_smul_compl]⟩

end EndAlg

open EndAlg

/- A class defines a splitting if it is nontrivial and nested with all its translates. -/
structure IsCut (a : EndAlg G) : Prop where
  ne_bot : a ≠ ⊥
  ne_top : a ≠ ⊤
  nested : ∀ g : G, Nested a (g • a)

/- Splittings are nested families of translates of a nontrivial class and its complement. -/
def FinSplitting (G : Type u) [Group G] : Type u :=
  {s : Set (EndAlg G) // ∃ a, IsCut a ∧ s = family a}

namespace IsCut

variable {a b : EndAlg G}

/- The complement of a cut is a cut. -/
theorem compl (h : IsCut a) : IsCut aᶜ :=
  ⟨fun e => h.ne_top (compl_eq_bot.mp e), fun e => h.ne_bot (compl_eq_top.mp e), fun g => by
    rw [smul_compl, Nested.compl_left, Nested.compl_right]; exact h.nested g⟩

/- A translate of a cut is a cut. -/
private theorem smul (h : IsCut a) (g : G) : IsCut (g • a) :=
  ⟨fun e => h.ne_bot (smul_eq_bot.mp e), fun e => h.ne_top (smul_eq_top.mp e), fun k => by
    rw [← Nested.smul_iff g⁻¹, inv_smul_smul, ← mul_smul, ← mul_smul]; exact h.nested _⟩

/- The image of a cut under an automorphism is a cut. -/
private theorem aut_smul (h : IsCut a) (φ : MulAut G) : IsCut (φ • a) :=
  ⟨fun e => h.ne_bot (aut_smul_eq_bot.mp e), fun e => h.ne_top (aut_smul_eq_top.mp e), fun k => by
    have e : k • φ • a = φ • φ⁻¹ k • a := by rw [aut_smul_smul, MulAut.apply_inv_self]
    rw [e, Nested.aut_smul_iff]
    exact h.nested _⟩

/- Every member of the family of a cut is a cut. -/
private theorem of_mem (h : IsCut a) (hb : b ∈ family a) : IsCut b := by
  obtain ⟨g, rfl | rfl⟩ := hb
  · exact h.smul g
  · exact h.compl.smul g

/- The splitting defined by a class. -/
def splitting (h : IsCut a) : FinSplitting G := ⟨family a, a, h, rfl⟩

end IsCut

namespace FinSplitting

/- The members of a splitting. -/
instance instMembershipEndAlg : Membership (EndAlg G) (FinSplitting G) := ⟨fun s a => a ∈ s.val⟩

/- Membership in a splitting is membership in the underlying family. -/
theorem mem_def {s : FinSplitting G} {a : EndAlg G} : a ∈ s ↔ a ∈ s.val := Iff.rfl

/- Every splitting has a member. -/
theorem exists_mem (s : FinSplitting G) : ∃ a, a ∈ s := by
  obtain ⟨_, a, _, rfl⟩ := s
  exact ⟨a, mem_family_self a⟩

variable {s t : FinSplitting G} {a b : EndAlg G}

/- Every member of a splitting is a cut. -/
theorem isCut (h : a ∈ s) : IsCut a := by
  obtain ⟨_, b, hb, rfl⟩ := s
  exact hb.of_mem h

/- A splitting is the family of each of its members. -/
theorem eq_family (h : a ∈ s) : s.val = family a := by
  obtain ⟨_, b, hb, rfl⟩ := s
  exact (family_eq h).symm

/- Two splittings with a common member are equal. -/
theorem eq_of_mem (hs : a ∈ s) (ht : a ∈ t) : s = t :=
  Subtype.ext ((eq_family hs).trans (eq_family ht).symm)

/- A splitting is closed under translations. -/
theorem smul_mem (g : G) (h : a ∈ s) : g • a ∈ s := by
  obtain ⟨_, b, hb, rfl⟩ := s
  exact smul_mem_family g h

/- A splitting is closed under complements. -/
theorem compl_mem (h : a ∈ s) : aᶜ ∈ s := by
  obtain ⟨_, b, hb, rfl⟩ := s
  exact compl_mem_family h

/- A cut belongs to the splitting it defines. -/
theorem mem_splitting (h : IsCut a) : a ∈ h.splitting := mem_family_self a

/- Members of a splitting are pairwise nested. -/
theorem nested (ha : a ∈ s) (hb : b ∈ s) : Nested a b := by
  have h := isCut ha
  rw [mem_def, eq_family ha] at hb
  obtain ⟨g, rfl | rfl⟩ := hb
  · exact h.nested g
  · rw [smul_compl, Nested.compl_right]; exact h.nested g

/- Splittings are compatible if every member of one is nested with every member of the other. -/
def Compat (s t : FinSplitting G) : Prop := ∀ a ∈ s, ∀ b ∈ t, Nested a b

/- Every splitting is compatible with itself. -/
theorem Compat.refl (s : FinSplitting G) : Compat s s := fun _ ha _ hb => nested ha hb

/- Compatibility is symmetric. -/
theorem Compat.symm (h : Compat s t) : Compat t s := fun a ha b hb => (h b hb a ha).symm

/- Compatibility can be tested with one member of each splitting. -/
theorem compat_iff (ha : a ∈ s) (hb : b ∈ t) : Compat s t ↔ ∀ g : G, Nested (g • a) b := by
  refine ⟨fun h g => h _ (smul_mem g ha) _ hb, fun h x hx y hy => ?_⟩
  rw [mem_def, eq_family ha] at hx
  rw [mem_def, eq_family hb] at hy
  have key (g k : G) : Nested (g • a) (k • b) := by
    rw [← Nested.smul_iff k⁻¹, inv_smul_smul, ← mul_smul]
    exact h _
  obtain ⟨g, rfl | rfl⟩ := hx <;> obtain ⟨k, rfl | rfl⟩ := hy
  · exact key g k
  · rw [smul_compl, Nested.compl_right]; exact key g k
  · rw [smul_compl, Nested.compl_left]; exact key g k
  · rw [smul_compl, smul_compl, Nested.compl_left, Nested.compl_right]; exact key g k

/- Automorphisms act on splittings. -/
instance instMulActionMulAut : MulAction (MulAut G) (FinSplitting G) where
  smul φ s := ⟨(fun b => φ • b) '' s.val, by
    obtain ⟨_, a, ha, rfl⟩ := s
    exact ⟨φ • a, ha.aut_smul φ, image_family φ a⟩⟩
  one_smul s := by
    apply Subtype.ext
    change (fun b => (1 : MulAut G) • b) '' s.val = s.val
    simp only [one_smul, Set.image_id']
  mul_smul φ ψ s := by
    apply Subtype.ext
    change (fun b => (φ * ψ) • b) '' s.val = (fun b => φ • b) '' ((fun b => ψ • b) '' s.val)
    simp only [mul_smul, Set.image_image]

/- The members of the image of a splitting under an automorphism. -/
theorem mem_aut_smul {φ : MulAut G} : a ∈ φ • s ↔ φ⁻¹ • a ∈ s := by
  change a ∈ (fun b => φ • b) '' s.val ↔ _
  constructor
  · rintro ⟨b, hb, rfl⟩
    change φ⁻¹ • φ • b ∈ s
    rwa [inv_smul_smul]
  · exact fun h => ⟨_, h, smul_inv_smul _ _⟩

/- Automorphisms map members of a splitting to members of its image. -/
theorem aut_smul_mem {φ : MulAut G} (h : a ∈ s) : φ • a ∈ φ • s := by
  rwa [mem_aut_smul, inv_smul_smul]

/- Inner automorphisms act trivially on splittings. -/
private theorem conj_smul (g : G) (s : FinSplitting G) : MulAut.conj g • s = s := by
  obtain ⟨a, ha⟩ := s.exists_mem
  refine eq_of_mem (aut_smul_mem ha) ?_
  rw [EndAlg.conj_smul]
  exact smul_mem g ha

/- The action of outer automorphisms on splittings, as a homomorphism to permutations. -/
def outerHom (G : Type u) [Group G] : Outer G →* Equiv.Perm (FinSplitting G) :=
  QuotientGroup.lift _ (MulAction.toPermHom (MulAut G) (FinSplitting G)) (by
    rintro _ ⟨g, rfl⟩
    ext1 s
    exact conj_smul g s)

/- Outer automorphisms act on splittings. -/
instance instMulActionOuter : MulAction (Outer G) (FinSplitting G) :=
  MulAction.compHom _ (outerHom G)

/- The class of an automorphism acts on splittings as the automorphism. -/
theorem outer_mk_smul (φ : MulAut G) (s : FinSplitting G) :
    (QuotientGroup.mk φ : Outer G) • s = φ • s := rfl

/- Compatibility is invariant under automorphisms. -/
private theorem compat_aut_smul (φ : MulAut G) : Compat (φ • s) (φ • t) ↔ Compat s t := by
  constructor
  · intro h a ha b hb
    exact (Nested.aut_smul_iff φ).mp (h _ (aut_smul_mem ha) _ (aut_smul_mem hb))
  · intro h a ha b hb
    exact (Nested.aut_smul_iff φ⁻¹).mp (h _ (mem_aut_smul.mp ha) _ (mem_aut_smul.mp hb))

/- Compatibility is invariant under outer automorphisms. -/
theorem compat_outer_smul (φ : Outer G) : Compat (φ • s) (φ • t) ↔ Compat s t := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective φ
  exact compat_aut_smul φ

end FinSplitting

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
