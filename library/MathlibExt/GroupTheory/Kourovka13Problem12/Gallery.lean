/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Charts
import Mathlib.Tactic.Group

/-!
# Edge cocycles on a group complex
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Filter Subgroup

universe u

variable {A : Type u} [Group A] {I : Type*}

/- The labelled edges form the triangles used to fill loops. -/
def Triangle (E : I → I → Set A) (i j k : I) (a b : A) : Prop :=
  a ∈ E i j ∧ b ∈ E j k ∧ a * b ∈ E i k

/- Transition labels between translates of a connected family of vertices with stabilizers `V i`.
The labels generate the group. They lie in finitely many double cosets of the vertex groups, with
finitely generated edge stabilizers, and form finitely many triangles up to the vertex groups. -/
structure Gallery (A : Type u) [Group A] (I : Type*) where
  V : I → Subgroup A
  E : I → I → Set A
  connected : ∀ i j : I, Relation.ReflTransGen (fun a b => (1 : A) ∈ E a b) i j
  spans : closure {a | ∃ i j, a ∈ E i j} = ⊤
  edges : ∀ i j, Charts (V i) (V j) (E i j)
  faces : ∀ i j k, ∃ R : Set (A × A), R.Finite ∧
    ∀ a b, Triangle E i j k a b → ∃ t ∈ R, Triangle E i j k t.1 t.2 ∧
      ∃ (l : V i) (m : V j) (r : V k),
        a = l.val * t.1 * m.val⁻¹ ∧ b = m.val * t.2 * r.val⁻¹

namespace Gallery

variable (T : Gallery A I)

/- Vertices are marked translates, so multiple vertices can denote the same point of the
original complex. -/
def Adj (x y : A × I) : Prop := x.1⁻¹ * y.1 ∈ T.E x.2 y.2

/- Every flat group-valued labelling comes from labels on the vertices. -/
def Integrable : Prop :=
  ∀ (B : Type u) [Group B] (w : A × I → A × I → B),
    (∀ x y z, T.Adj x y → T.Adj y z → T.Adj x z → w x y * w y z = w x z) →
      ∃ v : A × I → B, ∀ x y, T.Adj x y → v x * w x y = v y

/- In an integrable gallery, transition labels which are trivial at the identity and multiplicative
along triangles come from a homomorphism. -/
private theorem integrate (hT : T.Integrable) {B : Type u} [Group B]
    (w : I → I → A → B) (h₁ : ∀ i j, 1 ∈ T.E i j → w i j 1 = 1)
    (hw : ∀ i j k a b, Triangle T.E i j k a b → w i j a * w j k b = w i k (a * b)) :
    ∃ F : A →* B, ∀ i j a, a ∈ T.E i j → F a = w i j a := by
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨1, fun i => isEmptyElim i⟩
  let W (x y : A × I) := w x.2 y.2 (x.1⁻¹ * y.1)
  have hW (x y z : A × I) (h : T.Adj x y) (h' : T.Adj y z) (h'' : T.Adj x z) :
      W x y * W y z = W x z := by
    have he : x.1⁻¹ * y.1 * (y.1⁻¹ * z.1) = x.1⁻¹ * z.1 := by group
    exact (hw _ _ _ _ _ ⟨h, h', he.symm ▸ h''⟩).trans (congrArg (w _ _) he)
  obtain ⟨v, hv⟩ := hT B W hW
  let i₀ := Classical.arbitrary I
  let b (x : A) := v (x, i₀)
  have hb (x : A) (i : I) : v (x, i) = b x := by
    have h := T.connected i₀ i
    induction h with
    | refl => rfl
    | @tail j k _ hj ih =>
      have ha : T.Adj (x, j) (x, k) := by simpa [Adj] using hj
      have hh := hv _ _ ha
      simpa [W, h₁ j k hj, ih] using hh.symm
  have shift (x a : A) (i j : I) (ha : a ∈ T.E i j) : b x * w i j a = b (x * a) := by
    have h : T.Adj (x, i) (x * a, j) := by simpa [Adj] using ha
    simpa only [W, hb, inv_mul_cancel_left] using hv _ _ h
  let F (x : A) := (b 1)⁻¹ * b x
  have he (i j : I) (a : A) (ha : a ∈ T.E i j) : F a = w i j a := by
    rw [show F a = _ from rfl, inv_mul_eq_iff_eq_mul, shift _ _ i j ha, one_mul]
  have hp (a : A) : ∀ x, F (x * a) = F x * F a := by
    have ha : a ∈ closure {a | ∃ i j, a ∈ T.E i j} := T.spans ▸ mem_top _
    induction ha using closure_induction with
    | mem a ha =>
      obtain ⟨i, j, hij⟩ := ha
      intro x
      rw [he i j a hij]
      simp only [F, mul_assoc, shift x _ i j hij]
    | one => simp [F]
    | mul a b _ _ ha hb => intro x; rw [← mul_assoc, hb, ha, hb, mul_assoc]
    | inv a _ ha =>
      have hi := ha a⁻¹
      rw [inv_mul_cancel, show F 1 = 1 by simp [F]] at hi
      intro x
      apply mul_right_cancel (b := F a)
      rw [← ha, inv_mul_cancel_right, mul_assoc, ← hi, mul_one]
  exact ⟨⟨⟨F, by simp [F]⟩, fun x y => hp y x⟩, he⟩

/- The group of a finite gallery is finitely generated when its vertex groups are finitely
presented. -/
private theorem fg [Finite I] (hV : ∀ i, Group.IsFinitelyPresented (T.V i)) : Group.FG A := by
  classical
  have hv (i : I) : ∃ s : Set A, closure s = T.V i ∧ s.Finite := by
    obtain ⟨n, f, hf, _⟩ := (hV i).out
    exact (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective hf))
  choose S hS hs using hv
  let R := (⋃ i, S i) ∪ (⋃ i, ⋃ j, (T.edges i j).reps)
  refine Group.fg_iff.mpr ⟨R, ?_, (Set.finite_iUnion hs).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (T.edges i j).finite)⟩
  have hsub (i : I) : T.V i ≤ closure R := by
    rw [← hS, closure_le]
    exact fun _ hx => subset_closure (Or.inl (Set.mem_iUnion.mpr ⟨_, hx⟩))
  rw [eq_top_iff, ← T.spans, closure_le]
  rintro a ⟨i, j, ha⟩
  obtain ⟨r, hr, x, y, rfl⟩ := (T.edges i j).cover a ha
  exact mul_mem (mul_mem (hsub _ x.property) (subset_closure
    (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hr⟩⟩)))) (inv_mem (hsub _ y.property))

section Correction

variable {J : Type u} {Q : J → Type u} [∀ j, Group (Q j)]
    {L : Filter J} {f : ∀ j, A → Q j}

/- Eventually every triangle equation holds, not just the equation of each fixed triangle. -/
private theorem flat (hf : EventuallyMul L f) (U : ∀ i : I, ∀ n : J, T.V i →* Q n)
    (W : I → I → ∀ n : J, A → Q n)
    (hw : ∀ i j a, a ∈ T.E i j → ∀ᶠ n in L, W i j n a = f n a)
    (hW : ∀ i j, ∀ᶠ n in L, ∀ x ∈ T.E i j, ∀ (a : T.V i) (b : T.V j),
      a.val * x * b.val⁻¹ ∈ T.E i j →
        W i j n (a.val * x * b.val⁻¹) = U i n a * W i j n x * (U j n b)⁻¹)
    (i j k : I) : ∀ᶠ n in L, ∀ a b, Triangle T.E i j k a b →
      W i j n a * W j k n b = W i k n (a * b) := by
  obtain ⟨R, hR, hcov⟩ := T.faces i j k
  let S := {t ∈ R | Triangle T.E i j k t.1 t.2}
  have hS : S.Finite := hR.subset fun t ht => ht.1
  have hs (t : A × A) (ht : t ∈ S) : ∀ᶠ n in L,
      W i j n t.1 * W j k n t.2 = W i k n (t.1 * t.2) := by
    obtain ⟨_, h₁, h₂, h₃⟩ := ht
    filter_upwards [hw i j _ h₁, hw j k _ h₂, hw i k _ h₃, hf t.1 t.2]
      with n ha hb hc he
    rw [ha, hb, hc, he]
  filter_upwards [hS.eventually_all.mpr hs, hW i j, hW j k, hW i k] with n hn h₁ h₂ h₃
  intro a b hab
  obtain ⟨t, ht, htri, l, m, r, rfl, rfl⟩ := hcov _ _ hab
  have he := hn t ⟨ht, htri⟩
  have eq : l.val * t.1 * m.val⁻¹ * (m.val * t.2 * r.val⁻¹) = l.val * (t.1 * t.2) * r.val⁻¹ := by
    group
  rw [h₁ _ htri.1 l m hab.1, h₂ _ htri.2.1 m r hab.2.1, eq,
    h₃ _ htri.2.2 l r (eq ▸ hab.2.2), ← he]
  group

/- If an integrable gallery has finitely many vertices and finitely presented vertex groups, the
acting group is finitely presented. -/
theorem finitelyPresented [Finite I] (hT : T.Integrable)
    (hV : ∀ i, Group.IsFinitelyPresented (T.V i)) : Group.IsFinitelyPresented A := by
  classical
  apply finitelyPresented_of_eventual_lift (T.fg hV)
  intro J Q _ L f hf
  have hv (i : I) : EventuallyMul L (fun n => fun g : T.V i => f n g.val) :=
    fun a b => hf a b
  choose U hu using fun i => (hv i).lift (hV i)
  choose W hw hW using fun i j => (T.edges i j).correct hf (hu i) (hu j)
  have h₁ (i j : I) : ∀ᶠ n in L, 1 ∈ T.E i j → W i j n 1 = 1 := by
    by_cases h : 1 ∈ T.E i j
    · filter_upwards [hw i j 1 h, hf.one] with n he hn using fun _ => he.trans hn
    · exact Eventually.of_forall fun _ ht => (h ht).elim
  have hF : ∀ᶠ n in L, ∃ F : A →* Q n, ∀ i j a, a ∈ T.E i j → F a = W i j n a := by
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h₁ i)),
      eventually_all.mpr (fun i => eventually_all.mpr fun j => eventually_all.mpr
        (T.flat hf U W hw hW i j))] with n h1 h2
    exact T.integrate hT (fun i j => W i j n) h1 h2
  let F (n) : A →* Q n := if h : ∃ F : A →* Q n, ∀ i j a, a ∈ T.E i j → F a = W i j n a
    then h.choose else 1
  refine ⟨F, fun a => ?_⟩
  have ha : a ∈ closure {a | ∃ i j, a ∈ T.E i j} := T.spans ▸ mem_top _
  induction ha using closure_induction with
  | mem a ha =>
    obtain ⟨i, j, hij⟩ := ha
    filter_upwards [hF, hw i j a hij] with n hn he
    rw [show F n = _ from dite_eq_left hn]
    exact (hn.choose_spec i j a hij).trans he
  | one => filter_upwards [hf.one] with n h using (map_one (F n)).trans h.symm
  | mul a b _ _ ha hb =>
    filter_upwards [ha, hb, hf a b] with n h₁ h₂ h₃
    rw [map_mul, h₁, h₂, h₃]
  | inv a _ ha =>
    filter_upwards [ha, hf.inv a] with n h₁ h₂
    rw [map_inv, h₁, h₂]

end Correction

end Gallery

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
