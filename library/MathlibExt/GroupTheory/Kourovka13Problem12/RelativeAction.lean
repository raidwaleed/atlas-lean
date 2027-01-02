/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Action
import Mathlib.Algebra.Group.Action.Sum

/-!
# Finite presentation from integrability relative to finitely many vertices
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.ActionComplex

open MulAction Sum Relation

universe u v

variable {A : Type u} [Group A] {X : Type v} [MulAction A X] (C : ActionComplex A X)

/- Flat labellings with a potential on the subgraph induced by `S` have a potential
on the whole graph. -/
def IntegrableRelativeTo (S : Set X) : Prop :=
  ∀ (B : Type u) [Group B] (w : X → X → B),
    (∀ x y z, C.R x y → C.R y z → C.R x z → w x y * w y z = w x z) →
    (∃ v : X → B, ∀ x ∈ S, ∀ y ∈ S, C.R x y → v x * w x y = v y) →
      ∃ v : X → B, ∀ x y, C.R x y → v x * w x y = v y

/- Above `n₀`, every horizontal edge between distinct vertices admits a common lower
neighbour, and the lower neighbours of each vertex are connected in its lower link. -/
structure DescentAbove {ι : Type*} [LinearOrder ι] (n₀ : ι) where
  rank : X → ι
  horizontal : ∀ x y, n₀ < rank x → C.R x y → rank x = rank y → x ≠ y →
    ∃ z, C.R z x ∧ C.R z y ∧ rank z < rank x
  link : ∀ x y z, n₀ < rank x → C.R y x → rank y < rank x → C.R z x → rank z < rank x →
    ReflTransGen (fun a b => C.R a b ∧ C.R b x ∧ rank b < rank x) y z

private theorem mulLoop {B : Type u} [Group B] {w : X → X → B}
    (hw : ∀ x y z, C.R x y → C.R y z → C.R x z → w x y * w y z = w x z)
    (x : X) (b : B) : b * w x x = b :=
  mul_right_cancel (b := w x x) (by rw [mul_assoc, hw _ _ _ (C.refl _) (C.refl _) (C.refl _)])

private def Linked (p : X) (U : Set X) : Prop :=
  ∀ P : X → Prop, P p → (∀ x ∈ U, ∀ y ∈ U, C.R x y → P x → P y) → ∀ x ∈ U, P x

private theorem hull (p : X) {S : Set X} (hS : S.Finite) :
    ∃ U : Set X, U.Finite ∧ p ∈ U ∧ S ⊆ U ∧ C.Linked p U := by
  have path (x : X) : ∃ U : Set X, U.Finite ∧ x ∈ U ∧ C.Linked p U := by
    induction C.connected p x with
    | refl =>
      exact ⟨{p}, Set.finite_singleton _, rfl, fun _ h _ _ hx => (Set.mem_singleton_iff.mp hx) ▸ h⟩
    | @tail y z _ hy ih =>
      obtain ⟨U, hu, hmem, hl⟩ := ih
      refine ⟨insert z U, hu.insert _, Or.inl rfl, ?_⟩
      intro P hp step
      have h := hl P hp fun a ha b hb => step a (Or.inr ha) b (Or.inr hb)
      rintro a (rfl | ha)
      · exact step y (Or.inr hmem) _ (Or.inl rfl) hy (h _ hmem)
      · exact h a ha
  choose T ht hm hl using path
  let U := insert p (⋃ x ∈ S, T x)
  have sub (x) (hx : x ∈ S) : T x ⊆ U := fun _ h => Or.inr (Set.mem_iUnion₂.mpr ⟨_, hx, h⟩)
  refine ⟨U, (hS.biUnion fun x _ => ht x).insert _, Or.inl rfl, fun x hx => sub x hx (hm x), ?_⟩
  rintro P hp step y (rfl | hy)
  · exact hp
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
  exact hl x P hp (fun a ha b hb => step a (sub x hx ha) b (sub x hx hb)) y hy

-- Cone off every translate of the finite connected hull, using a free orbit of cone points.
private def coneRel (U : Set X) : X ⊕ A → X ⊕ A → Prop
  | inl x, inl y => C.R x y
  | inl x, inr g | inr g, inl x => g⁻¹ • x ∈ U
  | inr g, inr h => g = h

private theorem coneSymm (U : Set X) : ∀ a b, C.coneRel U a b → C.coneRel U b a := by
  rintro (x | g) (y | h) hxy
  · exact C.symm _ _ hxy
  · exact hxy
  · exact hxy
  · exact Eq.symm hxy

private theorem coneFinite {U : Set X} (hu : U.Finite) :
    ∃ S : Set (X ⊕ A), S.Finite ∧ ∀ x y z, C.coneRel U x y → C.coneRel U y z →
      C.coneRel U x z → ∃ g : A, g • x ∈ S ∧ g • y ∈ S ∧ g • z ∈ S := by
  obtain ⟨T, ht, hc⟩ := C.finite
  let S : Set (X ⊕ A) := insert (inr 1) (inl '' (U ∪ T))
  have norm (g : A) (x) (h : C.coneRel U (inr g) x) : g⁻¹ • x ∈ S := by
    cases x with
    | inl x => exact Or.inr ⟨_, Or.inl h, rfl⟩
    | inr k =>
      change g = k at h
      subst k
      exact Or.inl (congrArg inr (inv_mul_cancel g))
  have center (g : A) : g⁻¹ • (inr g : X ⊕ A) ∈ S := norm g _ rfl
  refine ⟨S, ((hu.union ht).image _).insert _, ?_⟩
  intro x y z hxy hyz hxz
  rcases x with x | g
  · rcases y with y | g
    · rcases z with z | g
      · obtain ⟨k, hx, hy, hz⟩ := hc x y z hxy hyz hxz
        exact ⟨k, Or.inr ⟨_, Or.inr hx, rfl⟩, Or.inr ⟨_, Or.inr hy, rfl⟩,
          Or.inr ⟨_, Or.inr hz, rfl⟩⟩
      · exact ⟨g⁻¹, norm g _ hxz, norm g _ hyz, center g⟩
    · exact ⟨g⁻¹, norm g _ hxy, center g, norm g _ hyz⟩
  · exact ⟨g⁻¹, center g, norm g _ hxy, norm g _ hxz⟩

private theorem coneConnected {U : Set X} {p : X} (hp : p ∈ U) :
    ∀ x y, ReflTransGen (C.coneRel U) x y := by
  have h (x y : X) : ReflTransGen (C.coneRel U) (inl x) (inl y) := by
    induction C.connected x y with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail he
  have join (g : A) : C.coneRel U (inr g) (inl (g • p)) := by
    change g⁻¹ • g • p ∈ U
    rwa [inv_smul_smul]
  rintro (x | g) (y | k)
  · exact h x y
  · exact (h x _).tail (join k)
  · exact (h _ y).head (join g)
  · exact ((h (g • p) (k • p)).tail (C.coneSymm U _ _ (join k))).head (join g)

private theorem stabLeft (x : X) : stabilizer A (inl x : X ⊕ A) = stabilizer A x := by
  ext g
  simp [mem_stabilizer_iff]

private theorem stabRight (g : A) : stabilizer A (inr g : X ⊕ A) = ⊥ := by
  ext k
  simp [mem_stabilizer_iff]

private def cone {U : Set X} (hu : U.Finite) {p : X} (hp : p ∈ U) : ActionComplex A (X ⊕ A) where
  R := C.coneRel U
  refl := by
    rintro (x | g)
    · exact C.refl _
    · rfl
  symm := C.coneSymm U
  invariant := by
    rintro k (x | g) (y | h) he
    · exact C.invariant k _ _ he
    · simpa [coneRel, mul_smul] using he
    · simpa [coneRel, mul_smul] using he
    · exact congrArg (k * ·) he
  connected := C.coneConnected hp
  finite := C.coneFinite hu
  edge := by
    rintro (x | g) (y | h) he
    · rw [stabLeft, stabLeft]; exact C.edge _ _ he
    · rw [stabRight, inf_bot_eq]; infer_instance
    · rw [stabRight, bot_inf_eq]; infer_instance
    · rw [stabRight, bot_inf_eq]; infer_instance

/- For a nonempty action complex with finitely presented vertex stabilizers, integrability
relative to a finite set suffices for finite presentability of the acting group. -/
theorem finitelyPresented_of_relative [Nonempty X] {S : Set X} (hS : S.Finite)
    (hC : C.IntegrableRelativeTo S)
    (hV : ∀ x : X, Group.IsFinitelyPresented (stabilizer A x)) : Group.IsFinitelyPresented A := by
  obtain ⟨U, hu, hp, hs, hl⟩ := C.hull (Classical.arbitrary X) hS
  let p := Classical.arbitrary X
  let K := C.cone hu hp
  have spoke (g : A) (x : X) (hx : x ∈ U) : K.R (inr g) (inl (g • x)) := by
    change g⁻¹ • g • x ∈ U
    rwa [inv_smul_smul]
  apply K.finitelyPresented
  · intro B _ w hw
    have hs₁ (x) (hx : x ∈ S) : K.R (inr 1) (inl x) := by
      simpa using spoke 1 x (hs hx)
    obtain ⟨v, hv⟩ := hC B (fun x y => w (inl x) (inl y))
      (fun x y z => hw (inl x) (inl y) (inl z))
      ⟨fun x => w (inr 1) (inl x), fun x hx y hy h => hw _ _ _ (hs₁ x hx) h (hs₁ y hy)⟩
    let b (g : A) := v (g • p) * w (inl (g • p)) (inr g)
    have hb (g : A) (x : X) (hx : K.R (inr g) (inl x)) : b g * w (inr g) (inl x) = v x := by
      have h : ∀ y ∈ U, b g * w (inr g) (inl (g • y)) = v (g • y) := by
        apply hl
        · have he := spoke g p hp
          unfold b
          rw [mul_assoc, hw _ _ _ (K.symm _ _ he) he (K.refl _)]
          exact hv _ _ (C.refl _)
        intro a ha c hc hac ih
        have he := C.invariant g a c hac
        rw [← hw _ _ (inl (g • c)) (spoke g a ha) he (spoke g c hc), ← mul_assoc, ih]
        exact hv _ _ he
      simpa using h (g⁻¹ • x) hx
    refine ⟨Sum.elim v b, ?_⟩
    rintro (x | g) (y | k) h
    · exact hv x y h
    · change v x * w (inl x) (inr k) = b k
      rw [← hb k x h, mul_assoc, hw _ _ _ (K.symm _ _ h) h (K.refl _)]
      exact K.mulLoop hw _ _
    · exact hb g y h
    · change g = k at h
      subst k
      exact K.mulLoop hw _ _
  · rintro (x | g)
    · rw [stabLeft]; exact hV x
    · rw [stabRight]; infer_instance

variable {C} {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {n₀ : ι}

private noncomputable def DescentAbove.extend (D : C.DescentAbove n₀) {B : Type u} [Group B]
    (v₀ : X → B) (w : X → X → B) : X → B := by
  classical
  exact (InvImage.wf D.rank wellFounded_lt).fix (C := fun _ => B) fun x rec =>
    if D.rank x ≤ n₀ then v₀ x else
      if h : ∃ y, C.R y x ∧ D.rank y < D.rank x then
        rec h.choose h.choose_spec.2 * w h.choose x else 1

/- With a well-founded linear order of ranks, peak reduction above a cutoff gives
integrability relative to every set containing the initial sublevel. -/
theorem DescentAbove.integrable (D : C.DescentAbove n₀) {S : Set X}
    (hS : ∀ x, D.rank x ≤ n₀ → x ∈ S) : C.IntegrableRelativeTo S := by
  intro B _ w hw hv₀
  obtain ⟨v₀, hv₀⟩ := hv₀
  let v := D.extend v₀ w
  have consistent (n : ι) : ∀ a b, D.rank a ≤ n → D.rank b ≤ n → C.R a b →
      v a * w a b = v b := by
    have wf : WellFounded ((· < ·) : ι → ι → Prop) := wellFounded_lt
    induction n using wf.induction with
    | h n ih =>
      rcases le_or_gt n n₀ with hn | hn
      · intro a b ha hb hab
        have base (x) (hx : D.rank x ≤ n) : v x = v₀ x := by
          unfold v
          rw [extend, WellFounded.fix_eq, ite_eq_left (hx.trans hn)]
        rw [base a ha, base b hb]
        exact hv₀ a (hS _ (ha.trans hn)) b (hS _ (hb.trans hn)) hab
      have below (a b) (ha : D.rank a < n) (hb : D.rank b < n) :=
        ih (max (D.rank a) (D.rank b)) (max_lt ha hb) a b (le_max_left _ _) (le_max_right _ _)
      have up (a b) (ha : D.rank a < n) (hb : D.rank b = n) (hab : C.R a b) :
          v a * w a b = v b := by
        have high := hn.trans_eq hb.symm
        have h : ∃ y, C.R y b ∧ D.rank y < D.rank b := ⟨a, hab, ha.trans_eq hb.symm⟩
        have path := D.link b h.choose a high h.choose_spec.1 h.choose_spec.2 hab
          (ha.trans_eq hb.symm)
        have follow (z) (hz : ReflTransGen
            (fun x y => C.R x y ∧ C.R y b ∧ D.rank y < D.rank b) h.choose z) :
            C.R z b ∧ D.rank z < n ∧ v z * w z b = v b := by
          induction hz with
          | refl =>
            refine ⟨h.choose_spec.1, h.choose_spec.2.trans_eq hb, ?_⟩
            change _ = D.extend v₀ w b
            rw [extend, WellFounded.fix_eq, ite_eq_right high.not_ge, dite_eq_left h]
            rfl
          | @tail y z _ step hy =>
            have hz := step.2.2.trans_eq hb
            refine ⟨step.2.1, hz, ?_⟩
            rw [← below y z hy.2.1 hz step.1, mul_assoc, hw _ _ _ step.1 step.2.1 hy.1]
            exact hy.2.2
        exact (follow a path).2.2
      intro a b ha hb hab
      rcases ha.eq_or_lt with ha | ha <;> rcases hb.eq_or_lt with hb | hb
      · by_cases he : a = b
        · subst b; exact C.mulLoop hw _ _
        obtain ⟨z, hza, hzb, hz⟩ := D.horizontal a b (hn.trans_eq ha.symm) hab
          (ha.trans hb.symm) he
        rw [← up z a (hz.trans_eq ha) ha hza, mul_assoc, hw _ _ _ hza hab hzb]
        exact up z b (hz.trans_eq ha) hb hzb
      · have hba := C.symm _ _ hab
        rw [← up b a hb ha hba, mul_assoc, hw _ _ _ hba hab (C.refl b)]
        exact C.mulLoop hw b _
      · exact up a b ha hb hab
      · exact below a b ha hb hab
  exact ⟨v, fun a b => consistent _ a b (le_max_left _ _) (le_max_right _ _)⟩

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.ActionComplex
