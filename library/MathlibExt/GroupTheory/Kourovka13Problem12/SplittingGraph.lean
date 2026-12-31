/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.SurgeryRank
public import MathlibExt.GroupTheory.Kourovka13Problem12.RelativeAction

/-!
# The graph of compatible splittings
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {G : Type u} [Group G] {ι : Type*} [LinearOrder ι]

open EndAlg

namespace FinSplitting

variable {s t x y z : FinSplitting G} {a b : EndAlg G}

/- The members of two compatible splittings form a nested family. -/
private theorem union_isNestedFamily (h : Compat s t) : IsNestedFamily (s.val ∪ t.val) where
  compl := by
    rintro a (ha | ha)
    · exact Or.inl (compl_mem (s := s) ha)
    · exact Or.inr (compl_mem (s := t) ha)
  smul := by
    rintro g a (ha | ha)
    · exact Or.inl (smul_mem (s := s) g ha)
    · exact Or.inr (smul_mem (s := t) g ha)
  nested := by
    rintro a (ha | ha) b (hb | hb)
    · exact nested (s := s) ha hb
    · exact h a ha b hb
    · exact (h b hb a ha).symm
    · exact nested (s := t) ha hb

/- The rank of a splitting, for a rank of classes. -/
noncomputable def rank (r : EndAlg G → ι) (s : FinSplitting G) : ι := r s.exists_mem.choose

variable {r : EndAlg G → ι}

/- The rank of a splitting is the rank of each of its members. -/
theorem rank_eq (hr : IsSurgeryRank r) (h : a ∈ s) : rank r s = r a := by
  have hc : s.exists_mem.choose ∈ family a := by
    rw [← eq_family h]
    exact s.exists_mem.choose_spec
  obtain ⟨g, he | he⟩ := hc
  · exact (congrArg r he).trans (hr.smul g a)
  · exact (congrArg r he).trans ((hr.smul g _).trans (hr.compl a))

/- Finitely many members of a splitting cross a given class. -/
theorem crossing_finite (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite)
    (s : FinSplitting G) (b : EndAlg G) : {z | z ∈ s ∧ ¬ Nested z b}.Finite := by
  obtain ⟨a, ha⟩ := s.exists_mem
  refine (((hfin a b).image (fun g => g • a)).union
    ((hfin a b).image (fun g => g • aᶜ))).subset ?_
  rintro z ⟨hz, hn⟩
  rw [mem_def, eq_family ha] at hz
  obtain ⟨g, rfl | rfl⟩ := hz
  · exact Or.inl ⟨g, hn, rfl⟩
  · refine Or.inr ⟨g, ?_, rfl⟩
    rwa [smul_compl, Nested.compl_left] at hn

/- Surgery of two compatible splittings along a third one. -/
private theorem exists_surgery (hr : IsSurgeryRank r)
    (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite)
    (h : Compat s t) (hx : ¬ (Compat s x ∧ Compat t x)) (hb : b ∈ x) :
    ∃ z a c, a ∈ s.val ∪ t.val ∧ ¬ Nested a b ∧ c ∈ z ∧ (c = a ⊓ b ∨ c = a ⊓ bᶜ) ∧
      Compat s z ∧ Compat t z ∧ (∀ y, Compat s y → Compat t y → Compat x y → Compat z y) ∧
      rank r z ≤ max (r a) (rank r x) ∧ (rank r x < r a → rank r z < r a) := by
  have hU := union_isNestedFamily h
  have hne : ∃ z ∈ s.val ∪ t.val, ¬ Nested z b := by
    by_contra hcon
    push Not at hcon
    apply hx
    obtain ⟨a, ha⟩ := s.exists_mem
    obtain ⟨a', ha'⟩ := t.exists_mem
    exact ⟨(compat_iff ha hb).mpr fun g => hcon _ (Or.inl (smul_mem (s := s) g ha)),
      (compat_iff ha' hb).mpr fun g => hcon _ (Or.inr (smul_mem (s := t) g ha'))⟩
  have hcr : {z | z ∈ s.val ∪ t.val ∧ ¬ Nested z b}.Finite := by
    refine ((crossing_finite hfin s b).union (crossing_finite hfin t b)).subset ?_
    rintro z ⟨hz | hz, hn⟩
    · exact Or.inl ⟨hz, hn⟩
    · exact Or.inr ⟨hz, hn⟩
  obtain ⟨a, ha, hab, b', hb', hc, hn, hle, hlt⟩ := hr.surgery _ b hU (isCut hb).nested
    (fun a _ => hfin a b) hcr hne
  have hb'' : b' ∈ x := by
    rcases hb' with rfl | rfl
    · exact hb
    · exact compl_mem hb
  have hab' : ¬ Nested a b' := by
    rcases hb' with rfl | rfl
    · exact hab
    · rwa [Nested.compl_right]
  refine ⟨hc.splitting, a, _, ha, hab, mem_splitting hc, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hb' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨d, hd⟩ := s.exists_mem
    exact (compat_iff hd (mem_splitting hc)).mpr fun g => hn _ (Or.inl (smul_mem (s := s) g hd))
  · obtain ⟨d, hd⟩ := t.exists_mem
    exact (compat_iff hd (mem_splitting hc)).mpr fun g => hn _ (Or.inr (smul_mem (s := t) g hd))
  · intro y h₁ h₂ h₃
    apply Compat.symm
    obtain ⟨d, hd⟩ := y.exists_mem
    refine (compat_iff hd (mem_splitting hc)).mpr fun g => Nested.inf hab' ?_ ?_
    · rcases ha with ha | ha
      · exact (h₁ a ha _ (smul_mem g hd)).symm
      · exact (h₂ a ha _ (smul_mem g hd)).symm
    · exact (h₃ b' hb'' _ (smul_mem g hd)).symm
  · rw [rank_eq hr (mem_splitting hc), rank_eq hr hb]
    exact ⟨hle, hlt⟩

/- The number of translates of a class crossing another class. -/
private noncomputable def crossing (a b : EndAlg G) : ℕ := {g : G | ¬ Nested (g • a) b}.ncard

private theorem crossing_eq (ha : a ∈ s) {a' : EndAlg G} (ha' : a' ∈ s) (b : EndAlg G) :
    crossing a' b = crossing a b := by
  rw [mem_def, eq_family ha] at ha'
  have key (k : G) : crossing (k • a) b = crossing a b := by
    have he : {g : G | ¬ Nested (g • k • a) b} = (· * k) ⁻¹' {g : G | ¬ Nested (g • a) b} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, mul_smul]
    rw [crossing, he, Set.ncard_preimage_of_injective_subset_range (mul_left_injective k)
      (by rw [(mul_right_surjective k).range_eq]; exact Set.subset_univ _), crossing]
  obtain ⟨k, rfl | rfl⟩ := ha'
  · exact key k
  · rw [← key k]
    unfold crossing
    simp only [smul_compl, Nested.compl_left]

/- Splittings in a set closed under surgery are connected inside this set. -/
private theorem connected_of_surgery (hr : IsSurgeryRank r)
    (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite) (P : FinSplitting G → Prop)
    (hP : ∀ y z c, P y → P z → (∀ w, Compat y w → Compat z w → Compat c w) →
      rank r c ≤ max (rank r y) (rank r z) → P c)
    (hy : P y) (hz : P z) :
    Relation.ReflTransGen (fun a b => Compat a b ∧ P b) y z := by
  obtain ⟨a, ha⟩ := y.exists_mem
  obtain ⟨b, hb⟩ := z.exists_mem
  induction hn : crossing a b using Nat.strong_induction_on generalizing y a with
  | ind n ih =>
    by_cases hc : Compat y z
    · exact .single ⟨hc, hz⟩
    obtain ⟨c, a', d, ha', hab, hd, hd', h₁, -, h₂, h₃, -⟩ :=
      exists_surgery hr hfin (Compat.refl y) (x := z) (fun h => hc h.1) hb
    have ha' : a' ∈ y := ha'.elim id id
    have hPc : P c := hP y z c hy hz (fun w h₄ h₅ => h₂ w h₄ h₄ h₅) (by rwa [rank_eq hr ha'])
    refine Relation.ReflTransGen.head ⟨h₁, hPc⟩ (ih _ ?_ hPc d hd rfl)
    rw [← hn, crossing_eq ha' ha b]
    refine Set.ncard_lt_ncard ⟨fun g hg hn => hg ?_, fun h => ?_⟩ (hfin a' b)
    · rcases hd' with rfl | rfl
      · rw [smul_inf]
        exact (Nested.inf (by rwa [Nested.smul_iff]) hn.symm ((isCut hb).nested g)).symm
      · rw [smul_inf]
        refine (Nested.inf (by rwa [Nested.smul_iff, Nested.compl_right]) hn.symm ?_).symm
        rw [smul_compl, Nested.compl_right]
        exact (isCut hb).nested g
    · refine h (a := 1) (by simpa using hab) ?_
      rw [one_smul]
      rcases hd' with rfl | rfl
      · exact Or.inl inf_le_right
      · exact Or.inr (Or.inl inf_le_right)

/- Compatible splittings of the same rank have a common compatible splitting of smaller rank if
there is any splitting of smaller rank. -/
private theorem exists_lower (hr : IsSurgeryRank r)
    (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite) (h : Compat s t)
    (he : rank r s = rank r t) (hx : rank r x < rank r s) :
    ∃ z, Compat z s ∧ Compat z t ∧ rank r z < rank r s := by
  by_cases hc : Compat s x ∧ Compat t x
  · exact ⟨x, hc.1.symm, hc.2.symm, hx⟩
  obtain ⟨b, hb⟩ := x.exists_mem
  obtain ⟨z, a, c, ha, -, -, -, h₁, h₂, -, -, h₃⟩ := exists_surgery hr hfin h hc hb
  have ha' : r a = rank r s := by
    rcases ha with ha | ha
    · exact (rank_eq hr (s := s) ha).symm
    · rw [he]; exact (rank_eq hr (s := t) ha).symm
  rw [ha'] at h₃
  exact ⟨z, h₁.symm, h₂.symm, h₃ hx⟩

/- The compatible splittings of smaller rank are connected among themselves. -/
private theorem link_connected (hr : IsSurgeryRank r)
    (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite)
    (hy : Compat y x) (hy' : rank r y < rank r x) (hz : Compat z x)
    (hz' : rank r z < rank r x) :
    Relation.ReflTransGen (fun a b => Compat a b ∧ Compat b x ∧ rank r b < rank r x) y z :=
  connected_of_surgery hr hfin (fun w => Compat w x ∧ rank r w < rank r x)
    (fun _ _ _ hy hz h hle => ⟨h x hy.1 hz.1, hle.trans_lt (max_lt hy.2 hz.2)⟩)
    ⟨hy, hy'⟩ ⟨hz, hz'⟩

/- Splittings whose rank lies in a given lower set are connected among themselves. -/
theorem lowerSet_connected (hr : IsSurgeryRank r)
    (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite) {I : Set ι}
    (hI : IsLowerSet I) (hs : rank r s ∈ I) (ht : rank r t ∈ I) :
    Relation.ReflTransGen (fun a b => Compat a b ∧ rank r b ∈ I) s t := by
  refine connected_of_surgery hr hfin (fun w => rank r w ∈ I) (fun y z c hy hz _ hle => ?_) hs ht
  rcases le_max_iff.mp hle with h | h
  · exact hI h hy
  · exact hI h hz

/- The splittings of minimal rank. -/
def minimal (r : EndAlg G → ι) : Set (FinSplitting G) := {s | ∀ t, rank r s ≤ rank r t}

omit [Group G] [LinearOrder ι] in
private theorem lift_path {X Y : Type*} {φ : X → Y} (hφ : Function.Injective φ)
    {R : Y → Y → Prop} (hR : ∀ a b, R a b → b ∈ Set.range φ) {y z : X}
    (h : Relation.ReflTransGen R (φ y) (φ z)) :
    Relation.ReflTransGen (fun a b => R (φ a) (φ b)) y z := by
  have key {b : Y} (h : Relation.ReflTransGen R (φ y) b) :
      ∃ x, φ x = b ∧ Relation.ReflTransGen (fun a b => R (φ a) (φ b)) y x := by
    induction h with
    | refl => exact ⟨y, rfl, .refl⟩
    | tail _ hb ih =>
      obtain ⟨x, rfl, hx⟩ := ih
      obtain ⟨x', rfl⟩ := hR _ _ hb
      exact ⟨x', rfl, hx.tail hb⟩
  obtain ⟨x, hx, h'⟩ := key h
  exact hφ hx ▸ h'

section Integrable

variable {A : Type u} [Group A] {X : Type v} [MulAction A X] (C : ActionComplex A X)
  {φ : X → FinSplitting G} {I : Set ι}

/- For a surgery rank with finite crossing, a compatibility complex indexed by the splittings
in a lower set of ranks admits descent above the rank of any chosen vertex `x₀`. -/
private noncomputable def descentAbove (hr : IsSurgeryRank r)
    (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite) (hφ : Function.Injective φ)
    (hC : ∀ x y, C.R x y ↔ Compat (φ x) (φ y)) (hI : IsLowerSet I)
    (hrange : ∀ s, s ∈ Set.range φ ↔ rank r s ∈ I) (x₀ : X) :
    C.DescentAbove (rank r (φ x₀)) where
  rank x := rank r (φ x)
  horizontal x y hx hxy he _ := by
    obtain ⟨z, h₁, h₂, h₃⟩ := exists_lower hr hfin ((hC x y).mp hxy) he hx
    obtain ⟨z, rfl⟩ := (hrange z).mpr (hI h₃.le ((hrange _).mp ⟨x, rfl⟩))
    exact ⟨z, (hC _ _).mpr h₁, (hC _ _).mpr h₂, h₃⟩
  link x y z _ hy hy' hz hz' := by
    have h := lift_path hφ (fun a b h => (hrange b).mpr
      (hI h.2.2.le ((hrange _).mp ⟨x, rfl⟩)))
      (link_connected hr hfin ((hC _ _).mp hy) hy' ((hC _ _).mp hz) hz')
    exact Relation.ReflTransGen.mono
      (r := fun a b => Compat (φ a) (φ b) ∧ Compat (φ b) (φ x) ∧ rank r (φ b) < rank r (φ x))
      (fun a b h => ⟨(hC _ _).mpr h.1, (hC _ _).mpr h.2.1, h.2.2⟩) _ _ h

/- If there are finitely many splittings of minimal rank, then an action complex formed by the
splittings whose rank lies in a lower set is integrable relative to a finite set. -/
theorem exists_integrableRelativeTo_of_rank [WellFoundedLT ι] (hr : IsSurgeryRank r)
    (hfin : ∀ a b : EndAlg G, {g : G | ¬ Nested (g • a) b}.Finite) (hφ : Function.Injective φ)
    (hC : ∀ x y, C.R x y ↔ Compat (φ x) (φ y)) (hI : IsLowerSet I)
    (hrange : ∀ s, s ∈ Set.range φ ↔ rank r s ∈ I) (hmin : (minimal r).Finite) :
    C.IntegrableRelativeTo (φ ⁻¹' minimal r) ∧ (φ ⁻¹' minimal r).Finite := by
  refine ⟨?_, hmin.preimage hφ.injOn⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact fun B _ w _ _ => ⟨fun _ => 1, fun x => (hX.false x).elim⟩
  obtain ⟨x₀, -, hx₀⟩ := (InvImage.wf (fun x : X => rank r (φ x)) wellFounded_lt).has_min
    Set.univ Set.univ_nonempty
  refine (descentAbove C hr hfin hφ hC hI hrange x₀).integrable fun x hx t => ?_
  by_contra ht
  have hlt : rank r t < rank r (φ x₀) := (not_le.mp ht).trans_le hx
  obtain ⟨y, rfl⟩ := (hrange t).mpr (hI hlt.le ((hrange _).mp ⟨x₀, rfl⟩))
  exact hx₀ y trivial hlt

end Integrable

end FinSplitting

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
