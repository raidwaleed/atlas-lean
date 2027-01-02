/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Realization
import Mathlib.Tactic.Group

/-!
# Lifting outer automorphisms to a tree

Automorphisms preserving a graph of groups were studied by H. Bass and R. Jiang, *Automorphism
groups of tree actions and of graphs of groups*, J. Pure Appl. Algebra 112 (1996), and by G. Levitt,
*Automorphisms of hyperbolic groups and graphs of groups*, arXiv:math/0212088, Sections 2 to 4.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram.Realization

open Subgroup MulAction

universe u v

variable {G : Type u} [Group G] {T : Diagram G} {X : Type v} [MulAction G X]
  (R : T.Realization X)

attribute [local instance] normalConj

/- A lift which induces the identity on the labelled quotient. -/
private def Labelled (φ : MulAut G) : Prop :=
  ∃ f : X → X, Function.Injective f ∧ (∀ (g : G) x, f (g • x) = φ g • f x) ∧
    (∀ i, ∃ g : G, f (R.q i) = g • R.q i) ∧
    (∀ d, ∃ g : G, f (R.q (T.o d)) = g • R.q (T.o d) ∧
      f (T.t d • R.q (T.o (T.rev d))) = (g * T.t d) • R.q (T.o (T.rev d)))

/- Every chart gives a labelled lift. -/
private theorem labelled_of_chart (a : T.Chart) : R.Labelled a.φ := by
  have hv (i g) : (a.v i)⁻¹ * a.φ g * a.v i ∈ T.V i ↔ g ∈ T.V i := by
    refine ⟨?_, a.conjugate_mem i g⟩
    intro h
    obtain ⟨x, hx⟩ := (a.α i).surjective ⟨_, h⟩
    have e : x.val = g := by
      apply a.φ.injective
      rw [a.vert, hx]
      change a.v i * ((a.v i)⁻¹ * a.φ g * a.v i) * (a.v i)⁻¹ = _
      group
    exact e ▸ x.property
  obtain ⟨f, hi, hf, h⟩ := R.descend a.φ a.v hv
  have eq (i) : f (R.q i) = a.v i • R.q i := by simpa using h i 1
  refine ⟨f, hi, hf, fun i => ⟨_, eq i⟩, fun d => ⟨a.v (T.o d) * (a.p d).val⁻¹, ?_, ?_⟩⟩
  · rw [eq, R.orbit_eq, inv_mul_cancel_left]
    exact inv_mem (a.p d).property
  · rw [h, eq_comm, R.orbit_eq, a.transport]
    have he : (a.v (T.o d) * (a.p d).val⁻¹ * T.t d)⁻¹ *
        (a.v (T.o d) * ((a.p d).val⁻¹ * T.t d * (a.p (T.rev d)).val) *
          (a.v (T.o (T.rev d)))⁻¹ * a.v (T.o (T.rev d))) = (a.p (T.rev d)).val := by group
    rw [he]; exact Subtype.property _

/- If no oriented edge is fixed by reversal, every labelled lift comes from a chart. -/
private theorem chart_of_labelled (hn : ∀ d, T.rev d ≠ d) {φ : MulAut G} (h : R.Labelled φ) :
    ∃ a : T.Chart, a.φ = φ := by
  classical
  obtain ⟨f, hi, hf, hv, hd⟩ := h
  choose v hv using hv
  choose s hs ht using hd
  let ψ (i) := MulAut.conj (v i)⁻¹ * φ
  have hψ (i g) : ψ i g ∈ T.V i ↔ g ∈ T.V i := by
    have he : ψ i g • R.q i = R.q i ↔ g • R.q i = R.q i := by
      rw [← hi.eq_iff (a := g • R.q i) (b := R.q i), hf, hv]
      simp only [ψ, MulAut.mul_apply, MulAut.conj_apply, inv_inv, mul_smul, inv_smul_eq_iff]
    rwa [← R.stab, mem_stabilizer_iff, mem_stabilizer_iff]
  let α (i) : MulAut (T.V i) :=
    { toFun x := ⟨_, (hψ i x.val).mpr x.property⟩
      invFun x := ⟨(ψ i)⁻¹ x.val, (hψ _ _).mp (by rw [MulAut.apply_inv_self]; exact x.property)⟩
      left_inv x := Subtype.ext (MulAut.inv_apply_self _ _ _)
      right_inv x := Subtype.ext (MulAut.apply_inv_self _ _ _)
      map_mul' x y := Subtype.ext (map_mul (ψ i) x.val y.val) }
  let _ := Fintype.ofFinite T.D
  let e := Fintype.equivFin T.D
  let pos (d) := e d < e (T.rev d)
  have flip (d) : pos (T.rev d) ↔ ¬ pos d := by
    unfold pos
    rw [T.invol, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (fun h => hn d (e.injective h)))
  let m (d) := if pos d then s d else φ (T.t d) * s (T.rev d) * (T.t d)⁻¹
  have hm (d) : f (R.q (T.o d)) = m d • R.q (T.o d) := by
    unfold m
    split
    · exact hs d
    · have eq := ht (T.rev d)
      rw [T.invol, T.rev_t, hf, map_inv, inv_smul_eq_iff] at eq
      rwa [mul_assoc, mul_smul]
  have hm' (d) : φ (T.t d) * m (T.rev d) = m d * T.t d := by
    by_cases h : pos d
    · have h' : ¬ pos (T.rev d) := fun hh => (flip d).mp hh h
      simp only [m, h, h', ↓reduceIte, T.rev_t, map_inv]
      rw [T.invol d]; group
    · have h' := (flip _).mpr h
      simp only [m, h, h', ↓reduceIte]; group
  let p (d) : T.V (T.o d) :=
    ⟨(m d)⁻¹ * v (T.o d), (R.orbit_eq _ _ _).mp ((hm d).symm.trans (hv _))⟩
  refine ⟨⟨φ, v, α, p, ?_, ?_⟩, rfl⟩
  · intro i x
    change φ x.val = v i * ψ i x.val * (v i)⁻¹
    simp [ψ, mul_assoc]
  intro d
  simp only [p]
  calc
    _ = m d * T.t d * (m (T.rev d))⁻¹ := by rw [← hm', mul_inv_cancel_right]
    _ = _ := by group

/- The automorphisms induced at the base vertex by markings have labelled lifts. -/
private theorem labelled_based (a : T.Marks) : R.Labelled (R.rooted.free.based a) := by
  let h := R.rooted.free
  let v (i : T.I) := h.F a T.base i 1
  have eq (i j x) : h.based a x = v i * h.F a i j x * (v j)⁻¹ := by
    apply mul_right_cancel (b := v j)
    rw [inv_mul_cancel_right]
    change h.F a T.base T.base x * h.F a T.base j 1 = h.F a T.base i 1 * h.F a i j x
    rw [← (h.spec a).mul, ← (h.spec a).mul, mul_one, one_mul]
  refine R.labelled_of_chart ⟨h.based a, v, T.localAut a, T.label a, ?_, ?_⟩
  · intro i x; rw [eq i i, (h.spec a).vertex]
  intro d; rw [eq (T.o d) (T.o (T.rev d)), (h.spec a).transporter]

/- Orbit labels for the images of the chosen vertices and oriented edges. -/
private def HasCode (φ : MulAut G) (i : T.I → T.I) (e : T.D → T.D) : Prop :=
  ∃ f : X → X, Function.Bijective f ∧ (∀ (g : G) x, f (g • x) = φ g • f x) ∧
    (∀ j, ∃ g : G, f (R.q j) = g • R.q (i j)) ∧
    (∀ d, ∃ g : G, f (R.q (T.o d)) = g • R.q (T.o (e d)) ∧
      f (T.t d • R.q (T.o (T.rev d))) = (g * T.t (e d)) • R.q (T.o (T.rev (e d))))

/- A labelled lift has the identity code. -/
private theorem id_code {φ : MulAut G} (h : R.Labelled φ) : R.HasCode φ id id := by
  obtain ⟨f, hi, hf, hv, he⟩ := h
  refine ⟨f, ⟨hi, ?_⟩, hf, hv, he⟩
  intro x
  obtain ⟨i, g, rfl⟩ := R.vertex x
  obtain ⟨s, hs⟩ := hv i
  exact ⟨φ⁻¹ (g * s⁻¹) • R.q i, by rw [hf, hs, MulAut.apply_inv_self, ← mul_smul,
    inv_mul_cancel_right]⟩

/- Two automorphisms with lifts of the same code differ by an automorphism with a labelled lift. -/
private theorem same_code {φ ψ : MulAut G} {i : T.I → T.I} {e : T.D → T.D}
    (hφ : R.HasCode φ i e) (hψ : R.HasCode ψ i e) : R.Labelled (φ⁻¹ * ψ) := by
  classical
  obtain ⟨f, hbf, hf, hv, hd⟩ := hφ
  obtain ⟨g, hbg, hg, hu, hb⟩ := hψ
  let l := Function.surjInv hbf.surjective
  have hl (x : X) : f (l x) = x := Function.surjInv_eq _ x
  have hi : Function.Injective l :=
    Function.LeftInverse.injective (show Function.LeftInverse f l from hl)
  refine ⟨l ∘ g, hi.comp hbg.injective, ?_, ?_, ?_⟩
  · intro s x
    apply hbf.injective
    simp only [Function.comp_apply, hl, hg, hf, MulAut.mul_apply, MulAut.apply_inv_self]
  · intro j
    obtain ⟨a, ha⟩ := hv j
    obtain ⟨b, hbj⟩ := hu j
    refine ⟨φ⁻¹ (b * a⁻¹), hbf.injective ?_⟩
    rw [Function.comp_apply, hl, hbj, hf, ha, MulAut.apply_inv_self, ← mul_smul,
      inv_mul_cancel_right]
  intro d
  obtain ⟨a, ha, ha'⟩ := hd d
  obtain ⟨b, hbd, hbd'⟩ := hb d
  refine ⟨φ⁻¹ (b * a⁻¹), hbf.injective ?_, hbf.injective ?_⟩
  · rw [Function.comp_apply, hl, hbd, hf, ha, MulAut.apply_inv_self, ← mul_smul,
      inv_mul_cancel_right]
  rw [Function.comp_apply, hl, hbd', mul_smul (φ⁻¹ _), hf, ha', MulAut.apply_inv_self,
    ← mul_smul, ← mul_assoc, inv_mul_cancel_right]

/- A class preserving each labelled orbit. -/
private def pure : Subgroup (Outer G) := by
  let S := {p : Outer G | ∃ φ : MulAut G, (QuotientGroup.mk φ : Outer G) = p ∧ R.Labelled φ}
  have h1 : 1 ∈ S := by
    refine ⟨1, rfl, id, Function.injective_id, fun _ _ => rfl, ?_, ?_⟩
    · exact fun _ => ⟨1, by simp⟩
    · exact fun _ => ⟨1, by simp⟩
  have hi {a b : Outer G} (ha : a ∈ S) (hb : b ∈ S) : a⁻¹ * b ∈ S := by
    obtain ⟨φ, rfl, hφ⟩ := ha
    obtain ⟨ψ, rfl, hψ⟩ := hb
    exact ⟨_, rfl, R.same_code (R.id_code hφ) (R.id_code hψ)⟩
  have hinv {a : Outer G} (ha : a ∈ S) : a⁻¹ ∈ S := by simpa only [mul_one] using hi ha h1
  exact { carrier := S, one_mem' := h1, inv_mem' := hinv,
          mul_mem' := fun ha hb => by simpa only [inv_inv] using hi (hinv ha) hb }

/- An outer automorphism lifts to a simplicial automorphism of the unlabelled tree. -/
def Lifts (p : Outer G) : Prop := ∃ (φ : MulAut G) (f : X → X),
    (QuotientGroup.mk φ : Outer G) = p ∧ Function.Bijective f ∧
    (∀ (g : G) x, f (g • x) = φ g • f x) ∧ (∀ x y, R.d x y = 1 → R.d (f x) (f y) = 1)

/- Every outer class with a lift has a code. -/
private theorem code_of_lifts (p : Outer G) (h : R.Lifts p) :
    ∃ (φ : MulAut G) (i : T.I → T.I) (e : T.D → T.D),
      (QuotientGroup.mk φ : Outer G) = p ∧ R.HasCode φ i e := by
  obtain ⟨φ, f, rfl, hf, hm, ha⟩ := h
  choose i hi using fun j => R.vertex (f (R.q j))
  choose e he using fun d => (R.cover _ _ (ha _ _ (R.edge d))).exists
  exact ⟨φ, i, e, rfl, f, hf, hm, hi, he⟩

/- In a subgroup of classes with lifts, the classes preserving each labelled orbit have finite
index. -/
private theorem index_pure (S : Subgroup (Outer G)) (hl : ∀ s : S, R.Lifts s.val) :
    (R.pure.subgroupOf S).FiniteIndex := by
  classical
  let Q := S ⧸ R.pure.subgroupOf S
  choose φ i e hφ he using fun q : Q => R.code_of_lifts _ (hl (Quotient.out q))
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_injective (fun q => (i q, e q))
  intro q r h
  have hp : R.HasCode (φ q) (i r) (e r) := by
    rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]
    exact he q
  have hlab := R.same_code hp (he r)
  have hm : ((Quotient.out q).val)⁻¹ * (Quotient.out r).val ∈ R.pure := by
    rw [← hφ q, ← hφ r]
    exact ⟨(φ q)⁻¹ * φ r, rfl, hlab⟩
  have eq : (QuotientGroup.mk (Quotient.out q) : Q) = QuotientGroup.mk (Quotient.out r) :=
    QuotientGroup.eq.mpr hm
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at eq

/- The classes induced by markings preserve each labelled orbit. -/
private theorem pure_contains : R.rooted.free.outer.range ≤ R.pure := by
  rintro _ ⟨a, rfl⟩
  exact ⟨_, rfl, R.labelled_based a⟩

/- If no oriented edge is fixed by reversal, the classes preserving each labelled orbit come from
charts. -/
private theorem pure_charts (hn : ∀ d, T.rev d ≠ d) (x : R.pure) :
    ∃ a : T.Chart, (QuotientGroup.mk a.φ : Outer G) = x.val := by
  obtain ⟨x, φ, rfl, h⟩ := x
  obtain ⟨a, he⟩ := R.chart_of_labelled hn h
  exact ⟨a, by rw [he]⟩

/- The classes preserving each labelled orbit have lifts. -/
private theorem pure_lifts (p : Outer G) (hp : p ∈ R.pure) : R.Lifts p := by
  obtain ⟨φ, rfl, hφ⟩ := hp
  obtain ⟨f, hf, hm, _, he⟩ := R.id_code hφ
  refine ⟨φ, f, rfl, hf, hm, ?_⟩
  intro x y hxy
  obtain ⟨d, ⟨g, rfl, rfl⟩, _⟩ := R.cover x y hxy
  obtain ⟨k, h₁, h₂⟩ := he d
  rw [mul_smul, hm, hm, h₁, h₂, R.inv]
  exact R.carries_edge _ _

/- Let no oriented edge be fixed by reversal, let the edge groups be finite and the vertex groups
hyperbolic with finitely presented outer automorphism groups. The group of classes lifting to this
tree is finitely presented. -/
theorem fp_lifts_finite (hn : ∀ d, T.rev d ≠ d) (he : ∀ d, Finite (T.edge d))
    (hv : ∀ i, Group.IsHyperbolic (T.V i))
    (hfp : ∀ i, Group.IsFinitelyPresented (Outer (T.V i)))
    (S : Subgroup (Outer G)) (hs : ∀ p, p ∈ S ↔ R.Lifts p) : Group.IsFinitelyPresented S := by
  have hl (s : S) := (hs _).mp s.property
  exact T.fp_stabilizer R.rooted.free R.rigid he hv hfp S R.pure
    (fun p hp => (hs _).mpr (R.pure_lifts p hp)) (R.index_pure S hl) R.pure_contains
    (R.pure_charts hn)

/- Let every outer automorphism lift to a tree with virtually cyclic edge groups and hyperbolic
vertex groups, in which no oriented edge is fixed by reversal. The outer automorphism group is
finitely presented if the relative outer groups of the vertex groups are. -/
theorem fp_lifts_vc (hn : ∀ d, T.rev d ≠ d)
    (he : ∀ d, Group.IsVirtuallyCyclic (T.edge d)) (hv : ∀ i, Group.IsHyperbolic (T.V i))
    (hfp : ∀ i, Group.IsFinitelyPresented (marked.relative (T.incident i)))
    (hl : ∀ p, R.Lifts p) : Group.IsFinitelyPresented (Outer G) := by
  have := R.rooted.free.fp_relative_range R.rigid he hv hfp
  have := R.rooted.free.vc_finiteIndex hn he R.pure (R.pure_charts hn)
  have hp := finiteIndex_up (R.rooted.free.outer.range.subgroupOf R.pure)
    (Group.IsFinitelyPresented.equiv (subgroupOfEquivOfLe R.pure_contains).symm)
  have := R.index_pure ⊤ (fun s => hl s.val)
  have := finiteIndex_up (R.pure.subgroupOf ⊤)
    (Group.IsFinitelyPresented.equiv (subgroupOfEquivOfLe (show R.pure ≤ ⊤ from le_top)).symm)
  exact .equiv Subgroup.topEquiv

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram.Realization
