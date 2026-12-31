/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Side
public import MathlibExt.GroupTheory.Kourovka13Problem12.Weight
import MathlibExt.GroupTheory.Kourovka13Problem12.Compare
import MathlibExt.GroupTheory.Kourovka13Problem12.TreeSides
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Lattice

/-!
# A bound for the weighted number of edge orbits of a tree
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction SimpleGraph CerednikDrinfeld.Mumford

variable {G : Type*} [Group G] {X : Type*} [MulAction G X] {T : SimpleGraph X} [GraphAction G T]

/- The characteristic function of the terminal side of an edge. -/
private noncomputable def chi (d : T.Dart) : X → ℝ := (side T d.fst d.snd).indicator 1

/- Characteristic functions of sides are invariant under the action. -/
private theorem chi_smul (g : G) (d : T.Dart) (x : X) : chi (g • d) (g • x) = chi d x := by
  unfold chi
  have h : g • x ∈ side T (g • d).fst (g • d).snd ↔ x ∈ side T d.fst d.snd :=
    smul_side (T := T) g d.fst d.snd x
  by_cases hx : x ∈ side T d.fst d.snd
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.mpr hx)]; rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.mp hx)]

/- The characteristic function agrees at two vertices of the same side. -/
private theorem chi_congr {d : T.Dart} {x y : X}
    (h : x ∈ side T d.fst d.snd ↔ y ∈ side T d.fst d.snd) : chi d x = chi d y := by
  unfold chi
  by_cases hx : x ∈ side T d.fst d.snd
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.mp hx)]; rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.mpr hx)]

/- The characteristic function is one at the end of the edge. -/
private theorem chi_snd (d : T.Dart) : chi d d.snd = 1 := Set.indicator_of_mem (mem_side _ _) _

/- The characteristic function is zero at the origin of the edge. -/
private theorem chi_fst (hT : T.IsTree) (d : T.Dart) : chi d d.fst = 0 :=
  Set.indicator_of_notMem (notMem_side hT d.adj) _

/- Only finitely many characteristic functions distinguish two given vertices. -/
private theorem finite_chi (hT : T.IsTree) (x y : X) :
    {d : T.Dart | chi d y - chi d x ≠ 0}.Finite :=
  (finite_separating hT x y).subset fun _ hd h => hd (sub_eq_zero.mpr (chi_congr h).symm)

/- A vertex with finite stabilizer lies on finitely many edges when there are finitely many
orbits of edges. -/
private theorem finite_star [Finite (orbitRel.Quotient G T.Dart)] (x : X) [Finite
    (stabilizer G x)] :
    {d : T.Dart | d.fst = x}.Finite := by
  classical
  have h (ω : orbitRel.Quotient G T.Dart) : {g : G | (g • ω.out).fst = x}.Finite := by
    by_cases hx : ∃ g : G, (g • ω.out).fst = x
    · obtain ⟨g, hg⟩ := hx
      refine ((Set.toFinite (stabilizer G x : Set G)).image (· * g)).subset fun k hk => ?_
      refine ⟨k * g⁻¹, ?_, inv_mul_cancel_right _ _⟩
      change (k * g⁻¹) • x = x
      have hg' : g • ω.out.fst = x := hg
      have hk' : k • ω.out.fst = x := hk
      rw [mul_smul, ← hg', inv_smul_smul, hk', hg']
    · exact Set.finite_empty.subset fun g hg => (hx ⟨g, hg⟩).elim
  refine (Set.finite_iUnion fun ω => (h ω).image fun g => g • ω.out).subset fun d hd => ?_
  obtain ⟨g, hg⟩ : orbitRel G T.Dart d (Quotient.mk'' d : orbitRel.Quotient G T.Dart).out :=
    (orbitRel G T.Dart).symm (Quotient.exact (Quotient.out_eq _))
  have hg' : g • (Quotient.mk'' d : orbitRel.Quotient G T.Dart).out = d := hg
  exact Set.mem_iUnion.mpr ⟨Quotient.mk'' d, g, (congrArg (fun e : T.Dart => e.fst) hg').trans hd,
    hg⟩

section Flow

variable (o : T.Dart → Prop) (p : X) (f : {d : T.Dart // o d} → ℝ)

/- The sum of a flow along the path from the base point. -/
private noncomputable def pot (x : X) : ℝ := ∑ᶠ d : {d : T.Dart // o d},
    (chi d.val x - chi d.val p) * f d

variable {o p f}

/- Only finitely many characteristic functions of edges of an orientation distinguish two given
vertices. -/
private theorem finite_chi' (hT : T.IsTree) (x y : X) :
    {d : {d : T.Dart // o d} | chi d.val y - chi d.val x ≠ 0}.Finite :=
  (finite_chi hT x y).preimage Subtype.val_injective.injOn

/- Differences of the potential are sums along paths. -/
private theorem pot_sub (hT : T.IsTree) (x y : X) : pot o p f y - pot o p f x =
    ∑ᶠ d : {d : T.Dart // o d}, (chi d.val y - chi d.val x) * f d := by
  unfold pot
  rw [← finsum_sub_distrib]
  · exact finsum_congr fun d => by ring
  · exact (finite_chi' hT p y).subset fun d hd => left_ne_zero_of_mul hd
  · exact (finite_chi' hT p x).subset fun d hd => left_ne_zero_of_mul hd

/- The potential vanishes at the base point. -/
private theorem pot_base : pot o p f p = 0 := by
  unfold pot
  simp

/- The difference of the potential along an edge of the orientation is the value of the flow. -/
private theorem pot_edge (hT : T.IsTree) (ho' : ∀ d, o d.symm ↔ ¬ o d) (d : {d : T.Dart // o d}) :
    pot o p f d.val.snd - pot o p f d.val.fst = f d := by
  rw [pot_sub hT, finsum_eq_single _ d]
  · rw [chi_snd, chi_fst hT, sub_zero, one_mul]
  · intro e he
    have hne : s(d.val.fst, d.val.snd) ≠ s(e.val.fst, e.val.snd) := by
      intro h
      rcases (dart_edge_eq_iff d.val e.val).mp h with h | h
      · exact he (Subtype.ext h.symm)
      · have := d.property
        rw [h, ho'] at this
        exact this e.property
    rw [chi_congr (side_step d.val.adj hne), sub_self, zero_mul]

omit [GraphAction G T] in
/- The potential vanishes on the orbit of the base point if the flow sums to zero along the
translates of the paths to the images of the base point under generators. -/
private theorem pot_zero_on_orbit (hT : T.IsTree) (S : Set G) (hS : Subgroup.closure S = ⊤)
    (h₁ : ∀ s ∈ S, ∀ g : G, ∑ᶠ d : {d : T.Dart // o d},
      (chi d.val ((g * s) • p) - chi d.val (g • p)) * f d = 0) (g : G) : pot o p f (g • p) = 0 := by
  have step (s) (hs : s ∈ S) (g : G) : pot o p f ((g * s) • p) = pot o p f (g • p) := by
    rw [← sub_eq_zero, pot_sub hT]
    exact h₁ s hs g
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_right with
  | one => rw [one_smul, pot_base]
  | mul_right x _ s hs ih => rw [step s hs, ih]
  | mul_inv_cancel x _ s hs ih =>
    have := step s hs (x * s⁻¹)
    rw [inv_mul_cancel_right] at this
    rw [← this, ih]

/- Let the edge stabilizers be finite, the orientation invariant, and let the flow tend to zero. If
the potential vanishes on the orbit of the base point, it tends to zero along every orbit. -/
private theorem pot_decay_orbit (hT : T.IsTree) [∀ d : T.Dart, Finite (stabilizer G d)]
    (ho : ∀ (g : G) d, o (g • d) ↔ o d) (hf : ∀ ε > 0, {d | ε ≤ |f d|}.Finite)
    (h0 : ∀ g : G, pot o p f (g • p) = 0) (x : X) {ε : ℝ} (hε : 0 < ε) :
    {g : G | ε ≤ |pot o p f (g • x)|}.Finite := by
  classical
  let D := (finite_chi' (o := o) hT p x).toFinset
  let tr (g : G) (d : {d : T.Dart // o d}) : {d : T.Dart // o d} := ⟨g • d.val, (ho g _).mpr d.2⟩
  let δ := ε / (D.card + 1)
  have hδ : 0 < δ := by positivity
  have hB : (Subtype.val '' {d | δ ≤ |f d|}).Finite := (hf δ hδ).image _
  refine (Set.finite_iUnion fun d : D => finite_smul_mem (G := G) d.val.val hB).subset
    fun g hg => ?_
  by_contra hn
  rw [Set.mem_iUnion, not_exists] at hn
  have hsmall (d) (hd : d ∈ D) : |f (tr g d)| < δ := by
    by_contra h
    exact hn ⟨d, hd⟩ ⟨tr g d, not_lt.mp h, rfl⟩
  have eq : pot o p f (g • x) = ∑ d ∈ D, (chi d.val x - chi d.val p) * f (tr g d) := by
    rw [← sub_zero (pot o p f (g • x)), ← h0 g, pot_sub hT]
    let e : {d : T.Dart // o d} ≃ {d : T.Dart // o d} :=
      ⟨tr g, tr g⁻¹, fun d => Subtype.ext (inv_smul_smul _ _),
        fun d => Subtype.ext (smul_inv_smul _ _)⟩
    rw [← finsum_comp_equiv e]
    have h (d : {d : T.Dart // o d}) :
        (chi (e d).val (g • x) - chi (e d).val (g • p)) * f (e d) =
          (chi d.val x - chi d.val p) * f (tr g d) := by
      change (chi (g • d.val) (g • x) - chi (g • d.val) (g • p)) * f (tr g d) = _
      rw [chi_smul, chi_smul]
    rw [finsum_congr h]
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    simp only [D, Set.Finite.coe_toFinset]
    exact left_ne_zero_of_mul hd
  have hone (d : T.Dart) (x y : X) : |chi d x - chi d y| ≤ 1 := by
    unfold chi
    by_cases hx : x ∈ side T d.fst d.snd <;> by_cases hy : y ∈ side T d.fst d.snd <;>
      simp [hx, hy]
  have : |pot o p f (g • x)| ≤ D.card * δ := by
    rw [eq, ← nsmul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun d hd => ?_)
    rw [abs_mul]
    calc _ ≤ 1 * |f (tr g d)| := mul_le_mul_of_nonneg_right (hone _ _ _) (abs_nonneg _)
      _ ≤ δ := by rw [one_mul]; exact (hsmall d hd).le
  have hlt : D.card * δ < ε := by
    unfold δ
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact absurd hg (not_le.mpr (this.trans_lt hlt))

end Flow

private theorem pot_nonpos (hT : T.IsTree) [Finite (orbitRel.Quotient G X)]
    [Finite (orbitRel.Quotient G T.Dart)]
    [∀ d : T.Dart, Finite (stabilizer G d)] (S : Set G) (hS : Subgroup.closure S = ⊤)
    (o : T.Dart → Prop) (ho : ∀ (g : G) d, o (g • d) ↔ o d) (ho' : ∀ d, o d.symm ↔ ¬ o d)
    (p : X) (f : {d : T.Dart // o d} → ℝ) (hf : ∀ ε > 0, {d | ε ≤ |f d|}.Finite)
    (h₁ : ∀ s ∈ S, ∀ g : G, ∑ᶠ d : {d : T.Dart // o d},
      (chi d.val ((g * s) • p) - chi d.val (g • p)) * f d = 0)
    (h₂ : ∀ x : X, Finite (stabilizer G x) → ∑ᶠ d : {d : T.Dart // o d},
      (({x} : Set X).indicator 1 d.val.fst - ({x} : Set X).indicator 1 d.val.snd) * f d = 0)
    (x : X) : pot o p f x ≤ 0 := by
  classical
  have h0 := pot_zero_on_orbit (o := o) (p := p) (f := f) hT S hS h₁
  have hdec (x : X) {ε : ℝ} (hε : 0 < ε) :=
    pot_decay_orbit (o := o) (p := p) (f := f) hT ho hf h0 x hε
  have hstab (x : X) (hx : pot o p f x ≠ 0) : Finite (stabilizer G x) := by
    refine ((hdec x (abs_pos.mpr hx)).subset fun g hg => ?_).to_subtype
    change |pot o p f x| ≤ |pot o p f (g • x)|
    rw [show g • x = x from hg]
  have hfin {ε : ℝ} (hε : 0 < ε) : {y | ε ≤ |pot o p f y|}.Finite := by
    refine (Set.finite_iUnion fun ω : orbitRel.Quotient G X =>
      (hdec ω.out hε).image fun g => g • ω.out).subset fun y hy => ?_
    obtain ⟨g, hg⟩ : orbitRel G X y (Quotient.mk'' y : orbitRel.Quotient G X).out :=
      (orbitRel G X).symm (Quotient.exact (Quotient.out_eq _))
    have hg' : g • (Quotient.mk'' y : orbitRel.Quotient G X).out = y := hg
    refine Set.mem_iUnion.mpr ⟨Quotient.mk'' y, g, ?_, hg⟩
    change ε ≤ |pot o p f (g • _)|
    rwa [hg']
  by_contra! hpos
  obtain ⟨a, ha, hmax'⟩ := Set.Finite.exists_maximalFor (pot o p f)
    {y | pot o p f x ≤ pot o p f y}
    ((hfin hpos).subset fun y (hy : pot o p f x ≤ pot o p f y) =>
      show pot o p f x ≤ |pot o p f y| from hy.trans (le_abs_self _))
    ⟨x, le_refl (pot o p f x)⟩
  have hmax (y : X) (hy : pot o p f x ≤ pot o p f y) : pot o p f y ≤ pot o p f a :=
    le_of_not_gt fun h => h.not_ge (hmax' hy h.le)
  have hle (y : X) : pot o p f y ≤ pot o p f a := by
    by_cases hy : pot o p f x ≤ pot o p f y
    · exact hmax y hy
    · exact (not_le.mp hy).le.trans ha
  have hm : 0 < pot o p f a := lt_of_lt_of_le hpos ha
  have closed (b c : X) (hb : pot o p f b = pot o p f a) (hbc : T.Adj b c) :
      pot o p f c = pot o p f a := by
    have : Finite (stabilizer G b) := hstab b (by rw [hb]; exact hm.ne')
    have hD : {d : {d : T.Dart // o d} | d.val.fst = b ∨ d.val.snd = b}.Finite := by
      have h := finite_star (G := G) (T := T) b
      refine ((h.union (h.preimage Dart.symm_involutive.injective.injOn)).preimage
        Subtype.val_injective.injOn).subset fun d hd => ?_
      exact hd.imp id id
    have hsum := h₂ b this
    rw [finsum_eq_sum_of_support_subset (s := hD.toFinset) _ (fun d hd => ?_)] at hsum
    · have hterm (d : {d : T.Dart // o d}) :
          (({b} : Set X).indicator 1 d.val.fst - ({b} : Set X).indicator 1 d.val.snd) *
            f d ≤ 0 := by
        rw [← pot_edge (o := o) (p := p) (f := f) hT ho' d]
        have hne := d.val.adj.ne
        by_cases h₁ : d.val.fst = b
        · have h₂ : d.val.snd ≠ b := fun h => hne (h₁.trans h.symm)
          have := hle d.val.snd
          simp only [Set.indicator, Set.mem_singleton_iff, h₁, h₂, ite_true, ite_false,
            Pi.one_apply]
          linarith
        · by_cases h₂ : d.val.snd = b
          · have := hle d.val.fst
            simp only [Set.indicator, Set.mem_singleton_iff, h₁, h₂, ite_true, ite_false,
              Pi.one_apply]
            linarith
          · simp [Set.indicator, h₁, h₂]
      have hz := (Finset.sum_eq_zero_iff_of_nonpos fun d _ => hterm d).mp hsum
      by_cases ho₁ : o ⟨(b, c), hbc⟩
      · have := hz ⟨_, ho₁⟩ (by simp)
        rw [← pot_edge (o := o) (p := p) (f := f) hT ho'] at this
        have hcb : c ≠ b := hbc.ne'
        simp only [Set.indicator, Set.mem_singleton_iff, hcb, ite_true, ite_false,
          Pi.one_apply] at this
        linarith
      · have ho₂ : o ⟨(c, b), hbc.symm⟩ := (ho' ⟨(b, c), hbc⟩).mpr ho₁
        have := hz ⟨_, ho₂⟩ (by simp)
        rw [← pot_edge (o := o) (p := p) (f := f) hT ho'] at this
        have hcb : c ≠ b := hbc.ne'
        simp only [Set.indicator, Set.mem_singleton_iff, hcb, ite_true, ite_false,
          Pi.one_apply] at this
        linarith
    · have hd' := left_ne_zero_of_mul hd
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      by_contra! hn
      exact hd' (by simp [Set.indicator, hn.1, hn.2])
  have all (y : X) : pot o p f y = pot o p f a := by
    obtain ⟨w⟩ := hT.connected y a
    induction w with
    | nil => rfl
    | cons h _ ih => exact closed _ _ (ih ha hmax' hmax hle hm closed) h.symm
  exact hm.ne' ((all p).symm.trans pot_base)

/- Let a group act on a tree with finitely many orbits and finite edge stabilizers. A function on
the edges of an invariant orientation which tends to zero vanishes if it sums to zero along the
paths between points of one orbit and has no divergence at the vertices with a finite stabilizer. -/
private theorem flow_eq_zero (hT : T.IsTree) [Finite (orbitRel.Quotient G X)]
    [Finite (orbitRel.Quotient G T.Dart)]
    [∀ d : T.Dart, Finite (stabilizer G d)] (S : Set G) (hS : Subgroup.closure S = ⊤)
    (o : T.Dart → Prop) (ho : ∀ (g : G) d, o (g • d) ↔ o d) (ho' : ∀ d, o d.symm ↔ ¬ o d)
    (p : X) (f : {d : T.Dart // o d} → ℝ) (hf : ∀ ε > 0, {d | ε ≤ |f d|}.Finite)
    (h₁ : ∀ s ∈ S, ∀ g : G, ∑ᶠ d : {d : T.Dart // o d},
      (chi d.val ((g * s) • p) - chi d.val (g • p)) * f d = 0)
    (h₂ : ∀ x : X, Finite (stabilizer G x) → ∑ᶠ d : {d : T.Dart // o d},
      (({x} : Set X).indicator 1 d.val.fst - ({x} : Set X).indicator 1 d.val.snd) * f d = 0) :
    f = 0 := by
  have h := pot_nonpos hT S hS o ho ho' p f hf h₁ h₂
  have h' := pot_nonpos hT S hS o ho ho' p (-f) (by simpa using hf)
    (fun s hs g => by
      have := h₁ s hs g
      simp only [Pi.neg_apply, mul_neg, finsum_neg_distrib, this, neg_zero])
    (fun x hx => by
      have := h₂ x hx
      simp only [Pi.neg_apply, mul_neg, finsum_neg_distrib, this, neg_zero])
  have hneg (x : X) : pot o p (-f) x = - pot o p f x := by
    simp only [pot, Pi.neg_apply, mul_neg, finsum_neg_distrib]
  have hz (x : X) : pot o p f x = 0 :=
    le_antisymm (h x) (by have := h' x; rw [hneg] at this; linarith)
  funext d
  rw [← pot_edge (o := o) (p := p) (f := f) hT ho' d, hz, hz, sub_zero]
  rfl

/- An invariant subset of a set with finitely many orbits has finitely many orbits. -/
private theorem finite_orbits_sub [Finite (orbitRel.Quotient G X)] (E : SubMulAction G X) :
    Finite (orbitRel.Quotient G E) := by
  refine Finite.of_injective (Quotient.map' Subtype.val
    (by rintro _ b ⟨g, rfl⟩; exact ⟨g, rfl⟩) :
      orbitRel.Quotient G E → orbitRel.Quotient G X) fun a b h => ?_
  induction a using Quotient.inductionOn' with | h a => ?_
  induction b using Quotient.inductionOn' with | h b => ?_
  obtain ⟨g, hg⟩ := Quotient.exact h
  exact Quotient.sound ⟨g, Subtype.ext hg⟩

/- If there are finitely many orbits of oriented edges, their weighted orbit count is twice that of
an invariant orientation. -/
private theorem weight_dart [Finite (orbitRel.Quotient G T.Dart)] (E : SubMulAction G T.Dart)
    (hE : ∀ d : T.Dart, d.symm ∈ E ↔ d ∉ E) :
    weight G T.Dart = 2 * weight G E := by
  classical
  have := finite_orbits_sub E
  let e : E ⊕ E ≃ T.Dart :=
    { toFun := Sum.elim (fun d => d.val) (fun d => d.val.symm)
      invFun d := if h : d ∈ E then Sum.inl ⟨d, h⟩ else Sum.inr ⟨d.symm, (hE d).mpr h⟩
      left_inv := by
        rintro (d | d)
        · simp
        · have : d.val.symm ∉ E := fun h => (hE d.val).mp h d.property
          simp [this]
      right_inv d := by
        by_cases h : d ∈ E <;> simp [h] }
  rw [← weight_congr (G := G) e, weight_sum, two_mul]
  rintro g (d | d) <;> rfl

/- In a set with finitely many orbits, the weighted orbit count of an invariant subset is at most
that of the whole set. -/
private theorem weight_sub_le [Finite (orbitRel.Quotient G X)] (E : SubMulAction G X) :
    weight G E ≤ weight G X := by
  classical
  let e : E ⊕ (Eᶜ : SubMulAction G X) ≃ X := Equiv.Set.sumCompl (E : Set X)
  have := finite_orbits_sub E
  have := finite_orbits_sub (Eᶜ : SubMulAction G X)
  rw [← weight_congr (G := G) e (by rintro g (d | d) <;> rfl), weight_sum]
  linarith [weight_nonneg (G := G) (X := (Eᶜ : SubMulAction G X))]

/- For a cocompact action on a tree without inversions and with finite edge stabilizers, the
weighted number of orbits of oriented edges is at most twice the sum of the number of generators and
the weighted number of vertex orbits. -/
theorem tree_weight_le (hT : T.IsTree)
    (hinv : ∀ x y : X, T.Adj x y → ∀ g : G, g • x = y → g • y ≠ x)
    [Finite (orbitRel.Quotient G X)] [Finite (orbitRel.Quotient G T.Dart)]
    [∀ d : T.Dart, Finite (stabilizer G d)] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    weight G T.Dart ≤ 2 * (S.card + weight G X) := by
  classical
  obtain ⟨o, ho, ho'⟩ := TreeSides.exists_orientation (G := G) (T := T) hinv
  obtain ⟨p⟩ := hT.connected.nonempty
  let E : SubMulAction G T.Dart := ⟨{d | o d}, fun g {d} hd => (ho g d).mpr hd⟩
  let W : SubMulAction G X := ⟨{x | Finite (stabilizer G x)}, fun g {x} hx => by
    change Finite (stabilizer G (g • x))
    have : Finite (stabilizer G x) := hx
    exact Nat.finite_of_card_ne_zero (by rw [card_stabilizer_smul_eq]; exact Nat.card_pos.ne')⟩
  have := finite_orbits_sub E
  have := finite_orbits_sub W
  have := finite_orbits_free (G := G) S
  have : Finite (orbitRel.Quotient G ((Σ _ : S, G) ⊕ W)) := finite_orbits_sum
  have (d : E) : Finite (stabilizer G d) := by
    have h : stabilizer G d = stabilizer G d.val := by ext g; exact Subtype.ext_iff
    rw [h]; infer_instance
  have (y : (Σ _ : S, G) ⊕ W) : Finite (stabilizer G y) := by
    rcases y with y | y
    · have h : stabilizer G (Sum.inl y : (Σ _ : S, G) ⊕ W) = ⊥ := by
        refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
        have h := eq_of_heq (Sigma.mk.inj (Sum.inl_injective (mem_stabilizer_iff.mp hg))).2
        exact mul_eq_right.mp h
      rw [h]; infer_instance
    · have h : stabilizer G (Sum.inr y : (Σ _ : S, G) ⊕ W) = stabilizer G y.val := by
        ext g
        exact (Sum.inr_injective.eq_iff (a := g • y) (b := y)).trans Subtype.ext_iff
      rw [h]; exact y.property
  let F (d : E) : (Σ _ : S, G) ⊕ W → ℝ := Sum.elim
    (fun q => chi d.val ((q.2 * q.1.val) • p) - chi d.val (q.2 • p))
    (fun x => ({x.val} : Set X).indicator 1 d.val.fst - ({x.val} : Set X).indicator 1 d.val.snd)
  have ind (g : G) (x y : X) : ({g • x} : Set X).indicator (1 : X → ℝ) (g • y) =
      ({x} : Set X).indicator 1 y := by
    simp only [Set.indicator, Set.mem_singleton_iff, smul_left_cancel_iff, Pi.one_apply]
  have hF (g : G) (d : E) (y : (Σ _ : S, G) ⊕ W) : F (g • d) (g • y) = F d y := by
    rcases y with y | y
    · change chi (g • d.val) ((g * y.2 * y.1.val) • p) - chi (g • d.val) ((g * y.2) • p) = _
      rw [mul_assoc g, mul_smul g (y.2 * y.1.val), mul_smul g y.2, chi_smul, chi_smul]
      rfl
    · change ({g • y.val} : Set X).indicator 1 (g • d.val.fst) -
        ({g • y.val} : Set X).indicator 1 (g • d.val.snd) = _
      rw [ind, ind]
      rfl
  have main := weight_le (G := G) F hF ?_ ?_ ?_
  · rw [weight_dart E (fun d => ho' d)]
    rw [weight_sum, weight_free, Fintype.card_coe] at main
    have := weight_sub_le (G := G) W
    linarith
  · intro d
    have h (s : S) : {g : G | chi d.val ((g * s.val) • p) - chi d.val (g • p) ≠ 0}.Finite := by
      refine ((finite_smul_mem (G := G) d.val (finite_chi hT p (s.val • p))).preimage
        inv_injective.injOn).subset fun g hg => ?_
      change chi (g⁻¹ • d.val) (s.val • p) - chi (g⁻¹ • d.val) p ≠ 0
      rw [← chi_smul g, ← chi_smul g (g⁻¹ • d.val) p, smul_inv_smul, ← mul_smul]
      exact hg
    refine (((Set.finite_iUnion fun s : S => (h s).image (Sigma.mk s)).image Sum.inl).union
      (((Set.toFinite {d.val.fst, d.val.snd}).preimage
        Subtype.val_injective.injOn).image Sum.inr)).subset ?_
    rintro (⟨s, g⟩ | x) hy
    · exact Or.inl ⟨⟨s, g⟩, Set.mem_iUnion.mpr ⟨s, g, hy, rfl⟩, rfl⟩
    · refine Or.inr ⟨x, ?_, rfl⟩
      by_contra hn
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
      apply hy
      change ({x.val} : Set X).indicator 1 d.val.fst - ({x.val} : Set X).indicator 1 d.val.snd = 0
      simp [Set.indicator, Ne.symm hn.1, Ne.symm hn.2]
  · rintro (⟨s, g⟩ | x)
    · exact finite_chi' hT _ _
    · have : Finite (stabilizer G x.val) := x.property
      have h := finite_star (G := G) (T := T) x.val
      refine ((h.union (h.preimage Dart.symm_involutive.injective.injOn)).preimage
        Subtype.val_injective.injOn).subset fun d hd => ?_
      by_contra hn
      have hn' : ¬ (d.val.fst = x.val ∨ d.val.snd = x.val) := hn
      rw [not_or] at hn'
      apply hd
      change ({x.val} : Set X).indicator 1 d.val.fst - ({x.val} : Set X).indicator 1 d.val.snd = 0
      simp [Set.indicator, hn'.1, hn'.2]
  · intro f hf h
    refine flow_eq_zero (G := G) hT (S : Set G) hS o ho ho' p f hf (fun s hs g => ?_) fun x hx => ?_
    · exact h (Sum.inl ⟨⟨s, hs⟩, g⟩)
    · exact h (Sum.inr ⟨x, hx⟩)

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
