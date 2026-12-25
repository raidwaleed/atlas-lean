/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.ConflictCover
public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.Patterns
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Coloring a complement of a line graph

Each color class consists of pairwise incident edges. In a triangle-free graph they
have a common endpoint. For a subcubic root without triangles or squares, the complement
of its line graph also has the crossing property.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

open GraphColoring (Graph GraphColoringFeasible)
open Cover Cslib.Complexity PolynomialEncoding

private def apart (e f : Point × Point) : Bool :=
  decide (e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)

private theorem poly_apart : PolyRaw fun t : (Point × Point) × (Point × Point) =>
    apart t.1 t.2 := by
  have pt {α : Type} [MetaMathlibExt.BitstringEncoding α] {f g : α → Point}
      (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => decide (f x ≠ g x) := by
    simpa only [ne_eq, decide_not] using PolyRaw.not_comp (PolyRaw.decide_eq hf hg)
  have a : PolyRaw fun t : (Point × Point) × (Point × Point) => t.1.1 :=
    PolyRaw.fst.comp PolyRaw.fst
  have b : PolyRaw fun t : (Point × Point) × (Point × Point) => t.1.2 :=
    PolyRaw.fst.comp PolyRaw.snd
  have c : PolyRaw fun t : (Point × Point) × (Point × Point) => t.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have d : PolyRaw fun t : (Point × Point) × (Point × Point) => t.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  apply (PolyRaw.boolOp Bool.and (pt a c) (PolyRaw.boolOp Bool.and (pt a d)
    (PolyRaw.boolOp Bool.and (pt b c) (pt b d)))).congr
  intro t
  simp [apart]

private def Hits (x : Point) (e : Point × Point) : Prop := x = e.1 ∨ x = e.2

private def Meet (e f : Point × Point) : Prop := ∃ x, Hits x e ∧ Hits x f

private theorem apart_symm (e f : Point × Point) : apart e f = apart f e := by
  simp only [apart, decide_eq_decide]
  grind

private theorem meet_iff (e f : Point × Point) : Meet e f ↔ ¬ apart e f = true := by
  simp only [apart, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, hy⟩
    grind [Hits]
  · intro h
    by_cases he : Hits e.1 f
    · exact ⟨_, Or.inl rfl, he⟩
    · exact ⟨e.2, Or.inr rfl, by grind [Hits]⟩

private theorem join_hits {r : Root} {e : Point × Point} {x y : Point}
    (he : e ∈ r) (hx : Hits x e) (hy : Hits y e) (hne : x ≠ y) : Joined r x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | contradiction | exact .inl he | exact .inr he

private theorem other_hit {r : Root} (hr : Sparse r) {e : Point × Point} {x : Point}
    (he : e ∈ r) (hx : Hits x e) : ∃ y, x ≠ y ∧ (e = (x, y) ∨ e = (y, x)) := by
  have h : e.1 ≠ e.2 := by
    rcases e with ⟨a, b⟩
    change a ≠ b
    rintro rfl
    exact hr.oriented a a he he
  rcases hx with rfl | rfl
  · exact ⟨_, h, Or.inl rfl⟩
  · exact ⟨_, h.symm, Or.inr rfl⟩

private theorem distinct_other {r : Root} (hr : Sparse r) {e f : Point × Point} {x y z : Point}
    (he : e ∈ r) (hf : f ∈ r) (hne : e ≠ f)
    (hy : e = (x, y) ∨ e = (y, x)) (hz : f = (x, z) ∨ f = (z, x)) : y ≠ z := by
  rintro rfl
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | contradiction | exact hr.oriented _ _ he hf

private theorem star {r : Root} (hr : Sparse r) {e f : Point × Point} {x : Point}
    (he : e ∈ r) (hf : f ∈ r) (hne : e ≠ f) (xe : Hits x e) (xf : Hits x f)
    {g : Point × Point} (hg : g ∈ r) (eg : Meet e g) (fg : Meet f g) : Hits x g := by
  by_contra hx
  obtain ⟨y, ye, yg⟩ := eg
  obtain ⟨z, zf, zg⟩ := fg
  have hxy : x ≠ y := by rintro rfl; contradiction
  have hxz : x ≠ z := by rintro rfl; contradiction
  have hyz := distinct_other (x := x) (y := y) (z := z) hr he hf hne
    (by rcases e with ⟨a, b⟩; grind [Hits]) (by rcases f with ⟨a, b⟩; grind [Hits])
  exact hr.triangle _ _ _ (join_hits he xe ye hxy) (join_hits hf xf zf hxz)
    (join_hits hg yg zg hyz)

private theorem no_four {r : Root} (hr : Sparse r) {e f g h : Point × Point}
    (he : e ∈ r) (hf : f ∈ r) (hg : g ∈ r) (hh : h ∈ r) (hn : [e, f, g, h].Nodup)
    (ef : Meet e f) (eg : Meet e g) (eh : Meet e h) (fg : Meet f g) (fh : Meet f h) : False := by
  obtain ⟨x, xe, xf⟩ := ef
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true, not_or] at hn
  have xg := star hr he hf hn.1.1 xe xf hg eg fg
  have xh := star hr he hf hn.1.1 xe xf hh eh fh
  obtain ⟨a, hxa, ea⟩ := other_hit hr he xe
  obtain ⟨b, hxb, fb⟩ := other_hit hr hf xf
  obtain ⟨c, hxc, gc⟩ := other_hit hr hg xg
  obtain ⟨d, hxd, hd⟩ := other_hit hr hh xh
  refine hr.degree x a b c d (join_hits he xe (by grind [Hits]) hxa)
    (join_hits hf xf (by grind [Hits]) hxb) (join_hits hg xg (by grind [Hits]) hxc)
    (join_hits hh xh (by grind [Hits]) hxd) ?_
  simp [distinct_other hr he hf (by tauto) ea fb, distinct_other hr he hg (by tauto) ea gc,
    distinct_other hr he hh (by tauto) ea hd, distinct_other hr hf hg (by tauto) fb gc,
    distinct_other hr hf hh (by tauto) fb hd, distinct_other hr hg hh (by tauto) gc hd]

private theorem crossing_apart (r : Root) (hr : Sparse r) (k : ℕ) :
    Crossing (Graph (emit r apart k)) := by
  intro a b c d hn
  change Fin r.length at a b c d
  change [a, b, c, d].Nodup at hn
  have nd : [r.get a, r.get b, r.get c, r.get d].Nodup :=
    hn.map (List.nodup_iff_injective_get.mp hr.nodup)
  have ea := r.get_mem a
  have eb := r.get_mem b
  have ec := r.get_mem c
  have ed := r.get_mem d
  simp at hn
  have miss (i j : Fin r.length) (hne : i ≠ j) (h : ¬ (Graph (emit r apart k)).Adj i j) :
      Meet (r.get i) (r.get j) := (meet_iff _ _).mpr fun eq =>
    h ((emit_adj r apart k apart_symm i j).mpr ⟨hne, eq⟩)
  by_contra h
  have ac := miss a c (by tauto) (fun e => h (.inl e))
  have ad := miss a d (by tauto) (fun e => h (.inr (.inl e)))
  have bc := miss b c (by tauto) (fun e => h (.inr (.inr (.inl e))))
  have bd := miss b d (by tauto) (fun e => h (.inr (.inr (.inr e))))
  have ab : ¬ Meet (r.get a) (r.get b) := fun h => no_four hr ea eb ec ed nd h ac ad bc bd
  have sym {e f} : Meet e f → Meet f e := fun ⟨x, he, hf⟩ => ⟨x, hf, he⟩
  have cd : ¬ Meet (r.get c) (r.get d) := fun h => no_four hr ec ed ea eb
    (by simp at nd ⊢; grind) h (sym ac) (sym bc) (sym ad) (sym bd)
  obtain ⟨x, xa, xc⟩ := ac
  obtain ⟨y, ya, yd⟩ := ad
  obtain ⟨z, zb, zc⟩ := bc
  obtain ⟨w, wb, wd⟩ := bd
  have xy : x ≠ y := by rintro rfl; exact cd ⟨x, xc, yd⟩
  have zw : z ≠ w := by rintro rfl; exact cd ⟨z, zc, wd⟩
  have xz : x ≠ z := by rintro rfl; exact ab ⟨x, xa, zb⟩
  have yw : y ≠ w := by rintro rfl; exact ab ⟨y, ya, wb⟩
  rcases hr.square x w y z (join_hits ea xa ya xy) (join_hits ec xc zc xz)
    (join_hits ed wd yd yw.symm) (join_hits eb wb zb zw.symm) with eq | eq
  · exact ab ⟨x, xa, eq.symm ▸ wb⟩
  · exact ab ⟨y, ya, eq.symm ▸ zb⟩

private theorem colors_iff_cover (r : Root) (hr : Sparse r) (k : ℕ) :
    GraphColoringFeasible (emit r apart k) ↔ Covered r k := by
  change (Graph (emit r apart k)).Colorable k ↔ _
  constructor
  · rintro ⟨f⟩
    have meet (i j : Fin r.length) (hij : f i = f j) : Meet (r.get i) (r.get j) := by
      apply (meet_iff _ _).mpr
      intro h
      have hn : i ≠ j := by rintro rfl; simp [apart] at h
      exact f.valid ((emit_adj r apart k apart_symm i j).mpr ⟨hn, h⟩) hij
    have center (t : Fin k) : ∃ x, ∀ i : Fin r.length, f i = t → Hits x (r.get i) := by
      by_cases hi : ∃ i, f i = t
      case neg => exact ⟨default, fun i h => (hi ⟨i, h⟩).elim⟩
      obtain ⟨i, hi⟩ := hi
      by_cases hj : ∃ j, f j = t ∧ i ≠ j
      case neg =>
        refine ⟨(r.get i).1, fun j h => ?_⟩
        have : i = j := by_contra fun hn => hj ⟨j, h, hn⟩
        subst j
        exact Or.inl rfl
      obtain ⟨j, hj, hij⟩ := hj
      obtain ⟨x, xi, xj⟩ := meet i j (hi.trans hj.symm)
      exact ⟨x, fun l hl => star hr (r.get_mem i) (r.get_mem j)
        (mt hr.nodup.get_inj_iff.mp hij) xi xj (r.get_mem l)
        (meet i l (hi.trans hl.symm)) (meet j l (hj.trans hl.symm))⟩
    choose x hx using center
    refine ⟨Finset.univ.image x, Finset.card_image_le.trans (by simp), ?_⟩
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    have hi := Finset.mem_image_of_mem x (Finset.mem_univ (f i))
    rcases hx (f i) i rfl with h | h
    · exact .inl (h ▸ hi)
    · exact .inr (h ▸ hi)
  · rintro ⟨s, hs, he⟩
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥s) (β := Fin k) (by simpa)
    have ex (i : Fin r.length) : ∃ x : ↥s, Hits x.val (r.get i) := by
      rcases he _ (r.get_mem i) with h | h
      · exact ⟨⟨_, h⟩, .inl rfl⟩
      · exact ⟨⟨_, h⟩, .inr rfl⟩
    choose x hx using ex
    refine ⟨SimpleGraph.Coloring.mk (fun i => f (x i)) ?_⟩
    intro i j adj eq
    have heq : x i = x j := f.injective eq
    exact (meet_iff _ _).mp ⟨_, hx i, heq.symm ▸ hx j⟩
      ((emit_adj r apart k apart_symm i j).mp adj).2

/-- If a fixed finite graph `H` has two disjoint pairs of vertices with no crossing edge,
SAT has a polynomial-time many-one reduction to coloring `H`-free graphs. -/
public theorem lineComplement {h : ℕ} (H : SimpleGraph (Fin h)) (hc : ¬ Crossing H) :
    PolyManyOneRed Cslib.CookLevin.satDec (chromaticNumberHFreeGraphsDec H) := by
  refine fromLists H (fun p => emit (root p) apart (budget p))
    (poly_emit (r := fun _ => apart) poly_root (PolyRaw.snd.comp poly_apart) poly_budget)
    fun p hp => ?_
  have hr := sparse_root p hp
  refine ⟨⟨emit_wf _ _ _, ?_, fun e => hc ((crossing_apart _ hr _).of_induced e)⟩,
    (colors_iff_cover _ hr _).trans (covered_root p hp)⟩
  change 0 < budget p
  have := hp.2.1
  unfold budget
  omega

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
