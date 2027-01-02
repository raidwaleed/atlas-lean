/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Three-colorability of graphs without induced K₄, claws or diamonds

`threeColorabilityK4ClawDiamondFree_mem_NP` checks a coloring given by two lists of vertices, the
first two color classes. A three-coloring excludes K₄. Every vertex of a claw or diamond lies on an
edge, so the two induced subgraph tests only need to enumerate listed endpoints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree

open GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Induced subgraphs on four vertices -/

private def ends (E : List (ℕ × ℕ)) : List ℕ := E.map Prod.fst ++ E.map Prod.snd

private def adj (E : List (ℕ × ℕ)) (x y : ℕ) : Bool := decide ((x, y) ∈ E) || decide ((y, x) ∈ E)

open Classical in
-- `x` and `y` are distinct, and they are joined by an entry of `E` exactly when `p` holds.
private noncomputable def pairOk (E : List (ℕ × ℕ)) (p : Prop) (x y : ℕ) : Bool :=
  !decide (x = y) && decide (adj E x y = decide p)

-- Some four endpoints of entries of `E` induce a copy of `H`.
private noncomputable def occurs (H : SimpleGraph (Fin 4)) (E : List (ℕ × ℕ)) : Bool :=
  (ends E).any fun a => (ends E).any fun b => (ends E).any fun c => (ends E).any fun d =>
    pairOk E (H.Adj 0 1) a b && pairOk E (H.Adj 0 2) a c && pairOk E (H.Adj 0 3) a d &&
      pairOk E (H.Adj 1 2) b c && pairOk E (H.Adj 1 3) b d && pairOk E (H.Adj 2 3) c d

private theorem pairOk_iff {i : GraphColoringInstance} {p : Prop} {x y : Fin i.1} :
    pairOk i.2.1 p x y = true ↔ x ≠ y ∧ ((Graph i).Adj x y ↔ p) := by
  classical
  have h : (Graph i).Adj x y ↔ x ≠ y ∧ adj i.2.1 x y = true := by
    simp [adj, Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [h, pairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    Bool.eq_iff_iff, decide_eq_true_eq, ← Fin.ext_iff]
  exact and_congr_right fun hne => by simp [hne]

private theorem occurs_iff {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i)
    {H : SimpleGraph (Fin 4)} (hH : ∀ a, ∃ b, H.Adj a b) :
    occurs H i.2.1 = true ↔ H.IsIndContained (Graph i) := by
  have hends {v : ℕ} (hv : v ∈ ends i.2.1) : ∃ u : Fin i.1, u.val = v := by
    simp only [ends, List.mem_append, List.mem_map] at hv
    obtain ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ := hv
    exacts [⟨⟨_, (hw.2 e he).1⟩, rfl⟩, ⟨⟨_, (hw.2 e he).2.1⟩, rfl⟩]
  simp only [occurs, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, h⟩
    obtain ⟨a, rfl⟩ := hends ha
    obtain ⟨b, rfl⟩ := hends hb
    obtain ⟨c, rfl⟩ := hends hc
    obtain ⟨d, rfl⟩ := hends hd
    simp only [pairOk_iff] at h
    have key : ∀ x y : Fin 4, x < y → ![a, b, c, d] x ≠ ![a, b, c, d] y ∧
        ((Graph i).Adj (![a, b, c, d] x) (![a, b, c, d] y) ↔ H.Adj x y) := by
      simpa [Fin.forall_fin_succ, and_assoc] using h
    refine ⟨⟨⟨![a, b, c, d], fun x y hxy => ?_⟩, fun {x y} => ?_⟩⟩ <;>
      rcases lt_trichotomy x y with hlt | rfl | hlt
    exacts [((key _ _ hlt).1 hxy).elim, rfl, ((key _ _ hlt).1 hxy.symm).elim, (key _ _ hlt).2,
      by simp, ((Graph i).adj_comm _ _).trans ((key _ _ hlt).2.trans (H.adj_comm _ _))]
  · rintro ⟨g⟩
    have hg (a : Fin 4) : (g a).val ∈ ends i.2.1 := by
      obtain ⟨b, hb⟩ := hH a
      obtain ⟨-, h | h⟩ := g.map_rel_iff.mpr hb
      exacts [List.mem_append_left _ (List.mem_map_of_mem h),
        List.mem_append_right _ (List.mem_map_of_mem h)]
    refine ⟨_, hg 0, _, hg 1, _, hg 2, _, hg 3, ?_⟩
    simp only [pairOk_iff, g.map_rel_iff, g.injective.ne_iff]
    decide

private abbrev claw := SimpleGraph.starGraph (0 : Fin 4)

private abbrev diamond := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}

private theorem claw_incident : ∀ a, ∃ b, claw.Adj a b := by
  simp only [claw, SimpleGraph.starGraph_adj]
  decide

private theorem diamond_incident : ∀ a, ∃ b, diamond.Adj a b := by
  simp only [diamond, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff]
  decide

/-! ### The verifier -/

-- The color of `v` for a certificate that lists the first two color classes.
private def color (w : List ℕ × List ℕ) (v : ℕ) : ℕ :=
  if v ∈ w.1 then 0 else if v ∈ w.2 then 1 else 2

private noncomputable def check (z : GraphColoringInstance × List ℕ × List ℕ) : Bool :=
  decide (z.1.2.1.dedup = z.1.2.1) &&
    z.1.2.1.all (fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ z.1.2.1)) &&
    decide (z.1.2.2 = 3) && z.1.2.1.all (fun e => !decide (color z.2 e.1 = color z.2 e.2)) &&
    !occurs claw z.1.2.1 && !occurs diamond z.1.2.1

private theorem polyRaw_check : PolyRaw check := by
  unfold check occurs pairOk adj ends color
  fun_prop

private theorem check_iff {n K : ℕ} {E : List (ℕ × ℕ)} {w : List ℕ × List ℕ} :
    check ((n, E, K), w) = true ↔ GraphColoring.WellFormed (n, E, K) ∧ K = 3 ∧
      (∀ e ∈ E, color w e.1 ≠ color w e.2) ∧ ¬ claw.IsIndContained (Graph (n, E, K)) ∧
        ¬ diamond.IsIndContained (Graph (n, E, K)) := by
  refine Iff.trans ?_ (and_congr_right fun hw => by
    rw [← occurs_iff hw claw_incident, ← occurs_iff hw diamond_incident])
  simp only [check, GraphColoring.WellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self,
    Bool.not_eq_true, and_assoc, ne_eq]

private theorem sound {i : GraphColoringInstance} {w : List ℕ × List ℕ}
    (h : check (i, w) = true) : WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, rfl, hE, hc, hd⟩ := check_iff.mp h
  have hcol : (Graph (n, E, 3)).Colorable 3 :=
    ⟨.mk (fun v => ⟨color w v, by unfold color; split_ifs <;> decide⟩) fun huv he =>
      huv.2.elim (fun h => hE _ h (congrArg Fin.val he))
        fun h => hE _ h (congrArg Fin.val he.symm)⟩
  exact ⟨⟨hw, rfl, hcol.cliqueFree (by decide), hc, hd⟩, hcol⟩

-- A yes-instance has a certificate that passes the check, of encoded length at most `3 m ^ 2 + 1`,
-- where `m` is the length of the encoding of the instance: the endpoints of the listed edges that
-- have the first color, and those that have the second.
private theorem complete {i : GraphColoringInstance} (hi : WellFormed i)
    (hf : GraphColoring.GraphColoringFeasible i) :
    ∃ w : List ℕ × List ℕ, check (i, w) = true ∧
      (bitEncode w).length ≤ 3 * (bitEncode i).length ^ 2 + 1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hK, -, hc, hd⟩ := hi
  dsimp only at hK
  subst hK
  obtain ⟨col⟩ := hf
  let cls (k : Fin 3) : List ℕ := (ends E).filter fun v => ∃ h : v < n, col ⟨v, h⟩ = k
  have hcls {k : Fin 3} {v : ℕ} (hv : v ∈ ends E) (h : v < n) : v ∈ cls k ↔ col ⟨v, h⟩ = k := by
    simp [cls, hv, h]
  have hcolor {v : ℕ} (hv : v ∈ ends E) (h : v < n) :
      color (cls 0, cls 1) v = (col ⟨v, h⟩).val := by
    simp only [color, hcls hv h]
    generalize col ⟨v, h⟩ = k
    fin_cases k <;> rfl
  have hlen (k : Fin 3) : (bitEncode (cls k)).length ≤
      (bitEncode ((n, E, 3) : GraphColoringInstance)).length ^ 2 := by
    have h₁ := PolyRaw.length_encode_list_le (cls k) (bitEncode n).length fun v hv => by
      obtain ⟨h, -⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
      exact PolyRaw.length_encode_nat_mono h.le
    have h₂ : (cls k).length ≤ 2 * E.length :=
      (List.length_filter_le _ _).trans (by simp [ends, two_mul])
    have h₃ := PolyRaw.length_le_encode_list E
    rw [pow_two]
    refine h₁.trans (Nat.mul_le_mul ?_ ?_) <;> simp only [PolyRaw.length_encode_prod] <;> omega
  refine ⟨(cls 0, cls 1), check_iff.mpr ⟨hw, rfl, fun e he => ?_, hc, hd⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
    rw [hcolor (List.mem_append_left _ (List.mem_map_of_mem he)) h₁,
      hcolor (List.mem_append_right _ (List.mem_map_of_mem he)) h₂]
    exact fun h => col.valid (v := ⟨e.1, h₁⟩) (w := ⟨e.2, h₂⟩)
      ⟨fun h => h₃ (congrArg Fin.val h), .inl he⟩ (Fin.ext h)
  · have h₀ := hlen 0
    have h₁ := hlen 1
    rw [PolyRaw.length_encode_prod]
    dsimp only
    omega

/-- **3-COLORABILITY OF (K4, CLAW, DIAMOND)-FREE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityK4ClawDiamondFree_mem_NP :
    threeColorabilityK4ClawDiamondFreeDec ∈ Cslib.Complexity.NP := by
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ GraphColoring.GraphColoringFeasible i) (fun x => ?_)
    polyRaw_check (fun _ _ => sound) (Polynomial.C 3 * Polynomial.X ^ 2 + 1)
    fun i hi => by simpa using complete hi.1 hi.2
  unfold threeColorabilityK4ClawDiamondFreeDec
  cases bitDecode (α := GraphColoringInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree
