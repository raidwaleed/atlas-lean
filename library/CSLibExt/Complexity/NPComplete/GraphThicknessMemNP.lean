/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphThicknessSatDecPolyManyOneRedGraphThickness
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fintype.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# GRAPH THICKNESS belongs to NP

`graphThickness_mem_NP` proves that GRAPH THICKNESS belongs to `Cslib.Complexity.NP`.

INSTANCE: a graph `G = (V, E)` and a positive integer `K`. QUESTION: does `G` have thickness
`K` or less, i.e., can `E` be partitioned into `K` disjoint sets `E₁, E₂, …, E_K` such that
each subgraph `Gᵢ = (V, Eᵢ)` is planar?

The definitions are in `CSLibExt.Complexity.NPComplete.GraphThicknessDefs`, and the sources of the
problem are recorded in
`CSLibExt.Complexity.NPComplete.GraphThicknessSatDecPolyManyOneRedGraphThickness`.

A certificate for an instance `(n, E, K)` lists a layer `c < K` for every edge of `E`, in the order
of `E`, and certifies that the disjoint union of the layers is planar
(`PlanarKernelDegreeBounded.planar_mem_np`). The vertex `v` of layer `c` is the vertex `v + n * c`
of the union.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphThickness

open BitstringEncoding ComplexityTheory _root_.SimpleGraph
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.FiveColor (planar_of_injective_hom)
open PlanarKernelDegreeBounded (planarDec planar_mem_np)

/-! ### The disjoint union of the layers -/

/-- The disjoint union `H` of the graphs `G c`, `c < K`, on one finite vertex set is planar if and
only if every `G c` is. -/
private theorem isPlanar_iff_layers {V : Type*} [Finite V] {K : ℕ} {G : Fin K → SimpleGraph V}
    {H : SimpleGraph (Fin K × V)}
    (hH : ∀ c d u v, H.Adj (c, u) (d, v) ↔ c = d ∧ (G c).Adj u v) :
    H.IsPlanar ↔ ∀ c, (G c).IsPlanar := by
  refine ⟨fun h c => planar_of_injective_hom h
    ⟨fun v => (c, v), fun huv => (hH ..).mpr ⟨rfl, huv⟩⟩ (Prod.mk_right_injective c), fun h => ?_⟩
  by_cases hV : Nonempty (Fin K × V)
  swap
  · exact .inl hV
  choose f hf _ hm using fun c => (h c).resolve_left (not_not_intro (hV.map Prod.snd))
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin K × V => |(f p.1 p.2).1|
  -- the drawing of layer `c` is moved to the right by `D c`
  let D (c : Fin K) : ℝ := (2 * M + 1) * c.val
  let F (p : Fin K × V) : ℝ × ℝ := ((f p.1 p.2).1 + D p.1, (f p.1 p.2).2)
  have hF {c v} {p : ℝ × ℝ} : p = F (c, v) ↔ (p.1 - D c, p.2) = f c v := by
    simp only [F, Prod.ext_iff, sub_eq_iff_eq_add]
  have near {c v} {p : ℝ × ℝ} (hp : p = F (c, v)) : |p.1 - D c| ≤ M :=
    (congrArg (|·.1|) (hF.mp hp)).trans_le (hM (c, v))
  have sep {c d : Fin K} {x : ℝ} (hc : |x - D c| ≤ M) (hd : |x - D d| ≤ M) : c = d := by
    rw [abs_le] at hc hd
    rcases lt_trichotomy c d with h | h | h
    · have : (c.val : ℝ) + 1 ≤ d.val := by exact_mod_cast h
      nlinarith
    · exact h
    · have : (d.val : ℝ) + 1 ≤ c.val := by exact_mod_cast h
      nlinarith
  have seg {c u v} {p : ℝ × ℝ} (hp : p ∈ Segment (F (c, u)) (F (c, v))) :
      (p.1 - D c, p.2) ∈ Segment (f c u) (f c v) ∧ |p.1 - D c| ≤ M := by
    obtain ⟨t, h₀, h₁, hx, hy⟩ := hp
    have hx' : p.1 - D c = (f c u).1 + t * ((f c v).1 - (f c u).1) := by
      simp only [F] at hx
      linear_combination hx
    have hu := abs_le.mp (hM (c, u))
    have hv := abs_le.mp (hM (c, v))
    refine ⟨⟨t, h₀, h₁, hx', hy⟩, ?_⟩
    rw [hx', abs_le]
    constructor <;> nlinarith
  have inj : Function.Injective F := by
    rintro ⟨c, u⟩ ⟨d, v⟩ h
    obtain rfl := sep (near rfl) (near h)
    exact congrArg _ (hf c ((hF.mp rfl).symm.trans (hF.mp h)))
  refine .inr ⟨F, inj, fun p q hpq => inj.ne hpq.ne, ?_⟩
  rintro ⟨c, u⟩ ⟨c', v⟩ ⟨d, x⟩ ⟨d', y⟩ h₁ h₂ hne p ⟨hp, hq⟩
  obtain ⟨rfl, huv⟩ := (hH ..).mp h₁
  obtain ⟨rfl, hxy⟩ := (hH ..).mp h₂
  obtain rfl := sep (seg hp).2 (seg hq).2
  have := hm c huv hxy (fun h => hne (by simpa [Set.image_pair] using congrArg (Prod.mk c '' ·) h))
    ⟨(seg hp).1, (seg hq).1⟩
  simpa only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hF] using this

/-- The disjoint union of the layers, as a vertex count and an edge list. The list `cs` has the
layers of the edges, and the vertex `v` of layer `c` becomes `v + n * c`. -/
private def union (i : GraphThicknessInstance) (cs : List ℕ) : Kernel.KernelInstance :=
  (i.2.2 * i.1, (i.2.1.zip cs).map fun p => (p.1.1 + i.1 * p.2, p.1.2 + i.1 * p.2))

/-- The list of the layers that `f` gives to the edges. -/
private abbrev layers {i : GraphThicknessInstance} (f : Fin i.2.1.length → Fin i.2.2) : List ℕ :=
  List.ofFn fun e => (f e).val

variable {i : GraphThicknessInstance} {f : Fin i.2.1.length → Fin i.2.2}

private theorem union_layers (hw : WellFormed i) : (union i (layers f)).2 = List.ofFn fun e =>
    have h := hw.1.2 _ (List.get_mem i.2.1 e)
    ((finProdFinEquiv (f e, (⟨_, h.1⟩ : Fin i.1))).val,
      (finProdFinEquiv (f e, (⟨_, h.2.1⟩ : Fin i.1))).val) :=
  List.ext_getElem (by simp [union]) (by simp [union])

private theorem union_wellFormed (hw : WellFormed i) : Kernel.WellFormed (union i (layers f)) := by
  unfold Kernel.WellFormed
  rw [union_layers hw, List.nodup_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨fun d e h => ?_, fun e => ⟨Fin.isLt _, Fin.isLt _, fun h => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h₁ := congrArg Prod.snd (finProdFinEquiv.injective (Fin.ext h₁))
    have h₂ := congrArg Prod.snd (finProdFinEquiv.injective (Fin.ext h₂))
    exact List.nodup_iff_injective_get.mp hw.1.1
      (Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂))
  · have h := congrArg Prod.snd (finProdFinEquiv.injective (Fin.ext h))
    exact (hw.1.2 _ (List.get_mem i.2.1 e)).2.2.1 (congrArg Fin.val h)

private theorem mem_union (hw : WellFormed i) (c d : Fin i.2.2) (u v : Fin i.1) :
    ((finProdFinEquiv (c, u)).val, (finProdFinEquiv (d, v)).val) ∈ (union i (layers f)).2 ↔
      c = d ∧ (u.val, v.val) ∈ edgeClass i f c := by
  rw [union_layers hw, List.mem_ofFn, edgeClass, List.mem_map]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h₁))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h₂))
    exact ⟨rfl, e, by simp, rfl⟩
  · rintro ⟨rfl, e, he, h⟩
    obtain rfl : f e = c := by simpa using he
    exact ⟨e, by simp only [h]⟩

private theorem union_adj (hw : WellFormed i) (c d : Fin i.2.2) (u v : Fin i.1) :
    ((edgeGraph (i.2.2 * i.1) (union i (layers f)).2).comap finProdFinEquiv).Adj (c, u) (d, v) ↔
      c = d ∧ (edgeGraph i.1 (edgeClass i f c)).Adj u v := by
  simp only [edgeGraph, comap_adj, fromRel_adj, mem_union hw]
  aesop

private theorem planarDec_union (hw : WellFormed i) :
    planarDec (bitEncode (union i (layers f))) = true ↔
      ∀ c, (edgeGraph i.1 (edgeClass i f c)).IsPlanar := by
  let e := Iso.comap finProdFinEquiv (edgeGraph (i.2.2 * i.1) (union i (layers f)).2)
  simp only [planarDec, bitDecode_bitEncode, decide_eq_true_eq, union_wellFormed hw, true_and,
    ← isPlanar_iff_layers (union_adj hw)]
  exact ⟨fun h => planar_of_injective_hom h e.toHom e.injective,
    fun h => planar_of_injective_hom h e.symm.toHom e.symm.injective⟩

/-! ### The list of layers -/

/-- Whether the instance is well formed and the list gives a layer to every edge. -/
private def check : GraphThicknessInstance × List ℕ → Bool
  | ((n, E, K), cs) =>
    decide (E.dedup = E) && E.all (fun e => decide (e.1 < n) && decide (e.2 < n) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) && decide (0 < K) &&
      (decide (cs.length = E.length) && cs.all fun c => decide (c < K))

private theorem check_iff {cs : List ℕ} : check (i, cs) = true ↔
    WellFormed i ∧ ∃ f : Fin i.2.1.length → Fin i.2.2, layers f = cs := by
  obtain ⟨n, E, K⟩ := i
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, and_assoc, ne_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hl, hc⟩
    exact ⟨fun e => ⟨cs[e.val], hc _ (List.getElem_mem _)⟩,
      List.ext_getElem (by simp [hl]) (by simp)⟩
  · rintro ⟨f, rfl⟩
    exact ⟨by simp, by simp⟩

attribute [local fun_prop] PolyRaw.zip

private theorem polyCheck : PolyRaw check := by
  change PolyRaw fun z : GraphThicknessInstance × List ℕ => check ((z.1.1, z.1.2.1, z.1.2.2), z.2)
  fun_prop [check]

private theorem polyUnion : PolyRaw fun z : GraphThicknessInstance × List ℕ => union z.1 z.2 := by
  fun_prop [union]

open Polynomial in
/-- The list of layers has a short encoding, as every layer is below `K`. -/
private theorem length_layers_le : (bitEncode (layers f)).length ≤
    (X * (2 * X + 1) : ℕ[X]).eval (bitEncode i).length := by
  have hi := PolyRaw.length_encode_snd_le i
  refine (PolyRaw.length_encode_list_le (layers f) (bitEncode i).length fun c hc => ?_).trans ?_
  · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hc
    exact (PolyRaw.length_encode_nat_mono (f e).isLt.le).trans
      ((PolyRaw.length_encode_snd_le i.2).trans hi)
  · simp only [List.length_ofFn, eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
    exact Nat.mul_le_mul_right _ ((PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans hi))

/-! ### Membership in NP -/

open Polynomial in
/-- Membership in NP from a verifier on decoded values that also asks whether a problem `M` in NP
accepts the bit string `g (a, b)`, which it computes from the instance `a` and the certificate `b`.
The certificate for the whole test contains one for `M`. -/
private theorem mem_NP_of_consult {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (hα : PolyCanonical α) (hα' : PolyDecodable α) (hβ : PolyCanonical β) (hβ' : PolyDecodable β)
    {L M : DecisionProblem} (hM : M ∈ NP) {P : α → Prop}
    (hL : ∀ x, L x = true ↔ ∃ a, bitDecode x = some a ∧ P a)
    {V : α × β → Bool} (hV : PolyRaw V) {g : α × β → List Bool} (hg : PolyRaw g)
    (hsound : ∀ a b, V (a, b) = true → M (g (a, b)) = true → P a) (q : ℕ[X])
    (hcomplete : ∀ a, P a → ∃ b, V (a, b) = true ∧ M (g (a, b)) = true ∧
      (bitEncode b).length ≤ q.eval (bitEncode a).length) : L ∈ NP := by
  obtain ⟨p, R, hR, hr⟩ := hM
  obtain ⟨s, hs⟩ : ∃ s : ℕ[X], ∀ z, (g z).length ≤ s.eval (bitEncode z).length := by
    obtain ⟨G, hG, he⟩ := hg
    obtain ⟨s, hs⟩ := hG.length_bound
    exact ⟨s, fun z => (PolyRaw.length_le_encode_list (g z)).trans (he z ▸ hs _)⟩
  -- the bound `p` on the certificate for `M` is part of the test, as `R` may accept longer ones
  have hz : PolyRaw fun z : α × β × List Bool => (z.1, z.2.1) := by fun_prop
  have hw : PolyRaw fun z : α × β × List Bool => z.2.2 := by fun_prop
  have hlen := hw.length_comp.decide_lt
    ((hz.comp hg).comp (.of_bits (polyReplicate (p + 1)))).length_comp
  have h := (hz.comp hV).and_comp (hlen.and_comp (((hz.comp hg).pair hw).comp (.of_bitsPair hR)))
  refine mem_NP_of_polyRaw hα hα' (polyCanonical_prod hβ (polyCanonical_list polyCanonical_bool))
    (polyDecodable_prod hβ' (polyDecodable_list polyDecodable_bool)) hL h (fun a b hb => ?_)
    (2 * q + 1 + 3 * p.comp (s.comp (2 * X + 1 + q))) fun a ha => ?_
  · simp only [List.length_replicate, eval_add, eval_one, Nat.lt_add_one_iff, Bool.and_eq_true,
      decide_eq_true_eq] at hb
    exact hsound a b.1 hb.1 ((hr _).mpr ⟨b.2, hb.2⟩)
  · obtain ⟨b, hb, hm, hq⟩ := hcomplete a ha
    obtain ⟨w, hw, hR⟩ := (hr _).mp hm
    refine ⟨(b, w), by simpa [hb, hR, Nat.lt_add_one_iff] using hw, ?_⟩
    have hab : (bitEncode (a, b)).length ≤
        2 * (bitEncode a).length + 1 + q.eval (bitEncode a).length :=
      (PolyRaw.length_encode_prod (a, b)).trans_le (Nat.add_le_add_left hq _)
    have hw := hw.trans (TM2Composition.eval_mono p ((hs _).trans (TM2Composition.eval_mono s hab)))
    simp only [PolyRaw.length_encode_prod, length_bitEncode_bits, eval_add, eval_mul, eval_comp,
      eval_X, eval_one, eval_ofNat]
    omega

/-- **GRAPH THICKNESS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphThickness_mem_NP :
    graphThicknessDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hu : PolyRaw fun z : GraphThicknessInstance × List ℕ => bitEncode (union z.1 z.2) :=
    have ⟨_, hU, he⟩ := polyUnion
    ⟨_, hU.comp Complexity.KeyTheorems.PHCollapse.polyEncode, fun z => congrArg bitEncode (he z)⟩
  refine mem_NP_of_consult
    (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) hc))
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) hd))
    (polyCanonical_list hc) (polyDecodable_list hd) planar_mem_np
    (P := fun i => WellFormed i ∧ GraphThicknessFeasible i) (fun x => ?_) polyCheck hu
    (fun i cs h hp => ?_) _ fun i ⟨hw, f, hf⟩ => ⟨layers f, check_iff.mpr ⟨hw, f, rfl⟩,
      (planarDec_union hw).mpr hf, length_layers_le⟩
  · cases h : bitDecode (α := GraphThicknessInstance) x <;> simp [graphThicknessDec, h]
  · obtain ⟨hw, f, rfl⟩ := check_iff.mp h
    exact ⟨hw, f, (planarDec_union hw).mp hp⟩

end MetaMathlibExt.Complexity.NPComplete.GraphThickness
