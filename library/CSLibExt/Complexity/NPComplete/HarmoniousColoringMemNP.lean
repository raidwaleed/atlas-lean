/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HarmoniousColoringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# HARMONIOUS COLORING belongs to NP

This module proves `harmoniousColoring_mem_NP` with `mem_NP_of_polyRaw`. A certificate for an
instance `(n, E, K)` is a list of colors, read along the endpoints of the edges of `E` in order:
the color of a vertex is the entry at its first occurrence among these endpoints, and `0` if there
is no such entry (`color`). The verifier `check` tests that the instance is well formed, that every
entry of the certificate is below `K`, that the endpoints of each edge get different colors, and
that two edges with the same unordered pair of colors are the same edge.

`sound` reads a harmonious coloring off an accepted certificate. Conversely, for a well-formed
instance with a harmonious coloring in colors `Fin K`, `complete` lists the colors of the endpoints
of the edges. This list is accepted and has `2 |E|` entries below `K`, so its encoding has at most
`2 L (2 L + 1)` bits, where `L` is the length of the encoding of the instance. Vertices and colors
are only compared, never enumerated, so this bound holds also when `n` and `K` are large.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The verifier -/

/-- The endpoints of the edges of `E`, in order. -/
private def ends (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

/-- The color of the vertex `v`: the entry of `cs` at the first occurrence of `v` in `ends E`, and
`0` if there is no such entry. -/
private def color (E : List (ℕ × ℕ)) (cs : List ℕ) (v : ℕ) : ℕ := cs.getD ((ends E).idxOf v) 0

/-- The verifier on an instance `(n, E, K)` and a list `cs` of colors: the instance is well formed,
the entries of `cs` are below `K`, the endpoints of each edge get different colors, and two edges
with the same unordered pair of colors are the same edge. -/
private def check (z : HarmoniousColoringInstance × List ℕ) : Bool :=
  let E := z.1.2.1
  let c := color E z.2
  decide (0 < z.1.2.2) && decide (E.dedup = E) && z.2.all (fun a => decide (a < z.1.2.2)) &&
    E.all fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && !decide ((e.2, e.1) ∈ E) &&
      !decide (c e.1 = c e.2) &&
      E.all fun f => decide (e = f) || !(decide (c e.1 = c f.1) && decide (c e.2 = c f.2) ||
        decide (c e.1 = c f.2) && decide (c e.2 = c f.1))

private theorem polyCheck : PolyRaw check := by
  unfold check color ends
  dsimp only
  fun_prop

/-- `check` accepts `cs` on `(n, E, K)` exactly when `(n, E, K)` is well formed, the entries of `cs`
are below `K`, the endpoints of each edge get different colors, and two edges with the same
unordered pair of colors are the same edge. -/
private theorem check_iff {n K : ℕ} {E : List (ℕ × ℕ)} {cs : List ℕ} :
    check ((n, E, K), cs) = true ↔ WellFormed (n, E, K) ∧ (∀ a ∈ cs, a < K) ∧
      (∀ e ∈ E, color E cs e.1 ≠ color E cs e.2) ∧ ∀ e ∈ E, ∀ f ∈ E,
        s(color E cs e.1, color E cs e.2) = s(color E cs f.1, color E cs f.2) → e = f := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨⟨hK, hnd⟩, hcs⟩, h⟩
    exact ⟨⟨⟨hnd, fun e he => ⟨(h e he).1.1.1.1, (h e he).1.1.1.2,
      fun hl => (h e he).1.2 (congrArg _ hl), (h e he).1.1.2⟩⟩, hK⟩, hcs,
      fun e he => (h e he).1.2, fun e he f hf hc => ((h e he).2 f hf).resolve_right (not_not.2 hc)⟩
  · rintro ⟨⟨⟨hnd, hE⟩, hK⟩, hcs, hne, hinj⟩
    exact ⟨⟨⟨hK, hnd⟩, hcs⟩, fun e he => ⟨⟨⟨⟨(hE e he).1, (hE e he).2.1⟩, (hE e he).2.2.2⟩,
      hne e he⟩, fun f hf => or_iff_not_imp_right.2 fun hc => hinj e he f hf (not_not.1 hc)⟩⟩

/-! ### Soundness and completeness -/

/-- **An accepted certificate gives a harmonious coloring.** If `check` accepts some list of colors
on `i`, then `i` is well formed and its graph has a harmonious coloring with colors `Fin K`, where
`K` is the bound of `i`. -/
private theorem sound (i : HarmoniousColoringInstance) (cs : List ℕ) (h : check (i, cs) = true) :
    WellFormed i ∧ HarmoniousColoringFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hcs, hne, hinj⟩ := check_iff.1 h
  have hlt (v : ℕ) : color E cs v < K := by
    rw [color, List.getD_eq_getElem?_getD]
    cases hv : cs[(ends E).idxOf v]? with
    | none => exact hw.2
    | some a => exact hcs a (List.mem_of_getElem? hv)
  -- An edge of the graph is an entry of `E` up to orientation.
  have hadj {u v : Fin n} (huv : (Graph (n, E, K)).Adj u v) :
      ∃ e ∈ E, s(e.1, e.2) = s((u : ℕ), (v : ℕ)) := by
    rcases huv.2 with h | h
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, Sym2.eq_swap⟩
  refine ⟨hw, SimpleGraph.Coloring.mk (fun v => ⟨color E cs v, hlt v⟩) fun {u v} huv hc => ?_,
    fun u v x y huv hxy hc => ?_⟩
  · rcases huv.2 with h | h
    · exact hne _ h (congrArg Fin.val hc)
    · exact hne _ h (congrArg Fin.val hc).symm
  · obtain ⟨e, he, hu⟩ := hadj huv
    obtain ⟨f, hf, hx⟩ := hadj hxy
    have hef := hinj e he f hf ((congrArg (Sym2.map (color E cs)) hu).trans
      ((congrArg (Sym2.map Fin.val) hc).trans (congrArg (Sym2.map (color E cs)) hx).symm))
    exact Sym2.map.injective Fin.val_injective (hu.symm.trans (hef ▸ hx))

/-- **A harmonious coloring gives an accepted certificate.** If `i` is well formed and its graph has
a harmonious coloring with colors `Fin K`, where `K` is the bound of `i`, then `check` accepts on
`i` some list of colors whose encoding has at most `2 L (2 L + 1)` bits, where `L` is the length of
the encoding of `i`. -/
private theorem complete (i : HarmoniousColoringInstance)
    (h : WellFormed i ∧ HarmoniousColoringFeasible i) :
    ∃ cs, check (i, cs) = true ∧ (bitEncode cs).length ≤
      (2 * Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, c, hc⟩ := h
  -- The color of a vertex, and `0` off the vertex set.
  let col : ℕ → ℕ := fun v => if h : v < n then (c ⟨v, h⟩ : ℕ) else 0
  have hcol (v : Fin n) : col v = c v := by simp [col]
  have hlt (v : ℕ) : col v < K := by
    by_cases h : v < n
    · exact (hcol ⟨v, h⟩).trans_lt (c ⟨v, h⟩).isLt
    · simpa [col, h] using hw.2
  have hcolor {v : ℕ} (hv : v ∈ ends E) : color E ((ends E).map col) v = col v := by
    simp [color, List.getD_eq_getElem?_getD, List.getElem?_idxOf hv]
  have hends {e : ℕ × ℕ} (he : e ∈ E) : e.1 ∈ ends E ∧ e.2 ∈ ends E :=
    ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩
  -- An entry of `E` is an edge of the graph.
  have hadj {e : ℕ × ℕ} (he : e ∈ E) :
      ∃ u v : Fin n, e = (u.val, v.val) ∧ (Graph (n, E, K)).Adj u v :=
    have h := hw.1.2 e he
    ⟨⟨e.1, h.1⟩, ⟨e.2, h.2.1⟩, rfl, fun hl => h.2.2.1 (congrArg Fin.val hl), Or.inl he⟩
  refine ⟨(ends E).map col, check_iff.2 ⟨hw, ?_, fun e he => ?_, fun e he f hf h => ?_⟩, ?_⟩
  · simpa using fun v _ => hlt v
  · rw [hcolor (hends he).1, hcolor (hends he).2]
    obtain ⟨u, v, rfl, huv⟩ := hadj he
    simpa [hcol, Fin.val_inj] using c.valid huv
  · rw [hcolor (hends he).1, hcolor (hends he).2, hcolor (hends hf).1, hcolor (hends hf).2] at h
    have hrev := (hw.1.2 e he).2.2.2
    obtain ⟨u, v, rfl, huv⟩ := hadj he
    obtain ⟨x, y, rfl, hxy⟩ := hadj hf
    simp only [hcol] at h
    rcases Sym2.eq_iff.1 (hc u v x y huv hxy (Sym2.map.injective Fin.val_injective h)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hf hrev
  · have hb := PolyRaw.length_encode_list_le ((ends E).map col) (bitEncode (n, E, K)).length
      fun a ha => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
        have := Nat.size_le_size (hlt v).le
        simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
        omega
    have hE : (ends E).length ≤ 2 * (bitEncode (n, E, K)).length := by
      have := PolyRaw.length_le_encode_list E
      simp only [ends, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
        List.sum_replicate, smul_eq_mul, PolyRaw.length_encode_prod]
      omega
    rw [List.length_map] at hb
    simpa using hb.trans (Nat.mul_le_mul_right _ hE)

/-! ### Membership in NP -/

/-- **HARMONIOUS COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem harmoniousColoring_mem_NP :
    harmoniousColoringDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) polyCheck sound _ complete
  cases h : bitDecode (α := HarmoniousColoringInstance) x <;> simp [harmoniousColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring
