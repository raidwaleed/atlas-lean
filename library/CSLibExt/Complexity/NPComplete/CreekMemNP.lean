/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CreekDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# CREEK belongs to NP

A certificate gives a root square and a list of the white squares, each with a rank. The verifier
checks that the instance is well formed, that the root is listed, that every clue equals the number
of squares touching it that are not listed, and that every listed square lies on the board and is
the root or has a listed neighbour of smaller rank. The distances from the root inside the white
region are suitable ranks.

A yes-instance whose canonical encoding has length `n` has an accepted certificate of encoded
length at most `3 * (n + 1) ^ 4`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Creek

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Board (i : CreekInstance) := Fin (rows i) × Fin (cols i)

private abbrev pos {i : CreekInstance} (x : Board i) : ℕ × ℕ := (x.1.val, x.2.val)

private theorem pos_injective {i : CreekInstance} : Function.Injective (pos (i := i)) := by
  intro x y h
  simpa [pos, Prod.ext_iff, Fin.ext_iff] using h

/-! ### The check on decoded values -/

-- The root square, and the white squares with their ranks.
private abbrev Cert := (ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)

-- The squares of the board, row by row.
private def squares (i : CreekInstance) : List (ℕ × ℕ) :=
  (List.range (i.drop 1).length).flatMap fun r =>
    (List.range ((i.headD []).drop 1).length).map fun c => (r, c)

-- The squares `p` and `q` share an edge.
private def near (p q : ℕ × ℕ) : Bool :=
  (decide (p.1 = q.1) && (decide (p.2 + 1 = q.2) || decide (q.2 + 1 = p.2))) ||
    (decide (p.2 = q.2) && (decide (p.1 + 1 = q.1) || decide (q.1 + 1 = p.1)))

-- The square `p` is listed.
private def white (w : Cert) (p : ℕ × ℕ) : Bool := w.2.any fun e => decide (e.1 = p)

-- The number of squares touching the lattice point `(a, b)` that are not listed.
private def blueCount (i : CreekInstance) (w : Cert) (a b : ℕ) : ℕ :=
  ((squares i).filter fun p => !white w p && ((decide (p.1 = a) || decide (p.1 + 1 = a)) &&
    (decide (p.2 = b) || decide (p.2 + 1 = b)))).length

private def goodBoard (i : CreekInstance) : Bool :=
  (decide (1 < i.length) && decide (1 < (i.headD []).length)) &&
    i.all fun row => decide (row.length = (i.headD []).length) && row.all fun e => decide (e < 6)

private def check (z : CreekInstance × Cert) : Bool :=
  (goodBoard z.1 && white z.2 z.2.1) &&
  (z.2.2.all fun e => decide (e.1 ∈ squares z.1) &&
    (decide (e.1 = z.2.1) || z.2.2.any fun f => near e.1 f.1 && decide (f.2 < e.2))) &&
  (List.range z.1.length).all fun a => (List.range (z.1.headD []).length).all fun b =>
    decide (entry z.1 a b = 0) || decide (blueCount z.1 z.2 a b = entry z.1 a b - 1)

private theorem polyRaw_check : PolyRaw check := by
  unfold check goodBoard blueCount white near squares entry
  fun_prop

/-! ### Soundness and completeness -/

private theorem near_iff {i : CreekInstance} (x y : Board i) :
    near (pos x) (pos y) = true ↔ (Grid i).Adj x y := by
  simp only [near, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
  grind

private theorem goodBoard_iff (i : CreekInstance) : goodBoard i = true ↔ WellFormed i := by
  simp only [goodBoard, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  grind

private theorem squares_eq (i : CreekInstance) :
    squares i = (List.finRange (rows i) ×ˢ List.finRange (cols i)).map pos := by
  change _ = ((List.finRange _).flatMap fun r => (List.finRange _).map (Prod.mk r)).map pos
  simp only [squares, List.length_drop, ← List.map_coe_finRange_eq_range]
  simp only [List.flatMap_map, List.map_flatMap, List.map_map]
  rfl

private theorem mem_squares {i : CreekInstance} {p : ℕ × ℕ} :
    p ∈ squares i ↔ ∃ x : Board i, pos x = p := by
  simp [squares_eq]

-- If the squares of the board outside `B` are exactly the listed ones, then `blueCount` counts the
-- squares of `B` touching `(a, b)`.
private theorem card_blue {i : CreekInstance} {w : Cert} {B : Finset (Board i)}
    (hB : ∀ x, white w (pos x) = true ↔ x ∉ B) (a b : ℕ) :
    (B.filter (Touches a b)).card = blueCount i w a b := by
  classical
  rw [blueCount, squares_eq, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup
    (((List.nodup_finRange _).product (List.nodup_finRange _)).filter _)]
  congr 1
  ext x
  have h := hB x
  have hx : x ∈ List.finRange (rows i) ×ˢ List.finRange (cols i) :=
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, Touches]
  grind

private theorem sound {i : CreekInstance} {w : Cert} (h : check (i, w) = true) :
    WellFormed i ∧ CreekFeasible i := by
  classical
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, goodBoard_iff, mem_squares] at h
  obtain ⟨⟨⟨hw, hr⟩, hW⟩, hc⟩ := h
  let B := (Finset.univ : Finset (Board i)).filter fun x => ¬ white w (pos x) = true
  have hB (x) : white w (pos x) = true ↔ x ∉ B := by simp [B]
  refine ⟨hw, B, fun a ha b hb hn => ?_, ?_⟩
  · rw [card_blue hB]
    exact (hc a ha b hb).resolve_left hn
  have mark {x : Board i} (hx : x ∉ B) : ∃ e ∈ w.2, e.1 = pos x := by
    simpa [white] using (hB x).mpr hx
  have unmark {x : Board i} {e} (he : e ∈ w.2) (hx : e.1 = pos x) : x ∉ B :=
    (hB x).mp (List.any_eq_true.mpr ⟨e, he, decide_eq_true hx⟩)
  obtain ⟨e₀, h₀, hr⟩ := List.any_eq_true.mp hr
  obtain ⟨⟨r, hr₀⟩, -⟩ := hW e₀ h₀
  have hr := hr₀.trans (of_decide_eq_true hr)
  let r' : {x | x ∉ B} := ⟨r, unmark h₀ hr₀.symm⟩
  have reach (n : ℕ) : ∀ e ∈ w.2, e.2 = n → ∀ x : {x | x ∉ B}, e.1 = pos x.val →
      ((Grid i).induce {x | x ∉ B}).Reachable x r' := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro e he rfl x hx
      rcases (hW e he).2 with h | ⟨f, hf, hn⟩
      · rw [show x = r' from Subtype.ext (pos_injective (hx.symm.trans (h.trans hr.symm)))]
      · obtain ⟨⟨y, hy⟩, -⟩ := hW f hf
        rw [hx, ← hy, near_iff] at hn
        exact (SimpleGraph.Adj.reachable (v := ⟨y, unmark hf hy.symm⟩) hn.1).trans
          (ih _ hn.2 f hf rfl _ hy.symm)
  have reach (x : {x | x ∉ B}) := (mark x.2).elim fun e he => reach _ e he.1 rfl x he.2
  exact (SimpleGraph.connected_iff _).mpr ⟨fun x y => (reach x).trans (reach y).symm, ⟨r'⟩⟩

-- The certificate built here lists the white squares with their distances from a white root.
private theorem complete {i : CreekInstance} (hw : WellFormed i) (hf : CreekFeasible i) :
    ∃ w : Cert, check (i, w) = true ∧
      (bitEncode w).length ≤ 3 * ((bitEncode i).length + 1) ^ 4 := by
  classical
  obtain ⟨B, hc, hg⟩ := hf
  obtain ⟨r⟩ := hg.nonempty
  let G := (Grid i).induce {x | x ∉ B}
  let W := (Finset.univ : Finset {x | x ∉ B}).toList.map fun x => (pos x.val, G.dist r x)
  have hW {e} : e ∈ W ↔ ∃ x : {x | x ∉ B}, (pos x.val, G.dist r x) = e := by simp [W]
  have hB (x : Board i) : white (pos r.val, W) (pos x) = true ↔ x ∉ B := by
    simp [white, W, pos_injective.eq_iff]
  refine ⟨(pos r.val, W), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, goodBoard_iff, mem_squares, ← card_blue hB]
    refine ⟨⟨⟨hw, (hB _).mpr r.2⟩, fun e he => ?_⟩, fun a ha b hb => ?_⟩
    · obtain ⟨x, rfl⟩ := hW.mp he
      refine ⟨⟨_, rfl⟩, ?_⟩
      by_cases hx : x = r
      · exact .inl (by rw [hx])
      · obtain ⟨y, ha, hy⟩ := SimpleGraph.exists_parent (G := G) hg hx
        exact .inr ⟨_, hW.mpr ⟨y, rfl⟩, (near_iff _ _).mpr ha, by dsimp only; omega⟩
    · exact (em _).imp_right (hc a ha b hb)
  · have hN := PolyRaw.length_le_encode_list i
    have hM := PolyRaw.length_le_encode_list (i.headD [])
    have hh := length_bitEncode_le_of_mem (a := i.headD []) (l := i) (by
      cases i with
      | nil => exact absurd hw.1 (by simp)
      | cons => exact List.mem_cons_self)
    have hR (x : Board i) : (bitEncode (pos x)).length ≤ 3 * (bitEncode i).length + 1 := by
      have h₁ := (size_le_self _).trans x.1.isLt.le
      have h₂ := (size_le_self _).trans x.2.isLt.le
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, pos]
      unfold rows cols at h₁ h₂
      omega
    generalize (bitEncode i).length = N at *
    have hU : Fintype.card {x | x ∉ B} ≤ N * N := by
      refine (Fintype.card_le_of_injective _ Subtype.val_injective).trans ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul ((Nat.sub_le _ _).trans hN) ((Nat.sub_le _ _).trans (by omega))
    have h : (bitEncode W).length ≤ W.length * (2 * (N * N + 6 * N + 3) + 1) := by
      refine length_bitEncode_list_le fun e he => ?_
      obtain ⟨x, rfl⟩ := hW.mp he
      obtain ⟨p, hp, hl⟩ := (hg.preconnected r x).exists_path_of_dist
      have h₁ : G.dist r x < N * N := hl ▸ hp.length_lt.trans_le hU
      have h₂ := size_le_self (G.dist r x)
      have h₃ := hR x
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at h₃ ⊢
      omega
    have hr := hR r
    have h := h.trans (Nat.mul_le_mul_right _ (by simpa [W] using hU))
    rw [length_bitEncode_prod]
    nlinarith

/-! ### Membership in NP -/

/-- **CREEK belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem creek_mem_NP :
    creekDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CreekFeasible i)
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (polyCanonical_prod cp (polyCanonical_list (polyCanonical_prod cp cn)))
    (polyDecodable_prod dp (polyDecodable_list (polyDecodable_prod dp dn)))
    (fun x => ?_) polyRaw_check (fun _ _ => sound) (3 * (Polynomial.X + 1) ^ 4) fun i h => ?_
  · cases hx : bitDecode (α := CreekInstance) x <;> simp [creekDec, hx]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.Creek
