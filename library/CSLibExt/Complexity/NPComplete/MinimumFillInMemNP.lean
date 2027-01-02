/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumFillInDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM FILL-IN belongs to NP

The binary vertex count can be exponentially larger than the input. The certificate that
`complete` builds therefore keeps only fill edges between endpoints of input edges and lists only
those endpoints, in elimination order. The verifier `check` compares vertices by their first
position in the second list of the certificate. It runs through the lists of the instance and of
the certificate, never through all vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Rows := List (ℕ × ℕ)

/-! ### Certificate check -/

-- Whether `x` and `y` are distinct and joined by an entry of `G`, in either orientation.
private def linked (G : Rows) (x y : ℕ) : Bool :=
  !decide (x = y) && (decide ((x, y) ∈ G) || decide ((y, x) ∈ G))

-- The test of fill edges `A` and an order `R` of vertices against the instance `(n, E, K)`.
private def check (z : MinimumFillInInstance × Rows × List ℕ) : Bool :=
  let G := z.1.2.1 ++ z.2.1
  let R := z.2.2
  decide (G.dedup = G) && G.all (fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ G)) &&
    decide (z.2.1.length ≤ z.1.2.2) && G.all (fun e => decide (e.1 ∈ R) && decide (e.2 ∈ R)) &&
    R.all fun v => R.all fun a => R.all fun b => decide (a = b) ||
      decide (R.idxOf a < R.idxOf v) || decide (R.idxOf b < R.idxOf v) ||
      !linked G v a || !linked G v b || linked G a b

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check linked
  fun_prop

private theorem check_iff {i : MinimumFillInInstance} {A : Rows} {R : List ℕ} :
    check (i, A, R) = true ↔ WellFormed (i.1, i.2.1 ++ A, i.2.2) ∧ A.length ≤ i.2.2 ∧
      (∀ e ∈ i.2.1 ++ A, e.1 ∈ R ∧ e.2 ∈ R) ∧ ∀ v ∈ R, ∀ a ∈ R, ∀ b ∈ R, a ≠ b →
        R.idxOf v ≤ R.idxOf a → R.idxOf v ≤ R.idxOf b → linked (i.2.1 ++ A) v a →
          linked (i.2.1 ++ A) v b → linked (i.2.1 ++ A) a b := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.dedup_eq_self, and_assoc,
    or_assoc]
  simp only [or_iff_not_imp_left, not_lt, Bool.not_eq_false, ne_eq]

/-! ### From a certificate to a full ordering -/

private theorem adj_iff {i : MinimumFillInInstance} {A : Rows} {a b : Fin i.1} :
    (GraphAug i A).Adj a b ↔ linked (i.2.1 ++ A) a b := by
  simp [GraphAug, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, linked, Fin.val_inj]

private theorem ends {G : Rows} {R : List ℕ} (h : ∀ e ∈ G, e.1 ∈ R ∧ e.2 ∈ R) {u v : ℕ}
    (m : linked G u v) : u ∈ R ∧ v ∈ R := by
  simp only [linked, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at m
  exact m.2.elim (h _) fun m => (h _ m).symm

private theorem orderByRank {n : ℕ} (r : Fin n → ℕ) :
    ∃ l : List (Fin n), l.Perm (List.finRange n) ∧
      ∀ x y, l.idxOf x < l.idxOf y → r x ≤ r y := by
  let cmp (x y : Fin n) := decide (r x ≤ r y)
  let l := (List.finRange n).mergeSort cmp
  have perm : l.Perm (List.finRange n) := List.mergeSort_perm _ _
  have sorted : l.Pairwise (fun x y => cmp x y = true) :=
    List.pairwise_mergeSort (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp [cmp, le_total]) _
  refine ⟨l, perm, fun x y h => ?_⟩
  have bound (a : Fin n) : l.idxOf a < l.length :=
    List.idxOf_lt_length_iff.mpr (perm.mem_iff.mpr (List.mem_finRange a))
  have rel := List.pairwise_iff_getElem.mp sorted _ _ (bound x) (bound y) h
  simpa only [cmp, decide_eq_true_eq, List.getElem_idxOf] using rel

private theorem sound {i : MinimumFillInInstance} {A : Rows} {R : List ℕ}
    (h : check (i, A, R) = true) : WellFormed i ∧ MinimumFillInFeasible i := by
  obtain ⟨⟨nd, hG⟩, hk, hR, rule⟩ := check_iff.1 h
  obtain ⟨hE, hA, disj⟩ := List.nodup_append.1 nd
  obtain ⟨l, perm, mono⟩ := orderByRank fun x : Fin i.1 => R.idxOf x.val
  simp only [List.mem_append, not_or] at hG
  refine ⟨⟨hE, fun e m => ?_⟩, l, perm, A, hA, hk, fun e m => ?_, fun v a b ab va vb h₁ h₂ => ?_⟩
  · obtain ⟨u, w, ne, rev⟩ := hG e (.inl m)
    exact ⟨u, w, ne, rev.1⟩
  · obtain ⟨u, w, ne, rev⟩ := hG e (.inr m)
    exact ⟨u, w, ne, rev.2, rev.1, fun k => disj e k e m rfl⟩
  · rw [adj_iff] at h₁ h₂ ⊢
    exact rule _ (ends hR h₁).1 _ (ends hR h₁).2 _ (ends hR h₂).2 (fun eq => ab (Fin.ext eq))
      (mono v a va) (mono v b vb) h₁ h₂

/-! ### Restricting witnesses to the input endpoints -/

private theorem complete {i : MinimumFillInInstance} (hw : WellFormed i)
    (hf : MinimumFillInFeasible i) : ∃ (A : Rows) (R : List ℕ), check (i, A, R) = true ∧
      A.length ≤ (2 * i.2.1.length) ^ 2 ∧ R.length ≤ 2 * i.2.1.length ∧ ∀ x ∈ R, x < i.1 := by
  obtain ⟨l, perm, A, nd, budget, legal, perfect⟩ := hf
  let V := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have size : V.length = 2 * i.2.1.length := by simp [V, two_mul]
  have left {e} (m : e ∈ i.2.1) : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem m),
      List.mem_append_right _ (List.mem_map_of_mem m)⟩
  have bound {x} (m : x ∈ V) : x < i.1 := by
    simp only [V, List.mem_append, List.mem_map] at m
    obtain ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ := m
    exacts [(hw.2 e he).1, (hw.2 e he).2.1]
  let B := A.filter fun e => decide (e.1 ∈ V ∧ e.2 ∈ V)
  have hB {e} : e ∈ B ↔ e ∈ A ∧ e.1 ∈ V ∧ e.2 ∈ V := by simp [B]
  have keep {x y : Fin i.1} (hx : x.val ∈ V) (hy : y.val ∈ V) :
      linked (i.2.1 ++ B) x y ↔ (GraphAug i A).Adj x y := by
    rw [adj_iff]
    simp [linked, hB, hx, hy]
  let S := l.filter fun x => decide (x.val ∈ V)
  have hS {x} : x ∈ S ↔ x.val ∈ V := by simp [S, perm.mem_iff]
  have ndl : l.Nodup := perm.nodup_iff.2 (List.nodup_finRange _)
  let R := S.map Fin.val
  have hR {x} : x ∈ R ↔ x ∈ V := by
    simp only [R, List.mem_map, hS]
    exact ⟨fun ⟨_, h, eq⟩ => eq ▸ h, fun h => ⟨⟨x, bound h⟩, h, rfl⟩⟩
  have ndR : R.Nodup := (ndl.filter _).map Fin.val_injective
  have idx (p) (hp : p < S.length) : R.idxOf S[p].val = p :=
    (congrArg R.idxOf (List.getElem_map _)).symm.trans
      (ndR.idxOf_getElem p (by simpa [R] using hp))
  have sorted : S.Pairwise fun x y => l.idxOf x < l.idxOf y :=
    (List.pairwise_iff_getElem.2 fun p q hp hq h => by
      rwa [ndl.idxOf_getElem, ndl.idxOf_getElem]).filter _
  have strict {x y : Fin i.1} (hx : x.val ∈ V) (hy : y.val ∈ V) (ne : x ≠ y)
      (le : R.idxOf x.val ≤ R.idxOf y.val) : l.idxOf x < l.idxOf y := by
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem (hS.2 hx)
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (hS.2 hy)
    rw [idx, idx] at le
    exact List.pairwise_iff_getElem.1 sorted p q hp hq
      (lt_of_le_of_ne le fun eq => ne (by simp only [eq]))
  have hb : B.Nodup := nd.filter _
  refine ⟨B, R, check_iff.2 ⟨⟨?_, ?_⟩, (List.length_filter_le _ _).trans budget, ?_, ?_⟩, ?_, ?_,
    fun _ m => bound (hR.1 m)⟩
  · exact List.nodup_append.2 ⟨hw.1, hb, fun e m f k eq =>
      (legal f (hB.1 k).1).2.2.2.2.2 (eq ▸ m)⟩
  · intro e m
    simp only [List.mem_append, hB, not_or, not_and] at m ⊢
    obtain m | ⟨m, -⟩ := m
    · obtain ⟨u, v, ne, rev⟩ := hw.2 e m
      exact ⟨u, v, ne, rev, fun k => absurd m (legal _ k).2.2.2.2.1⟩
    · obtain ⟨u, v, ne, rev, old, -⟩ := legal e m
      exact ⟨u, v, ne, old, fun k => absurd k rev⟩
  · intro e m
    rw [hR, hR]
    exact (List.mem_append.1 m).elim left fun m => (hB.1 m).2
  · simp only [R, List.forall_mem_map, hS]
    intro v hv a ha b hb ne le₁ le₂ h₁ h₂
    rw [keep hv ha] at h₁
    rw [keep hv hb] at h₂
    exact (keep ha hb).2 (perfect v a b (fun h => ne (congrArg Fin.val h))
      (strict hv ha h₁.ne le₁) (strict hv hb h₂.ne le₂) h₁ h₂)
  · have hs : B ⊆ V ×ˢ V := fun _ m => List.mem_product.2 (hB.1 m).2
    simpa only [List.length_product, size, pow_two] using hb.length_le_of_subset hs
  · rw [← size]
    exact ndR.length_le_of_subset fun _ => hR.1

/-- **MINIMUM FILL-IN (CHORDAL COMPLETION) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumFillIn_mem_NP :
    minimumFillInDec ∈ Cslib.Complexity.NP := by
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have rows' := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumFillInFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod rows' polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod rows polyDecodable_nat))
    (polyCanonical_prod rows' (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod rows (polyDecodable_list polyDecodable_nat))
    (fun x => ?_) polyRaw_check (fun _ _ => sound)
    (2 * ((2 * .X) ^ 2 * (2 * (3 * .X + 1) + 1)) + 1 + 2 * .X * (2 * .X + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := MinimumFillInInstance) x <;> simp [minimumFillInDec, hx]
  · obtain ⟨A, R, hc, hA, hR, lt⟩ := complete hw hf
    refine ⟨(A, R), hc, ?_⟩
    have hn := PolyRaw.length_encode_fst_le i
    rw [BinaryNatEncoding.length_bitEncode] at hn
    have hm := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have hA' := PolyRaw.length_encode_list_le A (3 * (bitEncode i).length + 1) fun e m => by
      obtain ⟨h₁, h₂, -⟩ := (check_iff.1 hc).1.2 e (List.mem_append_right _ m)
      have := (Nat.size_le_size h₁.le).trans hn
      have := (Nat.size_le_size h₂.le).trans hn
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    have hR' := PolyRaw.length_encode_list_le R (bitEncode i).length fun x m => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (lt x m).le).trans hn
    have scale := Nat.mul_le_mul_left 2 hm
    have hA'' := hA'.trans (Nat.mul_le_mul_right _ (hA.trans (Nat.pow_le_pow_left scale 2)))
    have hR'' := hR'.trans (Nat.mul_le_mul_right _ (hR.trans scale))
    simpa only [PolyRaw.length_encode_prod (A, R), Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] using
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hA'') 1) hR''

end MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
