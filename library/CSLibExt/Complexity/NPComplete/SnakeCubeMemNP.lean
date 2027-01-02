/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SnakeCubeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SNAKE CUBE belongs to NP

This module proves `snakeCube_mem_NP`: the decision problem `snakeCubeDec` of
`CSLibExt.Complexity.NPComplete.SnakeCubeDefs` lies in `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SnakeCube

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The certificate lists one entry per position of the chain: the coordinates of its cell, then
-- the axis and sign of its entry face and of its exit face.
private abbrev Entry := (ℕ × ℕ × ℕ) × (ℕ × Bool) × (ℕ × Bool)

/-! ### The checks on decoded entries -/

/-- Compares the coordinates `xj` and `yj` along axis `j` with the axis `a` and sign `s` of a
face: when `a = j`, `yj = xj + 1` if `s` and `xj = yj + 1` otherwise; when `a ≠ j`, `yj = xj`. -/
private def axisStep (j a xj yj : ℕ) (s : Bool) : Bool :=
  (decide (a = j) && ((s && decide (yj = xj + 1)) || (!s && decide (xj = yj + 1)))) ||
    (!decide (a = j) && decide (yj = xj))

/-- `axisStep` holds along axes `0`, `1` and `2` for the coordinates of `x` and `y` and the face
`f`. When the axis of `f` is below `3`, this says that the cell `y` lies across the face `f` of
the cell `x`. -/
private def across (x : ℕ × ℕ × ℕ) (f : ℕ × Bool) (y : ℕ × ℕ × ℕ) : Bool :=
  axisStep 0 f.1 x.1 y.1 f.2 && axisStep 1 f.1 x.2.1 y.2.1 f.2 &&
    axisStep 2 f.1 x.2.2 y.2.2 f.2

/-- `across` holds for the cell of `t`, the exit face of `t` and the cell of `u`, and the entry
face of `u` has the axis of that exit face and the other sign. When the exit axis of `t` is below
`3`, this says that the entry `u` follows the entry `t`: its cell lies across the exit face of
`t`, and it is entered through that face, seen from the other side. -/
private def stepOk (t u : Entry) : Bool :=
  across t.1 t.2.2 u.1 && decide (u.2.1.1 = t.2.2.1) && (u.2.1.2 == !t.2.2.2)

/-- For a turn (`true`), the entry and exit axes of `t` differ; for a straight cube (`false`), they
agree and the signs differ. When both axes are below `3`, this says that the faces of the entry `t`
fit the symbol `b`: on different axes for a turn, opposite for a straight cube. -/
private def symOk (b : Bool) (t : Entry) : Bool :=
  (b && !decide (t.2.1.1 = t.2.2.1)) ||
    (!b && decide (t.2.1.1 = t.2.2.1) && (t.2.1.2 == !t.2.2.2))

/-- The coordinates of the entry `t` are below `N` and its axes below `3`. -/
private def inRange (N : ℕ) (t : Entry) : Bool :=
  decide (t.1.1 < N) && decide (t.1.2.1 < N) && decide (t.1.2.2 < N) &&
    decide (t.2.1.1 < 3) && decide (t.2.2.1 < 3)

/-- A list of entries describing a folding of the chain `syms` into the `N × N × N` cube. -/
private def Fold (N : ℕ) (syms : List Bool) (L : List Entry) : Prop :=
  L.length = syms.length ∧ L.all (inRange N) = true ∧
    (syms.zip L).all (fun p => symOk p.1 p.2) = true ∧
    L.IsChain (fun t u => stepOk t u = true) ∧ (L.map Prod.fst).Nodup

/-! ### Entries and foldings -/

/-- The coordinates of a cell, as a triple. -/
private def tri {N : ℕ} (x : Cell N) : ℕ × ℕ × ℕ := ((x 0 : ℕ), (x 1 : ℕ), (x 2 : ℕ))

/-- Coordinate `j` of a triple. -/
private def coord (x : ℕ × ℕ × ℕ) (j : Fin 3) : ℕ :=
  if j = 0 then x.1 else if j = 1 then x.2.1 else x.2.2

private theorem forall_fin3 (P : Fin 3 → Prop) : (∀ b, P b) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ b => by fin_cases b <;> assumption⟩

/-- The cell with the coordinates of a triple below `N`. -/
private def mkCell {N : ℕ} (x : ℕ × ℕ × ℕ) (h : x.1 < N ∧ x.2.1 < N ∧ x.2.2 < N) : Cell N :=
  fun j => ⟨coord x j, by fin_cases j <;> simp [coord, h.1, h.2.1, h.2.2]⟩

private theorem tri_mkCell {N : ℕ} (x : ℕ × ℕ × ℕ) (h : x.1 < N ∧ x.2.1 < N ∧ x.2.2 < N) :
    tri (mkCell x h) = x := by
  simp [tri, mkCell, coord]

private theorem tri_injective {N : ℕ} : Function.Injective (tri (N := N)) := by
  intro x y h
  simp only [tri, Prod.mk.injEq] at h
  funext j
  fin_cases j <;> exact Fin.ext (by simp_all)

private theorem across_iff {N : ℕ} (x y : Cell N) (f : Fin 3 × Bool) :
    across (tri x) ((f.1 : ℕ), f.2) (tri y) = true ↔ Across x f y := by
  obtain ⟨a, s⟩ := f
  simp only [across, axisStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [Across, tri, forall_fin3]
  fin_cases a <;> cases s <;> simp [Fin.ext_iff] <;> tauto

private theorem stepOk_iff {N : ℕ} (x y : Cell N) (e o e' o' : Fin 3 × Bool) :
    stepOk (tri x, ((e.1 : ℕ), e.2), ((o.1 : ℕ), o.2))
        (tri y, ((e'.1 : ℕ), e'.2), ((o'.1 : ℕ), o'.2)) = true ↔
      Across x o y ∧ e' = opp o := by
  simp only [stepOk, Bool.and_eq_true, across_iff, decide_eq_true_eq, beq_iff_eq, opp,
    Prod.ext_iff, Fin.ext_iff, and_assoc]

private theorem symOk_iff (b : Bool) (x : ℕ × ℕ × ℕ) (e o : Fin 3 × Bool) :
    symOk b (x, ((e.1 : ℕ), e.2), ((o.1 : ℕ), o.2)) = true ↔
      if b then e.1 ≠ o.1 else e = opp o := by
  cases b <;> simp [symOk, opp, Prod.ext_iff, Fin.ext_iff]

private theorem inRange_iff {N : ℕ} {t : Entry} :
    inRange N t = true ↔
      (t.1.1 < N ∧ t.1.2.1 < N ∧ t.1.2.2 < N) ∧ t.2.1.1 < 3 ∧ t.2.2.1 < 3 := by
  simp [inRange, and_assoc]

-- A folding read off the cells and faces of a folded state, and conversely.
private theorem feasible_iff {N : ℕ} {syms : List Bool} (hlen : syms.length = N ^ 3) :
    SnakeCubeFeasible (N, syms) ↔ ∃ L, Fold N syms L := by
  unfold SnakeCubeFeasible
  dsimp only
  constructor
  · rintro ⟨c, e, o, hc, hstep, hsym⟩
    let f : Fin (N ^ 3) → Entry := fun k =>
      (tri (c k), (((e k).1 : ℕ), (e k).2), (((o k).1 : ℕ), (o k).2))
    have hL : ∀ (i : ℕ) (h : i < (List.ofFn f).length), (List.ofFn f)[i] =
        f ⟨i, by simpa using h⟩ := fun i h => List.getElem_ofFn ..
    refine ⟨List.ofFn f, by simp [hlen], ?_, ?_, ?_, ?_⟩
    · rw [List.all_eq_true]
      intro t ht
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
      simp [f, inRange, tri]
    · rw [List.all_eq_true]
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi' : i < N ^ 3 := by simp at hi; omega
      have hs := hsym ⟨i, hi'⟩
      rw [List.getElem_zip, hL]
      simp only at hs ⊢
      rw [List.getD_eq_getElem _ _ (by omega)] at hs
      exact (symOk_iff _ _ _ _).mpr hs
    · refine List.isChain_iff_getElem.mpr fun i hi => ?_
      have hi' : i + 1 < N ^ 3 := by simpa using hi
      rw [hL, hL]
      exact (stepOk_iff _ _ _ _ _ _).mpr (hstep ⟨i, by omega⟩ hi')
    · rw [List.map_ofFn]
      exact List.nodup_ofFn.mpr (tri_injective.comp hc.1)
  · rintro ⟨L, hlenL, hrange, hsymL, hchain, hnodup⟩
    have hk (k : Fin (N ^ 3)) : k.1 < L.length := by omega
    have hb (k : Fin (N ^ 3)) := inRange_iff.mp (List.all_eq_true.mp hrange _
      (List.getElem_mem (hk k)))
    let c : Fin (N ^ 3) → Cell N := fun k => mkCell (L[k.1]'(hk k)).1 (hb k).1
    let e : Fin (N ^ 3) → Fin 3 × Bool := fun k =>
      (⟨(L[k.1]'(hk k)).2.1.1, (hb k).2.1⟩, (L[k.1]'(hk k)).2.1.2)
    let o : Fin (N ^ 3) → Fin 3 × Bool := fun k =>
      (⟨(L[k.1]'(hk k)).2.2.1, (hb k).2.2⟩, (L[k.1]'(hk k)).2.2.2)
    have hent (k : Fin (N ^ 3)) : L[k.1]'(hk k) =
        (tri (c k), (((e k).1 : ℕ), (e k).2), (((o k).1 : ℕ), (o k).2)) := by
      simp only [c, e, o, tri_mkCell]
    refine ⟨c, e, o, ?_, ?_, ?_⟩
    · refine (Fintype.bijective_iff_injective_and_card c).mpr ⟨fun i j hij => ?_, by simp⟩
      have h1 : (L.map Prod.fst)[i.1]'(by rw [List.length_map]; exact hk i) =
          (L.map Prod.fst)[j.1]'(by rw [List.length_map]; exact hk j) := by
        simp only [List.getElem_map]
        rw [← tri_mkCell (L[i.1]'(hk i)).1 (hb i).1, ← tri_mkCell (L[j.1]'(hk j)).1 (hb j).1]
        exact congrArg tri hij
      exact Fin.ext ((hnodup.getElem_inj_iff).mp h1)
    · intro k h
      have hs := List.isChain_iff_getElem.mp hchain k.1 (by omega)
      rw [hent k, hent ⟨k.1 + 1, h⟩] at hs
      exact (stepOk_iff _ _ _ _ _ _).mp hs
    · intro k
      have hz : k.1 < (syms.zip L).length := by simp; omega
      have hs := List.all_eq_true.mp hsymL _ (List.getElem_mem hz)
      rw [List.getElem_zip] at hs
      simp only at hs
      rw [hent k] at hs
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact (symOk_iff _ _ _ _).mp hs

/-! ### The verifier on decoded entries -/

/-- Accept exactly when the instance is well formed and the entries describe a folding of its
chain. -/
private def check (z : SnakeCubeInstance × List Entry) : Bool :=
  @decide (WellFormed z.1 ∧ Fold z.1.1 z.1.2 z.2) (by unfold WellFormed Fold; infer_instance)

private theorem chain_iff (L : List Entry) :
    L.IsChain (fun t u => stepOk t u = true) ↔
      (L.zip L.tail).all (fun p => stepOk p.1 p.2) = true := by
  induction L with
  | nil => simp
  | cons t L ih =>
    cases L with
    | nil => simp
    | cons u L =>
      simp only [List.isChain_cons_cons, List.tail_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true] at ih ⊢
      rw [ih]

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail in
private theorem polyCheck : PolyRaw check := by
  unfold check WellFormed Fold
  simp only [chain_iff, ← List.dedup_eq_self, Bool.decide_and, Bool.decide_coe]
  unfold inRange symOk stepOk across axisStep
  simp only [Bool.beq_eq_decide_eq, pow_succ, pow_zero, one_mul]
  fun_prop

/-! ### Certificate size -/

-- In a folding, each coordinate uses at most `N.size` bits. The instance uses at least
-- `2 * N.size` bits for its framed side length and at least one bit per symbol.
private theorem cert_length_le {N : ℕ} {syms : List Bool} {L : List Entry} (hF : Fold N syms L) :
    let n := (bitEncode (N, syms)).length
    (bitEncode L).length ≤ n * (2 * (5 * n + 24) + 1) := by
  dsimp only
  have hlen : L.length ≤ (bitEncode (N, syms)).length :=
    hF.1.le.trans ((PolyRaw.length_le_encode_list syms).trans
      (PolyRaw.length_encode_snd_le (N, syms)))
  refine (PolyRaw.length_encode_list_le L _ fun t ht => ?_).trans (Nat.mul_le_mul_right _ hlen)
  obtain ⟨⟨h₀, h₁, h₂⟩, ha, hb⟩ := inRange_iff.mp (List.all_eq_true.mp hF.2.1 t ht)
  have s₀ := Nat.size_le_size h₀.le
  have s₁ := Nat.size_le_size h₁.le
  have s₂ := Nat.size_le_size h₂.le
  have sa : t.2.1.1.size ≤ 2 := Nat.size_le.mpr (ha.trans_le (by norm_num))
  have sb : t.2.2.1.size ≤ 2 := Nat.size_le.mpr (hb.trans_le (by norm_num))
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, PolyRaw.encode_bool,
    List.length_singleton]
  omega

/-- **SNAKE CUBE belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem snakeCube_mem_NP :
    snakeCubeDec ∈ Cslib.Complexity.NP := by
  have face := polyCanonical_prod polyCanonical_nat polyCanonical_bool
  have face' := polyDecodable_prod polyDecodable_nat polyDecodable_bool
  have cell := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have cell' := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i : SnakeCubeInstance => WellFormed i ∧ SnakeCubeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list polyCanonical_bool))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_bool))
    (polyCanonical_list (polyCanonical_prod cell (polyCanonical_prod face face)))
    (polyDecodable_list (polyDecodable_prod cell' (polyDecodable_prod face' face')))
    ?_ polyCheck ?_ (Polynomial.X * (2 * (5 * Polynomial.X + 24) + 1)) ?_
  · intro x
    cases h : bitDecode (α := SnakeCubeInstance) x <;> simp [snakeCubeDec, h]
  · rintro ⟨N, syms⟩ L h
    simp only [check, decide_eq_true_eq] at h
    exact ⟨h.1, (feasible_iff h.1.2).mpr ⟨L, h.2⟩⟩
  · rintro ⟨N, syms⟩ ⟨hwf, hfeas⟩
    obtain ⟨L, hL⟩ := (feasible_iff hwf.2).mp hfeas
    refine ⟨L, ?_, by simpa using cert_length_le hL⟩
    simp [check, hwf, hL]

end MetaMathlibExt.Complexity.NPComplete.SnakeCube
