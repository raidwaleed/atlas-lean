/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Seed
public import MathlibExt.Combinatorics.RotationMapWalk
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time construction of padded expander tables

Iterate squaring followed by the zig-zag product until the number of vertices reaches the
requested unary size. An iteration is a list map with two calls to the preceding rotation
table. The other rotations are fixed tables of the seed. The first row index is the vertex,
the second the port. Each entry records the other vertex and its return port.

The recursion is that of `RotationMap.zigzagFamily`, due to O. Reingold, S. Vadhan and
A. Wigderson, *Entropy waves, the zig-zag graph product, and new constant-degree expanders*,
Ann. of Math. 155 (2002), Section 1.2, as credited in
`MathlibExt.Combinatorics.ZigZagExpanderFamily`.
-/

noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

public abbrev Rotations := List (List (ℕ × ℕ))

@[expose] public def turn (T : Rotations) (x i : ℕ) := (T.getD x []).getD i (0, 0)

namespace Seed

variable (S : Seed)

public abbrev Ports := S.L × S.L
@[expose] public def base := Fintype.card S.K
@[expose] public def degree := Fintype.card S.Ports

private def key : S.K ≃ Fin S.base := Fintype.equivFin _
private def label : S.Ports ≃ Fin S.degree := Fintype.equivFin _

public theorem degree_pos : 0 < S.degree := by
  rw [degree, Fintype.card_prod]
  have := S.nontrivial
  positivity

public theorem base_ge : 2 ≤ S.base := by
  rw [base, ← Fintype.card_congr S.size, Fintype.card_prod]
  change 2 ≤ S.degree * S.degree
  have hd : 2 ≤ S.degree := by
    rw [degree, Fintype.card_prod]
    exact le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul S.nontrivial S.nontrivial)
  exact le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hd hd)

private def lookup {α : Type} {k : ℕ} (f : Fin k → α) (i : ℕ) (d : α) :=
  (List.ofFn f).getD i d

private theorem lookup_fin {α : Type} {k : ℕ} (f : Fin k → α) (i : Fin k) (d : α) :
    lookup f i d = f i := by
  unfold lookup
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private def circuit (j : S.Ports) (k : S.K) : ℕ × ℕ × Rotations :=
  let a := S.graph.rot (k, j.1)
  let b := S.size.symm a.1
  ((S.label b.1).val, (S.label b.2).val,
    List.ofFn fun i : Fin S.degree => List.ofFn fun h : Fin S.degree =>
      let c := S.graph.rot (S.size (S.label.symm i, S.label.symm h), j.2)
      ((S.key c.1).val, (S.label (c.2, a.2)).val))

private def update (T : Rotations) (z : ℕ) (j : S.Ports) : ℕ × ℕ :=
  let c := lookup (fun k => S.circuit j (S.key.symm k)) (z % S.base) (0, 0, [])
  let a := turn T (z / S.base) c.1
  let b := turn T a.1 c.2.1
  let r := turn c.2.2 b.2 a.2
  (r.1 + S.base * b.1, r.2)

private def grow (T : Rotations) : Rotations :=
  (List.range (T.flatMap fun _ => List.range S.base).length).map fun z =>
    (List.finRange S.degree).map fun j => S.update T z (S.label.symm j)

private def init : Rotations :=
  List.ofFn fun x : Fin S.base => List.ofFn fun i : Fin S.degree =>
    let p := S.graph.square.rot (S.key.symm x, S.label.symm i)
    ((S.key p.1).val, (S.label p.2).val)

private def step (xs : List Unit) (T : Rotations) : Rotations :=
  if T.length < xs.length then S.grow T else T

public def build (xs : List Unit) : Rotations :=
  (S.step xs)^[xs.length] S.init

private def Represents {V : Type} (T : Rotations) (G : RotationMap V S.Ports)
    (e : V ≃ Fin T.length) : Prop :=
  (∀ row ∈ T, row.length = S.degree) ∧
    ∀ x i, turn T (e x) (S.label i) = ((e (G.rot (x, i)).1).val, (S.label (G.rot (x, i)).2).val)

private def Valid (T : Rotations) : Prop :=
  ∃ G : RotationMap (Fin T.length) S.Ports,
    G.IsNDLambdaGraph (2 / 5) ∧ S.Represents T G (Equiv.refl _)

private theorem valid_of_rep {V : Type} [Fintype V] [DecidableEq V] {T : Rotations}
    {G : RotationMap V S.Ports} {e : V ≃ Fin T.length} (hG : G.IsNDLambdaGraph (2 / 5))
    (h : S.Represents T G e) : S.Valid T := by
  refine ⟨G.mapVertices e, (G.isNDLambdaGraph_mapVertices_iff e _).mpr hG, h.1, ?_⟩
  intro x i
  simpa [mapVertices] using h.2 (e.symm x) i

private theorem length_init : S.init.length = S.base := List.length_ofFn

private theorem length_grow (T : Rotations) : (S.grow T).length = T.length * S.base := by
  simp [grow, List.length_flatMap, List.map_const', smul_eq_mul]

private theorem table_turn {m n : ℕ} (f : Fin m → Fin n → ℕ × ℕ) (i : Fin m) (j : Fin n) :
    turn (List.ofFn fun k => List.ofFn (f k)) i.val j.val = f i j := by
  change (lookup (fun k => List.ofFn (f k)) i.val []).getD j.val (0, 0) = f i j
  rw [lookup_fin]
  exact lookup_fin _ _ _

private theorem valid_init : S.Valid S.init := by
  let e := S.key.trans (finCongr (length_init S).symm)
  refine S.valid_of_rep (e := e) (S.expansion.square.mono (by norm_num)) ⟨?_, ?_⟩
  · intro row h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact List.length_ofFn
  · intro x i
    change turn S.init (S.key x) (S.label i) =
      ((S.key (S.graph.square.rot (x, i)).1).val, (S.label (S.graph.square.rot (x, i)).2).val)
    unfold init
    rw [table_turn]
    simp

private theorem update_spec {T : Rotations} {G : RotationMap (Fin T.length) S.Ports}
    (hg : S.Represents T G (Equiv.refl _)) (x : Fin T.length) (k : S.K) (i : S.Ports) :
    let p := ((G.square.relabel S.size).zigzag S.graph).rot ((x, k), i)
    S.update T ((S.key k).val + S.base * x.val) i =
      ((S.key p.1.2).val + S.base * p.1.1.val, (S.label p.2).val) := by
  have hb : 0 < S.base := by have := S.base_ge; omega
  have hk : (S.key k).val < S.base := (S.key k).isLt
  have hu (v : Fin T.length) (j : S.Ports) :
      turn T v (S.label j) = ((G.rot (v, j)).1.val, (S.label (G.rot (v, j)).2).val) := hg.2 v j
  dsimp only [update]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.add_mul_div_left _ _ hb,
    Nat.div_eq_of_lt hk, Nat.zero_add, lookup_fin, Equiv.symm_apply_apply]
  dsimp only [circuit]
  rw [hu, hu]
  rw [table_turn]
  simp [zigzag, relabel, square]

private theorem valid_grow {T : Rotations} (h : S.Valid T) : S.Valid (S.grow T) := by
  obtain ⟨G, hG, hg⟩ := h
  let e := ((Equiv.prodCongr (Equiv.refl (Fin T.length)) S.key).trans finProdFinEquiv).trans
    (finCongr (S.length_grow T).symm)
  have hH := ((hG.square.relabel S.size).zigzag S.expansion).mono (show
    (2 / 5 : ℝ) ^ 2 + 1 / 5 + (1 / 5) ^ 2 ≤ 2 / 5 by norm_num)
  refine S.valid_of_rep (e := e) hH ⟨?_, ?_⟩
  · intro row hr
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
    rw [List.length_map, List.length_finRange]
  rintro ⟨x, k⟩ i
  have hturn (z : ℕ) (j : Fin S.degree) (hz : z < (S.grow T).length) :
      turn (S.grow T) z j = S.update T z (S.label.symm j) := by
    unfold grow at hz ⊢
    unfold turn
    rw [List.getD_eq_getElem _ _ hz, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [hturn _ (S.label i) (e (x, k)).isLt, Equiv.symm_apply_apply]
  exact S.update_spec hg x k i

private theorem poly_grow : PolyRaw S.grow := by
  have hu (i : S.Ports) : PolyRaw fun x : Rotations × ℕ => S.update x.1 x.2 i := by
    unfold update turn lookup
    simp only [Nat.mod_eq_sub_mul_div]
    fun_prop
  unfold grow
  apply PolyRaw.listMap (f := fun T z =>
    (List.finRange S.degree).map fun j => S.update T z (S.label.symm j))
  · fun_prop
  exact PolyRaw.map_const _ (f := fun j (x : Rotations × ℕ) => S.update x.1 x.2 (S.label.symm j))
    fun j _ => hu _

private theorem run_bounds (xs : List Unit) (j : ℕ) :
    let T := (S.step xs)^[j] S.init
    S.Valid T ∧ 0 < T.length ∧ min xs.length (j + 1) ≤ T.length ∧
      T.length ≤ S.base * (xs.length + 1) := by
  have hb := S.base_ge
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, length_init]
    exact ⟨S.valid_init, by omega, by omega, Nat.le_mul_of_pos_right _ (by omega)⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize (S.step xs)^[j] S.init = T at ih ⊢
    obtain ⟨hv, hp, hlow, hhigh⟩ := ih
    simp only [step]
    split_ifs with h
    · rw [length_grow]
      refine ⟨S.valid_grow hv, Nat.mul_pos hp (by omega), ?_, ?_⟩
      · have hh := Nat.mul_le_mul_left T.length hb
        omega
      · rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    · exact ⟨hv, hp, by omega, hhigh⟩

private theorem encoded_entry {T : Rotations} (h : S.Valid T)
    (r : List (ℕ × ℕ)) (hr : r ∈ T) (p : ℕ × ℕ) (hp : p ∈ r) :
    (bitEncode p).length ≤ 2 * T.length + S.degree + 1 := by
  obtain ⟨G, -, hg⟩ := h
  have hw := hg.1 r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  let v : Fin T.length := ⟨x, hx⟩
  let j : Fin S.degree := ⟨i, hi.trans_eq hw⟩
  have he := hg.2 v (S.label.symm j)
  rw [Equiv.apply_symm_apply] at he
  change turn T x i = _ at he
  rw [turn, List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hi] at he
  rw [he]
  have hs (u : ℕ) : u.size ≤ u := Nat.size_le.mpr (Nat.lt_two_pow_self)
  refine (MetaMathlibExt.BinaryNatEncoding.bitEncode_pair_nat_length _).le.trans ?_
  dsimp only [Equiv.refl_apply]
  have h1 := (hs (G.rot (v, S.label.symm j)).1.val).trans (Fin.isLt _).le
  have h2 := (hs (S.label (G.rot (v, S.label.symm j)).2).val).trans (Fin.isLt _).le
  omega

public theorem poly_build : PolyRaw S.build := by
  have h : PolyRaw (fun x : List Unit × Rotations => S.step x.1 x.2) := by
    exact PolyRaw.ite_comp (by fun_prop) (PolyRaw.snd.comp S.poly_grow) PolyRaw.snd
  let N := Polynomial.C S.base * (Polynomial.X + 1)
  let D := Polynomial.C S.degree
  let P := N * (2 * (D * (2 * (2 * N + D + 1) + 1)) + 1)
  refine PolyRaw.iterate_ctx (g := S.step) (PolyRaw.const S.init) PolyRaw.id h P ?_
  intro xs j _
  obtain ⟨hv, -, -, hn⟩ := S.run_bounds xs j
  let T := (S.step xs)^[j] S.init
  let M := S.base * ((bitEncode xs).length + 1)
  have hM : T.length ≤ M := hn.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (PolyRaw.length_le_encode_list xs) 1))
  have he (r) (hr : r ∈ T) :
      (bitEncode r).length ≤ S.degree * (2 * (2 * M + S.degree + 1) + 1) := by
    have hw : r.length = S.degree := by obtain ⟨_, _, h⟩ := hv; exact h.1 _ hr
    rw [← hw] -- all occurrences of the common row length
    apply PolyRaw.length_encode_list_le
    intro p hp
    have hentry := S.encoded_entry hv _ hr _ hp
    rw [hw]
    exact hentry.trans (by gcongr)
  have hh := (PolyRaw.length_encode_list_le T _ he).trans (Nat.mul_le_mul_right _ hM)
  simpa only [P, D, N, M, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] using hh

-- The rotation table describes a nonempty expander with only linear padding.
public theorem construction (xs : List Unit) :
    xs.length ≤ (S.build xs).length ∧
    (S.build xs).length ≤ S.base * (xs.length + 1) ∧ 0 < (S.build xs).length ∧
    ∃ G : RotationMap (Fin (S.build xs).length) (Fin S.degree), G.IsNDLambdaGraph (2 / 5) ∧
      ∀ (x : Fin (S.build xs).length) (i : Fin S.degree),
        turn (S.build xs) x i = ((G.rot (x, i)).1.val, (G.rot (x, i)).2.val) := by
  have h : S.Valid (S.build xs) ∧ 0 < (S.build xs).length ∧
      min xs.length (xs.length + 1) ≤ (S.build xs).length ∧
      (S.build xs).length ≤ S.base * (xs.length + 1) := S.run_bounds xs xs.length
  obtain ⟨⟨G, hg, hr⟩, hp, hl, hu⟩ := h
  refine ⟨by omega, hu, hp, G.relabel S.label, hg.relabel _, ?_⟩
  intro x i
  simpa [relabel] using hr.2 x (S.label.symm i)

end Seed
end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal
