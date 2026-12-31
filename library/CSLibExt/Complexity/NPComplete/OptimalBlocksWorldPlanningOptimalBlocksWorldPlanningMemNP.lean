/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain

/-!
# OPTIMAL BLOCKS-WORLD PLANNING belongs to NP

Moving the blocks to the table and rebuilding gives a linear bound on the shortest plan.
A certificate records the successive states and ranks for the two endpoint configurations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod
  length_le_length_bitEncode size_le_self)

/-! ### Short plans -/

-- Some plan of at most `k` moves leads from `s` to `t`.
private def Route {n : ℕ} (k : ℕ) (s t : State n) : Prop :=
  ∃ ps : List (State n), ps.length ≤ k ∧ (s :: ps).IsChain Move ∧
    (s :: ps).getLast (List.cons_ne_nil _ _) = t

private theorem Route.cons {n k} {s u t : State n} (h : Move s u) :
    Route k u t → Route (k + 1) s t := fun ⟨ps, hk, hc, he⟩ =>
  ⟨u :: ps, Nat.succ_le_succ hk, List.isChain_cons_cons.mpr ⟨h, hc⟩, he⟩

private theorem Route.append {n k j} {s u t : State n} :
    Route k s u → Route j u t → Route (k + j) s t := by
  rintro ⟨ps, hk, hc, rfl⟩ q
  induction ps generalizing s k with
  | nil =>
    obtain ⟨qs, hj, h⟩ := q
    exact ⟨qs, by omega, h⟩
  | cons p ps ih =>
    obtain ⟨h, hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hk)
    exact Nat.add_right_comm k j 1 ▸ .cons h (ih (Nat.le_of_succ_le_succ hk) hc q)

private def Ranked {n} (s : State n) (r : Fin n → ℕ) : Prop :=
  ∀ a b, s a = some b → r b < r a

private def UniqueSupport {n} (s : State n) : Prop :=
  ∀ a b d, s a = some d → s b = some d → a = b

private theorem rank_exists {n} {s : State n}
    (h : ∀ b, ¬ Relation.TransGen (fun x y => s x = some y) b b) :
    ∃ r, Ranked s r ∧ ∀ a, r a ≤ n := by
  classical
  let below (a : Fin n) := Finset.univ.filter (Relation.TransGen (fun x y => s x = some y) a)
  refine ⟨fun a => (below a).card, fun a b hab => Finset.card_lt_card ?_, fun a => ?_⟩
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun x hx => ?_, fun e => h b ?_⟩
    · simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.head hab
    · have hb : b ∈ below a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single hab⟩
      rw [← e] at hb
      exact (Finset.mem_filter.mp hb).2
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private theorem Ranked.acyclic {n} {s : State n} {r} (h : Ranked s r) (a : Fin n) :
    ¬ Relation.TransGen (fun x y => s x = some y) a a := by
  intro hc
  have decrease {b c} (p : Relation.TransGen (fun x y => s x = some y) b c) : r c < r b := by
    induction p with
    | single e => exact h _ _ e
    | tail _ e ih => exact (h _ _ e).trans ih
  exact (lt_irrefl _) (decrease hc)

-- Unstacking a configuration, highest rank first, and rebuilding it each take at most one move for
-- every block that is not on the table.
private theorem flatten_routes {n m} (s : State n) (hu : UniqueSupport s)
    (r : Fin n → ℕ) (hr : Ranked s r) (hm : (Finset.univ.filter (s · ≠ none)).card = m) :
    Route m s (fun _ => none) ∧ Route m (fun _ => none) s := by
  induction m generalizing s with
  | zero =>
    have hs : s = fun _ => none := by simpa [funext_iff, Finset.filter_eq_empty_iff] using hm
    exact hs ▸ ⟨⟨[], le_rfl, .singleton _, rfl⟩, ⟨[], le_rfl, .singleton _, rfl⟩⟩
  | succ m ih =>
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (s · ≠ none)) r
      (Finset.card_pos.mp (by omega))
    obtain ⟨b, hab⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp ha).2
    have clear : Clear s a := fun x hx => (hmax x (by simp [hx])).not_gt (hr x a hx)
    let t := Function.update s a none
    have old {x d} (e : t x = some d) : x ≠ a ∧ s x = some d := by
      by_cases h : x = a <;> simp_all [t]
    have ht : Finset.univ.filter (t · ≠ none) = (Finset.univ.filter (s · ≠ none)).erase a := by
      ext x
      by_cases h : x = a <;> simp [t, h]
    obtain ⟨f, g⟩ := ih t (fun x y d hx hy => hu x y d (old hx).2 (old hy).2)
      (fun x y h => hr x y (old h).2) (by rw [ht, Finset.card_erase_of_mem ha, hm]; rfl)
    have up : Move t s := ⟨a, fun x hx => clear x (old hx).2, .inr ⟨b, fun e => clear a (e ▸ hab),
      fun x hx => (old hx).1 (hu x a b (old hx).2 hab), by simp [t, ← hab]⟩⟩
    exact ⟨.cons ⟨a, clear, .inl ⟨by simp [hab], rfl⟩⟩ f,
      g.append ⟨[s], le_rfl, List.isChain_pair.mpr up, rfl⟩⟩

/-! ### Rows -/

-- The list that describes a state: `0` for the table and `d + 1` for block `d`.
private def value {n} (o : Option (Fin n)) : ℕ := o.elim 0 fun d => d + 1

private def row {n} (s : State n) : List ℕ := List.ofFn fun b => value (s b)

private theorem value_eq_zero {n} {o : Option (Fin n)} : value o = 0 ↔ o = none := by
  cases o <;> simp [value]

private theorem value_eq_succ {n} {o : Option (Fin n)} {b : Fin n} :
    value o = b + 1 ↔ o = some b := by
  cases o <;> simp [value, Fin.ext_iff]

private theorem value_inj {n} {o p : Option (Fin n)} : value o = value p ↔ o = p := by
  cases o <;> cases p <;> simp [value, Fin.ext_iff]

private theorem length_row {n} (s : State n) : (row s).length = n := List.length_ofFn

private theorem row_getD {n} (s : State n) (b : Fin n) : (row s).getD b 0 = value (s b) := by
  simp [row, List.getD_eq_getElem?_getD]

private theorem mem_row {n} {s : State n} {b : Fin n} : b.val + 1 ∈ row s ↔ ¬ Clear s b := by
  simp [row, Clear, value_eq_succ]

private theorem row_le {n} (s : State n) : ∀ v ∈ row s, v ≤ n := by
  simp only [row, List.forall_mem_ofFn_iff]
  intro b
  cases s b <;> simp [value]

private theorem decode_row {n} (s : State n) : decodeState n (row s) = s := by
  funext b
  unfold decodeState
  rw [row_getD]
  cases s b <;> simp [value]

private theorem row_decode {n} {l : List ℕ} (hl : l.length = n) (h : ∀ v ∈ l, v ≤ n) :
    row (decodeState n l) = l := by
  refine List.ext_getElem (by simp [row, hl]) fun b hb hb' => ?_
  have := h _ (List.getElem_mem hb')
  simp only [row, List.getElem_ofFn, decodeState, List.getD_eq_getElem _ _ hb']
  split <;> simp_all [value]

/-! ### The decoded check -/

private theorem all_range {n} {p : ℕ → Bool} :
    (List.range n).all p = true ↔ ∀ b : Fin n, p b = true := by
  simp [Fin.forall_iff]

private theorem any_range {n} {p : ℕ → Bool} :
    (List.range n).any p = true ↔ ∃ b : Fin n, p b = true := by
  simp [Fin.exists_iff]

-- No two blocks sit on the same block, and a block on another block has the larger rank of the two.
private def isConfig (l r : List ℕ) : Bool :=
  (List.range l.length).all fun a => (List.range l.length).all fun b =>
    (!decide (l.getD a 0 = b + 1) || decide (r.getD b 0 < r.getD a 0)) &&
    (List.range l.length).all fun d =>
      !decide (l.getD a 0 = d + 1) || (!decide (l.getD b 0 = d + 1) || decide (a = b))

private theorem isConfig_row {n} {s : State n} {r : List ℕ} :
    isConfig (row s) r = true ↔ Ranked s (fun b => r.getD b 0) ∧ UniqueSupport s := by
  simp only [isConfig, length_row, all_range, row_getD, value_eq_succ, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Fin.val_inj,
    forall_and, Ranked, UniqueSupport, ← imp_iff_not_or]

-- A clear block `b` moves to the table or onto another clear block `d`, and no other block moves.
private def isMove (l u : List ℕ) : Bool :=
  (List.range l.length).any fun b => !decide (b + 1 ∈ l) &&
    ((!decide (l.getD b 0 = 0) && decide (u.getD b 0 = 0) ||
      (List.range l.length).any fun d =>
        !decide (d = b) && !decide (d + 1 ∈ l) && decide (u.getD b 0 = d + 1)) &&
    (List.range l.length).all fun a => decide (a = b) || decide (u.getD a 0 = l.getD a 0))

private theorem isMove_row {n} {s t : State n} : isMove (row s) (row t) = true ↔ Move s t := by
  simp only [isMove, length_row, any_range, all_range, row_getD, value_eq_succ, value_eq_zero,
    value_inj, mem_row, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Fin.val_inj, not_not, Move, ne_eq,
    Function.eq_update_iff, or_and_right, ← exists_and_right, and_assoc,
    or_iff_not_imp_left (a := _ = _)]

-- A certificate for an instance `(I, G, L)` lists ranks of the blocks in `I`, ranks of the blocks
-- in `G`, and the states of a plan after each of its moves.
private abbrev Cert := List ℕ × List ℕ × List (List ℕ)

-- `I`, `G` and all rows have one entry per block, each at most the number of blocks; `r` and `r'`
-- rank the blocks in `I` and `G`; and the rows are at most `L` states, `0 < L`, that lead from `I`
-- to `G` by single moves.
private def check (I G : List ℕ) (L : ℕ) (r r' : List ℕ) (rows : List (List ℕ)) : Bool :=
  ((I :: G :: rows).all fun l =>
    decide (l.length = I.length) && l.all fun v => decide (v ≤ I.length)) &&
  isConfig I r && isConfig G r' && decide (0 < L) && decide (rows.length ≤ L) &&
  ((List.range rows.length).all fun j => isMove ((I :: rows).getD j []) (rows.getD j [])) &&
  decide ((I :: rows).getD rows.length [] = G)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw fun z : OptimalBlocksWorldPlanningInstance × Cert =>
    check z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2 := by
  unfold check isConfig isMove
  fun_prop

private theorem check_row {n L} {s t : State n} {r r'} {ps : List (State n)} :
    check (row s) (row t) L r r' (ps.map row) = true ↔
      ((Ranked s fun b => r.getD b 0) ∧ UniqueSupport s) ∧
      ((Ranked t fun b => r'.getD b 0) ∧ UniqueSupport t) ∧ 0 < L ∧ ps.length ≤ L ∧
      (s :: ps).IsChain Move ∧ (s :: ps).getLast (List.cons_ne_nil _ _) = t := by
  have hc : (∀ j : Fin ps.length,
      isMove ((row s :: ps.map row).getD j []) ((ps.map row).getD j []) = true) ↔
      (s :: ps).IsChain Move := by
    simp only [← List.map_cons, List.isChain_iff_getElem, ← isMove_row, Fin.forall_iff,
      List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
    refine forall₂_congr fun j hj => ?_
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simpa),
      List.getElem_map, List.getElem_map]
  have he : (row s :: ps.map row).getD ps.length [] = row t ↔
      (s :: ps).getLast (List.cons_ne_nil _ _) = t := by
    rw [← List.map_cons, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getLast_eq_getElem]
    exact (Function.LeftInverse.injective decode_row).eq_iff
  have hv : ((row s :: row t :: ps.map row).all fun l =>
      decide (l.length = (row s).length) && l.all fun v => decide (v ≤ (row s).length)) = true := by
    simpa [length_row] using ⟨row_le s, row_le t, fun s _ => row_le s⟩
  simp only [check, hv, isConfig_row, List.length_map, all_range, hc, he, Bool.and_eq_true,
    decide_eq_true_eq, true_and, and_assoc]

-- An instance with an accepted certificate is well formed and has a plan within its bound.
private theorem sound {i : OptimalBlocksWorldPlanningInstance} {c : Cert}
    (h : check i.1 i.2.1 i.2.2 c.1 c.2.1 c.2.2 = true) :
    WellFormed i ∧ OptimalBlocksWorldPlanningFeasible i := by
  obtain ⟨I, G, L⟩ := i
  obtain ⟨r, r', rows⟩ := c
  have hv : ∀ l ∈ I :: G :: rows, l.length = I.length ∧ ∀ v ∈ l, v ≤ I.length := by
    simp only [check, Bool.and_eq_true, and_assoc] at h
    simpa using h.1
  have hI := hv I (by simp)
  have hG := hv G (by simp)
  have hr : (rows.map (decodeState I.length)).map row = rows := by
    rw [List.map_map]
    refine (List.map_congr_left fun l hl => ?_).trans (List.map_id rows)
    have := hv l (by simp [hl])
    exact row_decode this.1 this.2
  have key := check_row (L := L) (s := decodeState I.length I) (t := decodeState I.length G)
    (r := r) (r' := r') (ps := rows.map (decodeState I.length))
  rw [row_decode hI.1 hI.2, row_decode hG.1 hG.2, hr] at key
  obtain ⟨⟨ri, ui⟩, ⟨rg, ug⟩, hL, hk, hc, he⟩ := key.mp h
  exact ⟨⟨⟨rfl, hI.2, ui, ri.acyclic⟩, ⟨hG.1, hG.2, ug, rg.acyclic⟩, hL⟩, _, hk, hc, he⟩

private theorem length_encode_le {n : ℕ} {l : List ℕ} (hl : l.length = n) (h : ∀ v ∈ l, v ≤ n) :
    (bitEncode l).length ≤ n * (2 * n + 1) :=
  hl ▸ length_bitEncode_list_le fun v hv => by
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode, hl]
    exact (size_le_self v).trans (h v hv)

-- A well-formed instance with a plan within its bound has an accepted certificate of cubic length.
private theorem complete {I G : List ℕ} {L : ℕ} (hw : WellFormed (I, G, L))
    (hy : OptimalBlocksWorldPlanningFeasible (I, G, L)) :
    ∃ r r' rows, check I G L r r' rows = true ∧ (bitEncode (r, r', rows)).length ≤
      (2 * I.length + 2) * (2 * (I.length * (2 * I.length + 1)) + 1) := by
  dsimp only [WellFormed, IsConfiguration] at hw
  obtain ⟨⟨-, bi, ui, ai⟩, ⟨lg, bg, ug, ag⟩, hL⟩ := hw
  obtain ⟨ri, hri, bri⟩ := rank_exists ai
  obtain ⟨rg, hrg, brg⟩ := rank_exists ag
  obtain ⟨ps, hk, hc, he, hn⟩ : ∃ ps : List (State I.length), ps.length ≤ L ∧
      (decodeState I.length I :: ps).IsChain Move ∧
      (decodeState I.length I :: ps).getLast (List.cons_ne_nil _ _) = decodeState I.length G ∧
      ps.length ≤ 2 * I.length := by
    obtain ⟨ps, (hk : ps.length ≤ L), hc, he⟩ := hy
    by_cases hn : ps.length ≤ 2 * I.length
    · exact ⟨ps, hk, hc, he, hn⟩
    obtain ⟨qs, hq, hc, he⟩ := (flatten_routes _ ui ri hri rfl).1.append
      (flatten_routes _ ug rg hrg rfl).2
    have hs (s : State I.length) : (Finset.univ.filter (s · ≠ none)).card ≤ I.length :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have := hs (decodeState I.length I)
    have := hs (decodeState I.length G)
    exact ⟨qs, by omega, hc, he, by omega⟩
  have getRank (r : Fin I.length → ℕ) (b : Fin I.length) : (List.ofFn r).getD b 0 = r b := by
    simp [List.getD_eq_getElem?_getD]
  have key := check_row.mpr ⟨⟨(funext (getRank ri)).symm ▸ hri, ui⟩,
    ⟨(funext (getRank rg)).symm ▸ hrg, ug⟩, hL, hk, hc, he⟩
  rw [row_decode rfl bi, row_decode lg bg] at key
  refine ⟨List.ofFn ri, List.ofFn rg, ps.map row, key, ?_⟩
  have h₁ := length_encode_le List.length_ofFn (List.forall_mem_ofFn_iff.mpr bri)
  have h₂ := length_encode_le List.length_ofFn (List.forall_mem_ofFn_iff.mpr brg)
  have h₃ : (bitEncode (ps.map row)).length ≤ _ := length_bitEncode_list_le fun l hl => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hl
    exact length_encode_le (length_row s) (row_le s)
  have h₄ := h₃.trans (Nat.mul_le_mul_right _ (List.length_map row ▸ hn))
  simp only [length_bitEncode_prod]
  rw [Nat.add_mul]
  omega

/-- **OPTIMAL BLOCKS-WORLD PLANNING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem optimalBlocksWorldPlanning_mem_NP :
    optimalBlocksWorldPlanningDec ∈ Cslib.Complexity.NP := by
  have cl := polyCanonical_list polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod cl (polyCanonical_prod cl polyCanonical_nat))
    (polyDecodable_prod dl (polyDecodable_prod dl polyDecodable_nat))
    (polyCanonical_prod cl (polyCanonical_prod cl (polyCanonical_list cl)))
    (polyDecodable_prod dl (polyDecodable_prod dl (polyDecodable_list dl)))
    (P := fun i => WellFormed i ∧ OptimalBlocksWorldPlanningFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => sound)
    ((2 * Polynomial.X + 2) * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1))
    fun ⟨I, G, L⟩ hi => ?_
  · unfold optimalBlocksWorldPlanningDec
    cases bitDecode (α := OptimalBlocksWorldPlanningInstance) x <;> simp
  · obtain ⟨r, r', rows, h, hle⟩ := complete hi.1 hi.2
    have hn : I.length ≤ (bitEncode (I, G, L)).length := by
      have := length_le_length_bitEncode I
      simp only [length_bitEncode_prod]
      omega
    refine ⟨(r, r', rows), h, hle.trans ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning
