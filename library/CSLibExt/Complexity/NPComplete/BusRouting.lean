/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BusRoutingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.NonTautology3DnfSatDecPolyManyOneRedNonTautology3Dnf
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to BUS ROUTING

The reduction goes through NON-TAUTOLOGY OF 3DNF: given an expression in disjunctive normal form,
is there a truth assignment that makes a literal of every disjunct false?

Add a disjunct consisting of one literal of a new variable before the first disjunct and after the
last one. The vertices of the digraph are the occurrences of literals, those of the `j`-th disjunct
form its `j`-th layer, and there is an arc from every vertex to every vertex of a later layer. The
path has to lead from the only vertex of the first layer to the only vertex of the last. The arcs
are their own transitive closure. An arc between complementary literals has weight `0` and every
other arc has weight `1`. The bound is the number of pairs of layers.

A path has at most one vertex in each layer, so its closure has at most one arc for each pair of
layers. Hence it reaches the bound exactly when it has a vertex in every layer and no two of its
vertices are complementary literals, and then some assignment makes all its literals false.
Conversely, an assignment that makes a literal of every disjunct false gives such a path.

The column credits the NP-completeness of BUS ROUTING to Rock, by a transformation from HAMILTONIAN
PATH; the reduction here is a different one, derived here.

## Main results

* `satDec_polyManyOneRed_busRouting`, in the namespace
  `MetaMathlibExt.Complexity.NPComplete.BusRouting`: SAT reduces to BUS ROUTING.

## References

* D. S. Johnson, *The NP-completeness column: an ongoing guide* (fifth edition), Journal of
  Algorithms 3 (1982), 381-395, doi:10.1016/0196-6774(82)90032-3, problem [1] BUS ROUTING.
* H. Rock, *Bus routing problems on acyclic networks*, in J. R. Mühlbacher (ed.), Proc. 7th Conf.
  on Graph Theoretic Concepts in Computer Science, C. Hanser Verlag, Vienna (1982), 99-113, as
  cited by the column (not read).
-/

namespace MetaMathlibExt.Complexity.NPComplete.BusRouting

open BitstringEncoding (bitDecode)
open NonTautology3Dnf (NonTautology3DnfInstance NonTautology3DnfFeasible nonTautology3DnfDec)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Layered digraphs -/

-- The pairs `(u, v)` of numbers below `N` with `h u < h v`.
private def rising (h : ℕ → ℕ) (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun u => ((List.range N).filter fun v => h u < h v).map fun v => (u, v)

private theorem mem_rising {h : ℕ → ℕ} {N u v : ℕ} :
    (u, v) ∈ rising h N ↔ u < N ∧ v < N ∧ h u < h v := by
  simp only [rising, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hu, _, ⟨hv, huv⟩, rfl, rfl⟩
    exact ⟨hu, hv, huv⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, hu, v, ⟨hv, huv⟩, rfl, rfl⟩

private theorem nodup_rising (h : ℕ → ℕ) (N : ℕ) : (rising h N).Nodup := by
  rw [rising, List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_range.filter _).map fun a b e => (Prod.mk.inj e).2,
    List.nodup_range.imp fun {a b} hab => ?_⟩
  intro e ha hb
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨_, -, e⟩ := List.mem_map.1 hb
  exact hab (Prod.mk.inj e).1.symm

private theorem rising_of_transGen {h : ℕ → ℕ} {N u v : ℕ}
    (hT : Relation.TransGen (fun a b => (a, b) ∈ rising h N) u v) : (u, v) ∈ rising h N := by
  induction hT with
  | single e => exact e
  | tail _ e ih =>
    rw [mem_rising] at e ih ⊢
    exact ⟨ih.1, e.2.1, ih.2.2.trans e.2.2⟩

-- The pairs of `rising h N`, those that clash with weight `0` and the others with weight `1`.
private def weights (h : ℕ → ℕ) (clash : ℕ → ℕ → Bool) (N : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (rising h N).map fun e => (e, if clash e.1 e.2 = true then 0 else 1)

private theorem map_fst_weights (h : ℕ → ℕ) (clash : ℕ → ℕ → Bool) (N : ℕ) :
    (weights h clash N).map Prod.fst = rising h N := by
  simp [weights, Function.comp_def]

private theorem wellFormed_layered {h : ℕ → ℕ} {clash : ℕ → ℕ → Bool} {N s t B : ℕ}
    (hs : s < N) (ht : t < N) (hB : 0 < B) :
    WellFormed (N, rising h N, s, t, weights h clash N, B) := by
  have lt {e : ℕ × ℕ} (he : e ∈ rising h N) : e.1 < N ∧ e.2 < N :=
    ⟨(mem_rising.1 he).1, (mem_rising.1 he).2.1⟩
  refine ⟨⟨⟨fun _ => lt, hs, ht, fun e he => ?_⟩, fun v hv => ?_, fun e he => ?_⟩, ?_,
    fun u v e => ?_, hB⟩
  · exact lt (by simpa only [toMustPairs, map_fst_weights] using he)
  · exact (mem_rising.1 (rising_of_transGen hv)).2.2.false
  · exact .single (by simpa only [toMustPairs, map_fst_weights] using he)
  · simpa only [map_fst_weights] using nodup_rising h N
  · simpa only [map_fst_weights] using rising_of_transGen e

open Classical in
private theorem closureWeight_weights (h : ℕ → ℕ) (clash : ℕ → ℕ → Bool) (N : ℕ) (p : List ℕ) :
    closureWeight (weights h clash N) p = ((rising h N).filter fun e =>
      decide (InPathClosure p e.1 e.2) && !clash e.1 e.2).length := by
  unfold closureWeight weights
  induction rising h N with
  | nil => rfl
  | cons e l ih =>
    by_cases h₁ : InPathClosure p e.1 e.2 <;> cases h₂ : clash e.1 e.2 <;>
      simp [h₁, h₂, ih, Nat.add_comm]

private theorem mem_of_inPathClosure {p : List ℕ} {u v : ℕ} (h : InPathClosure p u v) :
    u ∈ p ∧ v ∈ p := by
  induction h with
  | single e => exact ⟨e.subset (by simp), e.subset (by simp)⟩
  | tail _ e ih => exact ⟨ih.1, e.subset (by simp)⟩

-- A path of full weight has at most one vertex in each layer and, for any two layers, a vertex in
-- each of them such that the two do not clash.
private theorem layers_of_feasible {h : ℕ → ℕ} {clash : ℕ → ℕ → Bool} {N K s t : ℕ}
    (hN : ∀ u < N, h u < K)
    (hf : BusRoutingFeasible
      (N, rising h N, s, t, weights h clash N, (rising (fun j => j) K).length)) :
    ∃ p : List ℕ, (∀ u ∈ p, ∀ v ∈ p, h u = h v → u = v) ∧ ∀ i j, i < j → j < K →
      ∃ u ∈ p, ∃ v ∈ p, (u, v) ∈ rising h N ∧ h u = i ∧ h v = j ∧ clash u v = false := by
  classical
  obtain ⟨p, ⟨-, -, -, hc⟩, hw⟩ := hf
  dsimp only at hc hw
  have inj : ∀ u ∈ p, ∀ v ∈ p, h u = h v → u = v := by
    have hp : (p.map h).IsChain (· < ·) :=
      (List.isChain_map h).2 (hc.imp fun _ _ e => (mem_rising.1 e).2.2)
    have hd : (p.map h).Nodup := hp.pairwise.imp fun e => e.ne
    exact fun u hu v hv e => List.inj_on_of_nodup_map hd hu hv e
  refine ⟨p, inj, fun i j hij hj => ?_⟩
  rw [closureWeight_weights] at hw
  set R := (rising h N).filter fun e => decide (InPathClosure p e.1 e.2) && !clash e.1 e.2 with hR
  have mem {e : ℕ × ℕ} (he : e ∈ R) : e ∈ rising h N ∧ (e.1 ∈ p ∧ e.2 ∈ p) ∧
      clash e.1 e.2 = false := by
    simp only [hR, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at he
    exact ⟨he.1, mem_of_inPathClosure he.2.1, he.2.2⟩
  have hd : (R.map fun e => (h e.1, h e.2)).Nodup := by
    refine ((nodup_rising h N).filter _).map_on fun a ha b hb e => ?_
    obtain ⟨-, ha, -⟩ := mem ha
    obtain ⟨-, hb, -⟩ := mem hb
    exact Prod.ext (inj _ ha.1 _ hb.1 (Prod.mk.inj e).1) (inj _ ha.2 _ hb.2 (Prod.mk.inj e).2)
  have hsub : (R.map fun e => (h e.1, h e.2)) ⊆ rising (fun j => j) K := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    have := mem_rising.1 (mem ha).1
    exact mem_rising.2 ⟨hN _ this.1, hN _ this.2.1, this.2.2⟩
  have hp := (hd.subperm hsub).perm_of_length_le (by simpa using hw)
  obtain ⟨e, he, hij⟩ := List.mem_map.1 (hp.mem_iff.2 (mem_rising.2 ⟨hij.trans hj, hj, hij⟩))
  obtain ⟨he, ⟨h₁, h₂⟩, hcl⟩ := mem he
  exact ⟨e.1, h₁, e.2, h₂, he, (Prod.mk.inj hij).1, (Prod.mk.inj hij).2, hcl⟩

private theorem inPathClosure_map_range {c : ℕ → ℕ} {K i j : ℕ} (hij : i < j) (hj : j < K) :
    InPathClosure ((List.range K).map c) (c i) (c j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step : [c j, c (j + 1)] <:+: (List.range K).map c := by
      obtain ⟨m, rfl⟩ : ∃ m, K = j + 2 + m := ⟨K - (j + 2), by omega⟩
      have : [j, j + 1] <:+: List.range (j + 2 + m) :=
        ⟨List.range j, (List.range m).map (j + 2 + ·), by
          rw [show List.range (j + 2 + m) = _ from List.range_add .., List.range_succ,
            List.range_succ]
          simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
      simpa using this.map c
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · exact (ih h (by omega)).tail step
    · exact .single step

-- One vertex in each layer, no two of which clash, form a path of full weight.
private theorem feasible_of_layers {h : ℕ → ℕ} {clash : ℕ → ℕ → Bool} {N K : ℕ} {c : ℕ → ℕ}
    (hc : ∀ j ≤ K, c j < N ∧ h (c j) = j)
    (hcl : ∀ i j, i < j → j ≤ K → clash (c i) (c j) = false) :
    BusRoutingFeasible
      (N, rising h N, c 0, c K, weights h clash N, (rising (fun j => j) (K + 1)).length) := by
  classical
  have arc {i j : ℕ} (hij : i < j) (hj : j ≤ K) : (c i, c j) ∈ rising h N := by
    have hi := hc i (by omega)
    have hj := hc j hj
    exact mem_rising.2 ⟨hi.1, hj.1, by omega⟩
  have hp : ((List.range (K + 1)).map c).Pairwise fun u v => (u, v) ∈ rising h N := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun _ hj hij =>
      arc hij (Nat.lt_succ_iff.1 (List.mem_range.1 hj))
  refine ⟨(List.range (K + 1)).map c, ⟨?_, ?_, ?_, hp.isChain⟩, ?_⟩
  · simp [List.range_succ_eq_map]
  · simp [List.range_succ]
  · exact hp.imp fun e he => (mem_rising.1 e).2.2.ne (congrArg h he)
  · dsimp only
    rw [closureWeight_weights]
    have hd : ((rising (fun j => j) (K + 1)).map fun e => (c e.1, c e.2)).Nodup := by
      refine (nodup_rising _ _).map_on fun a ha b hb e => ?_
      obtain ⟨a₁, a₂, -⟩ := mem_rising.1 ha
      obtain ⟨b₁, b₂, -⟩ := mem_rising.1 hb
      have inj {i j : ℕ} (hi : i < K + 1) (hj : j < K + 1) (e : c i = c j) : i = j := by
        rw [← (hc i (by omega)).2, ← (hc j (by omega)).2, e]
      exact Prod.ext (inj a₁ b₁ (Prod.mk.inj e).1) (inj a₂ b₂ (Prod.mk.inj e).2)
    have := hd.subperm (l₂ := (rising h N).filter fun e =>
      decide (InPathClosure ((List.range (K + 1)).map c) e.1 e.2) && !clash e.1 e.2) ?_
    · simpa using this.length_le
    · intro e he
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := List.mem_map.1 he
      obtain ⟨-, hj, hij⟩ := mem_rising.1 hij
      simp [arc hij (by omega), inPathClosure_map_range (c := c) hij hj, hcl i j hij (by omega)]

/-! ### The digraph of a DNF expression -/

-- The disjuncts of `φ` between two disjuncts that consist of the literal `(n, true)`.
private def pad (n : ℕ) (φ : List (List (ℕ × Bool))) : List (List (ℕ × Bool)) :=
  [(n, true)] :: (φ ++ [[(n, true)]])

-- The literals of the disjuncts in order, each with the position of its disjunct.
private def verts (ψ : List (List (ℕ × Bool))) : List ((ℕ × Bool) × ℕ) :=
  ψ.zipIdx.flatMap fun c => c.1.map fun l => (l, c.2)

private theorem mem_verts {ψ : List (List (ℕ × Bool))} {l : ℕ × Bool} {j : ℕ} :
    (l, j) ∈ verts ψ ↔ ∃ c, ψ[j]? = some c ∧ l ∈ c := by
  simp only [verts, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, _⟩, hc, _, hl, rfl, rfl⟩
    exact ⟨c, List.mem_zipIdx_iff_getElem?.1 hc, hl⟩
  · rintro ⟨c, hc, hl⟩
    exact ⟨(c, j), List.mem_zipIdx_iff_getElem?.2 hc, l, hl, rfl, rfl⟩

-- The literal at the vertex `u` and the position of its disjunct.
private def label (V : List ((ℕ × Bool) × ℕ)) (u : ℕ) : (ℕ × Bool) × ℕ := V.getD u ((0, false), 0)

private theorem label_mem {V : List ((ℕ × Bool) × ℕ)} {u : ℕ} (hu : u < V.length) :
    label V u ∈ V := by
  rw [label, List.getD_eq_getElem _ _ hu]
  exact List.getElem_mem hu

private theorem label_spec {ψ : List (List (ℕ × Bool))} {u : ℕ} (hu : u < (verts ψ).length) :
    ∃ c, ψ[(label (verts ψ) u).2]? = some c ∧ (label (verts ψ) u).1 ∈ c :=
  (mem_verts (l := (label (verts ψ) u).1) (j := (label (verts ψ) u).2)).1 (label_mem hu)

private theorem label_idxOf {V : List ((ℕ × Bool) × ℕ)} {x : (ℕ × Bool) × ℕ} (hx : x ∈ V) :
    label V (V.idxOf x) = x := by
  rw [label, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf]

-- Whether the literals at `u` and `v` are complementary.
private def clash (V : List ((ℕ × Bool) × ℕ)) (u v : ℕ) : Bool :=
  decide ((label V v).1 = ((label V u).1.1, !(label V u).1.2))

-- The instance of the module docstring for the expression `φ`, with `n` as the new variable.
private def build (n : ℕ) (φ : List (List (ℕ × Bool))) : BusRoutingInstance :=
  let V := verts (pad n φ)
  (V.length, rising (fun u => (label V u).2) V.length, V.idxOf ((n, true), 0),
    V.idxOf ((n, true), φ.length + 1), weights (fun u => (label V u).2) (clash V) V.length,
    (rising (fun j => j) (pad n φ).length).length)

private theorem ends_mem (n : ℕ) (φ : List (List (ℕ × Bool))) :
    ((n, true), 0) ∈ verts (pad n φ) ∧ ((n, true), φ.length + 1) ∈ verts (pad n φ) :=
  ⟨mem_verts.2 ⟨[(n, true)], by simp [pad]⟩, mem_verts.2 ⟨[(n, true)], by simp [pad]⟩⟩

private theorem wellFormed_build (n : ℕ) (φ : List (List (ℕ × Bool))) : WellFormed (build n φ) :=
  wellFormed_layered (List.idxOf_lt_length_of_mem (ends_mem n φ).1)
    (List.idxOf_lt_length_of_mem (ends_mem n φ).2)
    (List.length_pos_of_mem (mem_rising.2 ⟨by simp [pad], by simp [pad], Nat.zero_lt_one⟩))

private theorem feasible_build_iff (n : ℕ) (φ : List (List (ℕ × Bool))) :
    BusRoutingFeasible (build n φ) ↔
      ∃ σ : ℕ → Bool, ∀ c ∈ pad n φ, ∃ l ∈ c, σ l.1 ≠ l.2 := by
  classical
  have hK : (pad n φ).length = φ.length + 2 := by simp [pad]
  constructor
  · intro hf
    let V := verts (pad n φ)
    have lt {u : ℕ} (hu : u < V.length) : (label V u).2 < (pad n φ).length := by
      obtain ⟨c, hc, -⟩ := label_spec hu
      exact (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨p, inj, hp⟩ := layers_of_feasible (h := fun u => (label V u).2) (clash := clash V)
      (N := V.length) (fun _ => lt) hf
    refine ⟨fun x => !decide (∃ u ∈ p, u < V.length ∧ (label V u).1 = (x, true)),
      fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨u, hup, hu, hl⟩ : ∃ u ∈ p, u < V.length ∧ (label V u).2 = j := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · obtain ⟨u, hu, v, -, e, h, -⟩ := hp 0 1 Nat.zero_lt_one (by omega)
        exact ⟨u, hu, (mem_rising.1 e).1, h⟩
      · obtain ⟨u, -, v, hv, e, -, h, -⟩ := hp 0 j h0 hj
        exact ⟨v, hv, (mem_rising.1 e).2.1, h⟩
    refine ⟨(label V u).1, ?_, ?_⟩
    · obtain ⟨c, hc, h⟩ : ∃ c, (pad n φ)[(label V u).2]? = some c ∧ (label V u).1 ∈ c :=
        label_spec hu
      rw [hl, List.getElem?_eq_getElem hj, Option.some.injEq] at hc
      rwa [hc]
    · cases hb : (label V u).1.2 with
      | true =>
        have : ∃ v ∈ p, v < V.length ∧ (label V v).1 = ((label V u).1.1, true) :=
          ⟨u, hup, hu, Prod.ext rfl hb⟩
        simp [this]
      | false =>
        have : ¬ ∃ v ∈ p, v < V.length ∧ (label V v).1 = ((label V u).1.1, true) := by
          rintro ⟨v, hvp, hv, e⟩
          rcases lt_trichotomy (label V u).2 (label V v).2 with h | h | h
          · obtain ⟨a, ha, b, hb', -, h₁, h₂, h₃⟩ := hp _ _ h (lt hv)
            obtain rfl := inj _ ha _ hup h₁
            obtain rfl := inj _ hb' _ hvp h₂
            simp [clash, e, hb] at h₃
          · obtain rfl := inj _ hup _ hvp h
            exact Bool.false_ne_true (hb.symm.trans (congrArg Prod.snd e))
          · obtain ⟨a, ha, b, hb', -, h₁, h₂, h₃⟩ := hp _ _ h (lt hu)
            obtain rfl := inj _ ha _ hvp h₁
            obtain rfl := inj _ hb' _ hup h₂
            simp [clash, e, Prod.ext_iff, hb] at h₃
        simp [this]
  · rintro ⟨σ, hσ⟩
    have : ∀ j ≤ φ.length + 1, ∃ l, (l, j) ∈ verts (pad n φ) ∧ σ l.1 ≠ l.2 := by
      intro j hj
      have hj : j < (pad n φ).length := by omega
      obtain ⟨l, hl, h⟩ := hσ _ (List.getElem_mem hj)
      exact ⟨l, mem_verts.2 ⟨_, List.getElem?_eq_getElem hj, hl⟩, h⟩
    choose! f hf hfσ using this
    have h0 : f 0 = (n, true) := by
      simpa [mem_verts, pad] using hf 0 (Nat.zero_le _)
    have h1 : f (φ.length + 1) = (n, true) := by
      simpa [mem_verts, pad] using hf (φ.length + 1) le_rfl
    have := feasible_of_layers (h := fun u => (label (verts (pad n φ)) u).2)
      (clash := clash (verts (pad n φ))) (N := (verts (pad n φ)).length) (K := φ.length + 1)
      (c := fun j => (verts (pad n φ)).idxOf (f j, j))
      (fun j hj => ⟨List.idxOf_lt_length_of_mem (hf j hj), by simp only [label_idxOf (hf j hj)]⟩)
      (fun i j hij hj => by
        have hi := hij.le.trans hj
        simp only [clash, label_idxOf (hf i hi), label_idxOf (hf j hj), decide_eq_false_iff_not]
        intro e
        have h₁ := hfσ i hi
        have h₂ := hfσ j hj
        rw [e] at h₂
        revert h₁ h₂
        cases σ (f i).1 <;> cases (f i).2 <;> simp)
    simpa only [build, hK, h0, h1] using this

-- The variable `n` is not in `φ`, so it can take the value that makes the added disjuncts false.
private theorem feasible_iff {n : ℕ} {φ : List (List (ℕ × Bool))}
    (hφ : ∀ t ∈ φ, ∀ l ∈ t, l.1 < n) :
    BusRoutingFeasible (build n φ) ↔ NonTautology3DnfFeasible (n, φ) := by
  rw [feasible_build_iff]
  simp only [NonTautology3DnfFeasible, KeyTheorems.KarpLuby.dnfSat, not_exists, not_and,
    not_forall, exists_prop]
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ, fun t ht => h t (by simp [pad, ht])⟩
  · rintro ⟨σ, h⟩
    refine ⟨Function.update σ n false, fun c hc => ?_⟩
    have hc : c ∈ φ ∨ c = [(n, true)] := by
      simp only [pad, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
      tauto
    rcases hc with hc | rfl
    · obtain ⟨l, hl, hne⟩ := h c hc
      exact ⟨l, hl, by rwa [Function.update_of_ne (hφ c hc l hl).ne]⟩
    · exact ⟨(n, true), by simp, by simp⟩

-- Whether the expression is well-formed.
private def valid (i : NonTautology3DnfInstance) : Bool :=
  !i.2.isEmpty && i.2.all fun t => decide (t.length = 3) && t.all fun l => decide (l.1 < i.1)

private theorem valid_iff (i : NonTautology3DnfInstance) :
    valid i = true ↔ NonTautology3Dnf.WellFormed i := by
  simp [valid, NonTautology3Dnf.WellFormed]

-- Malformed expressions are sent to an instance with bound `0`, which is not well-formed.
private def reduce (i : NonTautology3DnfInstance) : BusRoutingInstance :=
  if valid i = true then build i.1 i.2 else (0, [], 0, 0, [], 0)

private theorem reduce_correct (i : NonTautology3DnfInstance) :
    (NonTautology3Dnf.WellFormed i ∧ NonTautology3DnfFeasible i) ↔
      WellFormed (reduce i) ∧ BusRoutingFeasible (reduce i) := by
  by_cases hv : valid i = true
  · have hw := (valid_iff i).1 hv
    have hr : reduce i = build i.1 i.2 := by simp [reduce, hv]
    rw [hr, and_iff_right hw, and_iff_right (wellFormed_build _ _)]
    exact (feasible_iff fun t ht => (hw.2 t ht).2).symm
  · refine iff_of_false (fun h => hv ((valid_iff i).2 h.1)) fun h => ?_
    have hr : reduce i = (0, [], 0, 0, [], 0) := by simp [reduce, hv]
    rw [hr] at h
    exact h.1.2.2.2.false

/-! ### The reduction is polynomial-time -/

private theorem polyRaw_label {α : Type} [BitstringEncoding α]
    {V : α → List ((ℕ × Bool) × ℕ)} {u : α → ℕ} (hV : PolyRaw V) (hu : PolyRaw u) :
    PolyRaw fun a => label (V a) (u a) := by
  unfold label
  fun_prop

private theorem polyRaw_rising {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]
    {h : α → ℕ → ℕ} {l : α → List δ} (hh : PolyRaw fun q : α × ℕ => h q.1 q.2)
    (hl : PolyRaw l) : PolyRaw fun a => rising (h a) (l a).length := by
  have h₁ : PolyRaw fun q : (α × ℕ) × ℕ => h q.1.1 q.1.2 :=
    PolyRaw.comp (f := fun q : (α × ℕ) × ℕ => q.1) PolyRaw.fst hh
  have h₂ : PolyRaw fun q : (α × ℕ) × ℕ => h q.1.1 q.2 :=
    PolyRaw.comp (f := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop) hh
  unfold rising
  fun_prop

private theorem polyRaw_verts {α : Type} [BitstringEncoding α]
    {ψ : α → List (List (ℕ × Bool))} (hψ : PolyRaw ψ) : PolyRaw fun a => verts (ψ a) := by
  unfold verts
  fun_prop

private theorem polyRaw_pad : PolyRaw fun i : NonTautology3DnfInstance => pad i.1 i.2 := by
  unfold pad
  fun_prop

private theorem polyRaw_clash {α : Type} [BitstringEncoding α]
    {V : α → List ((ℕ × Bool) × ℕ)} {u v : α → ℕ} (hV : PolyRaw V) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw fun a => clash (V a) (u a) (v a) := by
  have h₁ := polyRaw_label hV hu
  have h₂ := polyRaw_label hV hv
  unfold clash
  fun_prop

private theorem polyRaw_reduce : PolyRaw reduce := by
  have hV := polyRaw_verts polyRaw_pad
  have hh : PolyRaw fun q : NonTautology3DnfInstance × ℕ =>
      (label (verts (pad q.1.1 q.1.2)) q.2).2 :=
    (polyRaw_label (PolyRaw.comp PolyRaw.fst hV) PolyRaw.snd).snd_comp
  have hA := polyRaw_rising
    (h := fun (i : NonTautology3DnfInstance) u => (label (verts (pad i.1 i.2)) u).2) hh hV
  have hB := polyRaw_rising (h := fun (_ : NonTautology3DnfInstance) j => j) PolyRaw.snd polyRaw_pad
  have hV' : PolyRaw fun q : NonTautology3DnfInstance × (ℕ × ℕ) => verts (pad q.1.1 q.1.2) :=
    PolyRaw.comp (f := fun q : NonTautology3DnfInstance × (ℕ × ℕ) => q.1) PolyRaw.fst hV
  have hc : PolyRaw fun q : NonTautology3DnfInstance × (ℕ × ℕ) =>
      clash (verts (pad q.1.1 q.1.2)) q.2.1 q.2.2 :=
    polyRaw_clash hV' (by fun_prop) (by fun_prop)
  have hv : PolyRaw valid := by
    unfold valid
    fun_prop
  have hW : PolyRaw fun i : NonTautology3DnfInstance =>
      weights (fun u => (label (verts (pad i.1 i.2)) u).2) (clash (verts (pad i.1 i.2)))
        (verts (pad i.1 i.2)).length :=
    (PolyRaw.listMap (f := fun (i : NonTautology3DnfInstance) (e : ℕ × ℕ) =>
      (e, if clash (verts (pad i.1 i.2)) e.1 e.2 = true then 0 else 1)) hA
      (PolyRaw.pair PolyRaw.snd (PolyRaw.ite hc (PolyRaw.const (0 : ℕ))
        (PolyRaw.const (1 : ℕ))))).congr fun _ => rfl
  have hs : PolyRaw fun i : NonTautology3DnfInstance =>
      (verts (pad i.1 i.2)).idxOf ((i.1, true), 0) :=
    PolyRaw.idxOf_comp (f := fun i : NonTautology3DnfInstance => ((i.1, true), 0)) (by fun_prop) hV
  have ht : PolyRaw fun i : NonTautology3DnfInstance =>
      (verts (pad i.1 i.2)).idxOf ((i.1, true), i.2.length + 1) :=
    PolyRaw.idxOf_comp (f := fun i : NonTautology3DnfInstance => ((i.1, true), i.2.length + 1))
      (by fun_prop) hV
  have hb : PolyRaw fun i : NonTautology3DnfInstance => build i.1 i.2 :=
    (PolyRaw.pair (PolyRaw.length_comp hV) (PolyRaw.pair hA (PolyRaw.pair hs (PolyRaw.pair ht
      (PolyRaw.pair hW (PolyRaw.length_comp hB)))))).congr fun _ => rfl
  exact (PolyRaw.ite hv hb
    (PolyRaw.const ((0, [], 0, 0, [], 0) : BusRoutingInstance))).congr fun _ => rfl

/-- **SAT reduces to BUS ROUTING.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1982), problem [1]; Rock
(1982). -/
public theorem satDec_polyManyOneRed_busRouting :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec busRoutingDec := by
  refine .trans NonTautology3Dnf.satDec_polyManyOneRed_nonTautology3Dnf ?_
  have hf := PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool))))
    polyRaw_reduce (0, [], 0, 0, [], 0)
  refine ⟨_, hf.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := NonTautology3DnfInstance) x with
  | none => simp [nonTautology3DnfDec, busRoutingDec, hx, WellFormed]
  | some i => simp [nonTautology3DnfDec, busRoutingDec, hx, reduce_correct i]

end MetaMathlibExt.Complexity.NPComplete.BusRouting
