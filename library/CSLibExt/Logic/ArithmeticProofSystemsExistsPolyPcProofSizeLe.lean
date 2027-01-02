/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.ArithmeticProofSystems
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Bounding $\mathbb P_c(\mathbb F)$ proof size by endpoint size and number of lines

This module proves `Cslib.Logic.ArithmeticProofSystems.exists_poly_pc_proofSize_le`: for every
field $\mathbb F$ and every type $V$ of variables, every $\mathbb P_c(\mathbb F)$ proof with $k$
lines of an equation $F = G$ between circuits $F, G$ of size at most $s$ yields a
$\mathbb P_c(\mathbb F)$ proof of $F = G$ of size at most $6144 (s + k + 1)^2$.

## Proof

Every circuit unfolds to the tree it computes, with no shared nodes. Isomorphic circuits, and the
two sides of an instance of C1 or C2, unfold to the same tree. Collect in a set $S$ the trees of
the two sides of every line of the given proof together with their children, and the trees at the
nodes of $F$ and of $G$: at most $6k + 2s$ trees. Reading a tree from the root, keep the subtrees
in $S$ and cut every other subtree to the leaf $0$. Each cut tree has at most $|S| + 1$ distinct
subtrees, and one pre-circuit has a node computing each of them; the subcircuit at that node, the
nodes from which it is reachable, is a circuit of size at most $|S| + 1$ that computes the cut
tree. A line $L = R$ of the given proof becomes at most $60$ lines ending in the equation between
the subcircuits of the cut trees of $L$ and $R$: C1 and C2 split such a subcircuit into the
disjoint sum or product of the subcircuits of its children, R3 and R4 rebuild sums and products,
and the axiom or rule of the line is applied to the subcircuits. Going through the nodes of $F$,
its leaves and then its gates in order, A1 at a leaf and C1, C2, R3, R4 at a gate, with R1 and
R2 to chain equations, prove that the subcircuit of $F$ at the node equals the subcircuit of the
cut tree of that node; with A1 and R1, R2 at the output, at most $6s + 3$ lines prove that $F$
equals the subcircuit of its tree, and likewise for $G$. Three more lines prove $F = G$. Every
circuit in the new proof has size at most $8(|S| + s + 2)$, and the proof has at most
$12s + 60k + 9$ lines.

## Main results

* `Cslib.Logic.ArithmeticProofSystems.exists_poly_pc_proofSize_le`: the bound, with the
  polynomial $q(x, y) = 6144 (x + y + 1)^2$.

## References

* Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities", *SIAM Journal
  on Computing*, 2015 (conference version STOC 2012), https://doi.org/10.1137/130917788;
  numbering as in arXiv:1112.6265v2 (Section 1.1, definitions of the systems, Proposition 1,
  Proposition 2 and Remark 3).
-/

namespace Cslib.Logic.ArithmeticProofSystems

open Cslib.Complexity.Algebraic PreCircuit

universe u v

/-- The tree that a circuit unfolds to. -/
private inductive Tm (𝔽 : Type u) (V : Type v)
  | leaf (z : LeafLabel 𝔽 V)
  | node (op : GateLabel) (a b : Tm 𝔽 V)
  deriving DecidableEq

section Helpers

variable {𝔽 : Type u} {V : Type v}

/-! ### Trees of circuits -/

private def gateOp {E A : Type*} {n : ℕ} (g : ArithmeticGate E A n) : GateLabel :=
  (gateLabel g).getD .plus

private def opTree (H : PreCircuit 𝔽 V) {n : ℕ} (rec : Fin n → Tm 𝔽 V) :
    ArithmeticOperand Empty (Fin H.leaves) n → Tm 𝔽 V
  | .constant e => e.elim
  | .input l => .leaf (H.label l)
  | .node j => rec j

private def gateTree (H : PreCircuit 𝔽 V) (i : Fin H.graph.size) : Tm 𝔽 V :=
  .node (gateOp (H.graph.gate i))
    (opTree H (fun j => gateTree H ⟨j.val, lt_trans j.isLt i.isLt⟩)
      (gateOperand (H.graph.gate i) .left))
    (opTree H (fun j => gateTree H ⟨j.val, lt_trans j.isLt i.isLt⟩)
      (gateOperand (H.graph.gate i) .right))
termination_by i.val
decreasing_by all_goals exact j.isLt

private def treeAt (H : PreCircuit 𝔽 V) : H.Node → Tm 𝔽 V
  | .inl l => .leaf (H.label l)
  | .inr i => gateTree H i

private def tree (H : PreCircuit 𝔽 V) : Tm 𝔽 V :=
  treeAt H H.outputNode

private def nodeRank {a b : ℕ} : Fin a ⊕ Fin b → ℕ
  | .inl _ => 0
  | .inr i => i.val + 1

private theorem refers_unique (H : PreCircuit 𝔽 V) {n : ℕ}
    {o : ArithmeticOperand Empty (Fin H.leaves) n} {w w' : H.Node} (h : H.Refers o w)
    (h' : H.Refers o w') : w = w' := by
  rcases o with e | l | j
  · exact e.elim
  · rcases w with l₁ | i₁ <;> rcases w' with l₂ | i₂ <;> simp_all [Refers]
  · rcases w with l₁ | i₁ <;> rcases w' with l₂ | i₂ <;> simp_all [Refers, Fin.ext_iff]

private theorem exists_refers (H : PreCircuit 𝔽 V) {n : ℕ} (hn : n ≤ H.graph.size)
    (o : ArithmeticOperand Empty (Fin H.leaves) n) : ∃ w, H.Refers o w := by
  rcases o with e | l | j
  · exact e.elim
  · exact ⟨.inl l, rfl⟩
  · exact ⟨.inr ⟨j.val, lt_of_lt_of_le j.isLt hn⟩, rfl⟩

private theorem refers_rank (H : PreCircuit 𝔽 V) {n : ℕ}
    {o : ArithmeticOperand Empty (Fin H.leaves) n} {w : H.Node} (h : H.Refers o w) :
    nodeRank w ≤ n := by
  rcases o with e | l | j
  · exact e.elim
  · rcases w with l' | i' <;> simp_all [Refers, nodeRank]
  · rcases w with l' | i'
    · simp_all [Refers]
    · simp only [Refers] at h
      simp only [nodeRank]
      omega

private theorem edge_rank {H : PreCircuit 𝔽 V} {u v : H.Node} (h : H.Edge u v) :
    nodeRank u < nodeRank v := by
  obtain ⟨i, b, rfl, hr⟩ := h
  have := refers_rank H hr
  change nodeRank u < i.val + 1
  omega

private theorem rtg_rank {H : PreCircuit 𝔽 V} {u v : H.Node}
    (h : Relation.ReflTransGen H.Edge u v) : nodeRank u ≤ nodeRank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (edge_rank hbc).le

private theorem opTree_eq (H : PreCircuit 𝔽 V) (i : Fin H.graph.size)
    {o : ArithmeticOperand Empty (Fin H.leaves) i.val} {w : H.Node} (h : H.Refers o w) :
    opTree H (fun j => gateTree H ⟨j.val, lt_trans j.isLt i.isLt⟩) o = treeAt H w := by
  rcases o with e | l | j
  · exact e.elim
  · rcases w with l' | i'
    · simp only [Refers] at h
      subst h
      rfl
    · simp [Refers] at h
  · rcases w with l' | i'
    · simp [Refers] at h
    · simp only [Refers] at h
      simp only [opTree, treeAt]
      congr 1
      exact Fin.ext h

private theorem treeAt_inr (H : PreCircuit 𝔽 V) (i : Fin H.graph.size) {x y : H.Node}
    (hx : H.Refers (gateOperand (H.graph.gate i) .left) x)
    (hy : H.Refers (gateOperand (H.graph.gate i) .right) y) :
    treeAt H (.inr i) = .node (gateOp (H.graph.gate i)) (treeAt H x) (treeAt H y) := by
  change gateTree H i = _
  rw [gateTree, opTree_eq H i hx, opTree_eq H i hy]

private theorem treeAt_embed {F H : PreCircuit 𝔽 V} {f : F.Node → H.Node}
    (hf : F.IsEmbedding H f) (u : F.Node) : treeAt H (f u) = treeAt F u := by
  suffices ∀ n, ∀ u : F.Node, nodeRank u < n → treeAt H (f u) = treeAt F u from
    this _ u (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro u hu; exact absurd hu (Nat.not_lt_zero _)
  | succ n ih =>
    intro u hu
    rcases u with l | i
    · obtain ⟨l', hl', hlab⟩ := hf.2.1 l
      rw [hl']
      simp [treeAt, hlab]
    · obtain ⟨i', hi', hlab, href⟩ := hf.2.2 i
      obtain ⟨x, hx⟩ := exists_refers F i.isLt.le (gateOperand (F.graph.gate i) .left)
      obtain ⟨y, hy⟩ := exists_refers F i.isLt.le (gateOperand (F.graph.gate i) .right)
      rw [hi', treeAt_inr H i' (href _ _ hx) (href _ _ hy), treeAt_inr F i hx hy]
      have hop : gateOp (H.graph.gate i') = gateOp (F.graph.gate i) := by
        simp only [gateOp, hlab]
      have hxr := refers_rank F hx
      have hyr := refers_rank F hy
      simp only [nodeRank] at hu
      rw [hop, ih x (by omega), ih y (by omega)]

/-! ### Out-degree -/

private theorem outDegree_eq_zero_iff (H : PreCircuit 𝔽 V) (u : H.Node) :
    H.outDegree u = 0 ↔ ∀ i b, ¬ H.Refers (gateOperand (H.graph.gate i) b) u := by
  unfold outDegree
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [Prod.forall]

private theorem refers_output (H : PreCircuit 𝔽 V) : H.Refers (H.graph.output ()) H.outputNode := by
  unfold outputNode
  split
  · rename_i e _
    exact e.elim
  · rename_i l h
    rw [h]
    rfl
  · rename_i j h
    rw [h]
    rfl

/-! ### Disjoint sums and products -/

private def mkGate {A : Type} {n : ℕ} (o : GateLabel) (a b : ArithmeticOperand Empty A n) :
    ArithmeticGate Empty A n :=
  match o with
  | .plus => .add a b
  | .times => .mul a b

private def opC (o : GateLabel) (F G : PreCircuit 𝔽 V) : PreCircuit 𝔽 V :=
  F.combine G (mkGate o)

private theorem opC_plus (F G : PreCircuit 𝔽 V) : opC .plus F G = F + G := rfl

private theorem opC_times (F G : PreCircuit 𝔽 V) : opC .times F G = F * G := rfl

private theorem gateLabel_mkGate {A : Type} {n : ℕ} (o : GateLabel)
    (a b : ArithmeticOperand Empty A n) : gateLabel (mkGate o a b) = some o := by
  cases o <;> rfl

private theorem gateOperand_mkGate {A : Type} {n : ℕ} (o : GateLabel)
    (a b : ArithmeticOperand Empty A n) :
    gateOperand (mkGate o a b) .left = a ∧ gateOperand (mkGate o a b) .right = b := by
  cases o <;> exact ⟨rfl, rfl⟩

private theorem gateLabel_mapGate {E E' A A' : Type*} {n n' : ℕ} (fE : E → E') (fA : A → A')
    (fN : Fin n → Fin n') (g : ArithmeticGate E A n) :
    gateLabel (mapGate fE fA fN g) = gateLabel g := by
  cases g <;> rfl

private theorem gateOperand_mapGate {E E' A A' : Type*} {n n' : ℕ} (fE : E → E') (fA : A → A')
    (fN : Fin n → Fin n') (g : ArithmeticGate E A n) (b : Side) :
    gateOperand (mapGate fE fA fN g) b = mapOperand fE fA fN (gateOperand g b) := by
  cases g <;> cases b <;> rfl

section Combine

variable (F G : PreCircuit 𝔽 V) (o : GateLabel)

private def gL (i : Fin F.graph.size) : Fin (opC o F G).graph.size :=
  Fin.castSucc (Fin.castAdd G.graph.size i)

private def gR (j : Fin G.graph.size) : Fin (opC o F G).graph.size :=
  Fin.castSucc (Fin.natAdd F.graph.size j)

private def gTop : Fin (opC o F G).graph.size :=
  Fin.last _

private def inlC : F.Node → (opC o F G).Node
  | .inl l => .inl (Fin.castAdd G.leaves l)
  | .inr i => .inr (gL F G o i)

private def inrC : G.Node → (opC o F G).Node
  | .inl l => .inl (Fin.natAdd F.leaves l)
  | .inr j => .inr (gR F G o j)

private theorem opC_outputNode : (opC o F G).outputNode = .inr (gTop F G o) := rfl

private theorem refers_mapL {n n' : ℕ} (fN : Fin n → Fin n')
    (hfN : ∀ k, (fN k).val = k.val) (a : ArithmeticOperand Empty (Fin F.leaves) n)
    (u : F.Node) (h : F.Refers a u) :
    (opC o F G).Refers (mapOperand id (Fin.castAdd G.leaves) fN a) (inlC F G o u) := by
  rcases a with e | l | j
  · exact e.elim
  · rcases u with l' | i'
    · simp only [Refers] at h
      subst h
      rfl
    · simp [Refers] at h
  · rcases u with l' | i'
    · simp [Refers] at h
    · simp only [Refers] at h
      change (fN j).val = i'.val
      rw [hfN, h]

private theorem refers_mapL_inv {n n' : ℕ} (fN : Fin n → Fin n')
    (hfN : ∀ k, (fN k).val = k.val) (a : ArithmeticOperand Empty (Fin F.leaves) n)
    (u : F.Node) (h : (opC o F G).Refers (mapOperand id (Fin.castAdd G.leaves) fN a)
      (inlC F G o u)) : F.Refers a u := by
  rcases a with e | l | j
  · exact e.elim
  · rcases u with l' | i'
    · change Fin.castAdd G.leaves l = Fin.castAdd G.leaves l' at h
      exact Fin.castAdd_injective _ _ h
    · exact h.elim
  · rcases u with l' | i'
    · exact h.elim
    · change (fN j).val = i'.val at h
      rw [hfN] at h
      exact h

private theorem refers_mapR {n n' : ℕ} (fN : Fin n → Fin n')
    (hfN : ∀ k, (fN k).val = F.graph.size + k.val) (a : ArithmeticOperand Empty (Fin G.leaves) n)
    (u : G.Node) (h : G.Refers a u) :
    (opC o F G).Refers (mapOperand id (Fin.natAdd F.leaves) fN a) (inrC F G o u) := by
  rcases a with e | l | j
  · exact e.elim
  · rcases u with l' | i'
    · simp only [Refers] at h
      subst h
      rfl
    · simp [Refers] at h
  · rcases u with l' | i'
    · simp [Refers] at h
    · simp only [Refers] at h
      change (fN j).val = F.graph.size + i'.val
      rw [hfN, h]

private theorem refers_mapR_inv {n n' : ℕ} (fN : Fin n → Fin n')
    (hfN : ∀ k, (fN k).val = F.graph.size + k.val) (a : ArithmeticOperand Empty (Fin G.leaves) n)
    (u : G.Node) (h : (opC o F G).Refers (mapOperand id (Fin.natAdd F.leaves) fN a)
      (inrC F G o u)) : G.Refers a u := by
  rcases a with e | l | j
  · exact e.elim
  · rcases u with l' | i'
    · change Fin.natAdd F.leaves l = Fin.natAdd F.leaves l' at h
      exact Fin.natAdd_injective _ _ h
    · exact h.elim
  · rcases u with l' | i'
    · exact h.elim
    · change (fN j).val = F.graph.size + i'.val at h
      rw [hfN] at h
      change j.val = i'.val
      omega

private theorem gateLabel_gL (i : Fin F.graph.size) :
    gateLabel ((opC o F G).graph.gate (gL F G o i)) = gateLabel (F.graph.gate i) := by
  simp only [gL, opC, combine, Fin.lastCases_castSucc, Fin.addCases_left, gateLabel_mapGate]

private theorem gateLabel_gR (j : Fin G.graph.size) :
    gateLabel ((opC o F G).graph.gate (gR F G o j)) = gateLabel (G.graph.gate j) := by
  simp only [gR, opC, combine, Fin.lastCases_castSucc, Fin.addCases_right, gateLabel_mapGate]

private theorem gateLabel_gTop : gateLabel ((opC o F G).graph.gate (gTop F G o)) = some o := by
  simp only [gTop, opC, combine, Fin.lastCases_last]
  exact gateLabel_mkGate _ _ _

private theorem refers_gL (i : Fin F.graph.size) (b : Side) (u : F.Node) :
    (opC o F G).Refers (gateOperand ((opC o F G).graph.gate (gL F G o i)) b) (inlC F G o u) ↔
      F.Refers (gateOperand (F.graph.gate i) b) u := by
  simp only [gL, opC, combine, Fin.lastCases_castSucc, Fin.addCases_left, gateOperand_mapGate]
  exact ⟨refers_mapL_inv F G o id (fun _ => rfl) _ u, refers_mapL F G o id (fun _ => rfl) _ u⟩

private theorem refers_gR (j : Fin G.graph.size) (b : Side) (u : G.Node) :
    (opC o F G).Refers (gateOperand ((opC o F G).graph.gate (gR F G o j)) b) (inrC F G o u) ↔
      G.Refers (gateOperand (G.graph.gate j) b) u := by
  simp only [gR, opC, combine, Fin.lastCases_castSucc, Fin.addCases_right, gateOperand_mapGate]
  exact ⟨refers_mapR_inv F G o _ (fun _ => rfl) _ u, refers_mapR F G o _ (fun _ => rfl) _ u⟩

private theorem refers_gTop_left :
    (opC o F G).Refers (gateOperand ((opC o F G).graph.gate (gTop F G o)) .left)
      (inlC F G o F.outputNode) := by
  simp only [gTop, opC, combine, Fin.lastCases_last, gateOperand_mkGate]
  exact refers_mapL F G o (Fin.castAdd G.graph.size) (fun _ => rfl) _ _ (refers_output F)

private theorem refers_gTop_right :
    (opC o F G).Refers (gateOperand ((opC o F G).graph.gate (gTop F G o)) .right)
      (inrC F G o G.outputNode) := by
  simp only [gTop, opC, combine, Fin.lastCases_last, gateOperand_mkGate]
  exact refers_mapR F G o (Fin.natAdd F.graph.size) (fun _ => rfl) _ _ (refers_output G)

private theorem inlC_isEmbedding : F.IsEmbedding (opC o F G) (inlC F G o) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (l₁ | i₁) (l₂ | i₂) h
    · simp only [inlC] at h
      injection h with h
      exact congrArg _ (Fin.castAdd_injective _ _ h)
    · simp [inlC] at h
    · simp [inlC] at h
    · simp only [inlC] at h
      injection h with h
      exact congrArg _ (Fin.castAdd_injective _ _ (Fin.castSucc_injective _ h))
  · intro l
    refine ⟨Fin.castAdd G.leaves l, rfl, ?_⟩
    change Fin.append F.label G.label (Fin.castAdd G.leaves l) = F.label l
    rw [Fin.append_left]
  · intro i
    exact ⟨gL F G o i, rfl, gateLabel_gL F G o i, fun b w hw => (refers_gL F G o i b w).2 hw⟩

private theorem inrC_isEmbedding : G.IsEmbedding (opC o F G) (inrC F G o) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (l₁ | i₁) (l₂ | i₂) h
    · simp only [inrC] at h
      injection h with h
      exact congrArg _ (Fin.natAdd_injective _ _ h)
    · simp [inrC] at h
    · simp [inrC] at h
    · simp only [inrC] at h
      injection h with h
      exact congrArg _ (Fin.natAdd_injective _ _ (Fin.castSucc_injective _ h))
  · intro l
    refine ⟨Fin.natAdd F.leaves l, rfl, ?_⟩
    change Fin.append F.label G.label (Fin.natAdd F.leaves l) = G.label l
    rw [Fin.append_right]
  · intro i
    exact ⟨gR F G o i, rfl, gateLabel_gR F G o i, fun b w hw => (refers_gR F G o i b w).2 hw⟩

private theorem tree_opC : tree (opC o F G) = .node o (tree F) (tree G) := by
  unfold tree
  rw [opC_outputNode, treeAt_inr _ _ (refers_gTop_left F G o) (refers_gTop_right F G o),
    treeAt_embed (inlC_isEmbedding F G o), treeAt_embed (inrC_isEmbedding F G o)]
  simp only [gateOp, gateLabel_gTop, Option.getD_some]

private theorem size_opC : (opC o F G).size = F.size + G.size + 1 := by
  simp only [size, opC, combine]
  omega

private theorem opC_cover (w : (opC o F G).Node) :
    (∃ u, w = inlC F G o u) ∨ (∃ v, w = inrC F G o v) ∨ w = .inr (gTop F G o) := by
  rcases w with ⟨l, hl⟩ | ⟨k, hk⟩
  · change l < F.leaves + G.leaves at hl
    by_cases h : l < F.leaves
    · exact .inl ⟨.inl ⟨l, h⟩, rfl⟩
    · refine .inr (.inl ⟨.inl ⟨l - F.leaves, by omega⟩, ?_⟩)
      simp only [inrC]
      congr 1
      apply Fin.ext
      change l = F.leaves + (l - F.leaves)
      omega
  · change k < F.graph.size + G.graph.size + 1 at hk
    by_cases h : k < F.graph.size
    · exact .inl ⟨.inr ⟨k, h⟩, rfl⟩
    · by_cases h' : k < F.graph.size + G.graph.size
      · refine .inr (.inl ⟨.inr ⟨k - F.graph.size, by omega⟩, ?_⟩)
        simp only [inrC]
        congr 1
        apply Fin.ext
        change k = F.graph.size + (k - F.graph.size)
        omega
      · refine .inr (.inr ?_)
        congr 1
        apply Fin.ext
        change k = F.graph.size + G.graph.size
        omega

private theorem inlC_ne_top (u : F.Node) : inlC F G o u ≠ .inr (gTop F G o) := by
  rcases u with l | i
  · simp [inlC]
  · intro h
    simp only [inlC, Sum.inr.injEq] at h
    have h' := congrArg Fin.val h
    change i.val = F.graph.size + G.graph.size at h'
    have := i.isLt
    omega

private theorem inrC_ne_top (u : G.Node) : inrC F G o u ≠ .inr (gTop F G o) := by
  rcases u with l | i
  · simp [inrC]
  · intro h
    simp only [inrC, Sum.inr.injEq] at h
    have h' := congrArg Fin.val h
    change F.graph.size + i.val = F.graph.size + G.graph.size at h'
    have := i.isLt
    omega

private theorem isCircuit_opC (hF : F.IsCircuit) (hG : G.IsCircuit) : (opC o F G).IsCircuit := by
  refine ⟨fun k => ?_, fun w => ?_⟩
  · rcases opC_cover F G o (.inr k) with ⟨u, hu⟩ | ⟨v, hv⟩ | hk
    · rcases u with l | i
      · simp [inlC] at hu
      · simp only [inlC, Sum.inr.injEq] at hu
        rw [hu, gateLabel_gL]
        exact hF.1 i
    · rcases v with l | j
      · simp [inrC] at hv
      · simp only [inrC, Sum.inr.injEq] at hv
        rw [hv, gateLabel_gR]
        exact hG.1 j
    · simp only [Sum.inr.injEq] at hk
      rw [hk, gateLabel_gTop]
      simp
  rw [outDegree_eq_zero_iff, opC_outputNode]
  rcases opC_cover F G o w with ⟨u, rfl⟩ | ⟨v, rfl⟩ | rfl
  · simp only [inlC_ne_top, iff_false, not_forall, not_not]
    by_cases hu : u = F.outputNode
    · subst hu
      exact ⟨_, .left, refers_gTop_left F G o⟩
    · have := (hF.2 u).not.2 hu
      rw [outDegree_eq_zero_iff] at this
      simp only [not_forall, not_not] at this
      obtain ⟨i, b, h⟩ := this
      exact ⟨_, b, (refers_gL F G o i b u).2 h⟩
  · simp only [inrC_ne_top, iff_false, not_forall, not_not]
    by_cases hv : v = G.outputNode
    · subst hv
      exact ⟨_, .right, refers_gTop_right F G o⟩
    · have := (hG.2 v).not.2 hv
      rw [outDegree_eq_zero_iff] at this
      simp only [not_forall, not_not] at this
      obtain ⟨i, b, h⟩ := this
      exact ⟨_, b, (refers_gR F G o i b v).2 h⟩
  · simp only [iff_true]
    intro k b h
    have h1 := refers_rank _ h
    have h2 : k.val < F.graph.size + G.graph.size + 1 := k.isLt
    change F.graph.size + G.graph.size + 1 ≤ k.val at h1
    omega

end Combine

private theorem isCircuit_leaf (z : LeafLabel 𝔽 V) : (leaf z).IsCircuit := by
  refine ⟨fun i => i.elim0, fun w => ?_⟩
  rw [outDegree_eq_zero_iff]
  rcases w with ⟨l, hl⟩ | i
  · have hl' : l = 0 := by
      change l < 1 at hl
      omega
    subst hl'
    exact ⟨fun _ => rfl, fun _ i => i.elim0⟩
  · exact i.elim0

private theorem tree_leaf (z : LeafLabel 𝔽 V) : tree (leaf z) = .leaf z := rfl

private theorem size_leaf (z : LeafLabel 𝔽 V) : (leaf z).size = 1 := rfl

/-! ### The subcircuit at a node -/

section Extract

variable (H : PreCircuit 𝔽 V) (x : H.Node)

open scoped Classical in
private noncomputable def ancL : Finset (Fin H.leaves) :=
  Finset.univ.filter fun l => Relation.ReflTransGen H.Edge (.inl l) x

open scoped Classical in
private noncomputable def ancG : Finset (Fin H.graph.size) :=
  Finset.univ.filter fun i => Relation.ReflTransGen H.Edge (.inr i) x

private theorem mem_ancL {l : Fin H.leaves} :
    l ∈ ancL H x ↔ Relation.ReflTransGen H.Edge (.inl l) x := by
  simp [ancL]

private theorem mem_ancG {i : Fin H.graph.size} :
    i ∈ ancG H x ↔ Relation.ReflTransGen H.Edge (.inr i) x := by
  simp [ancG]

private noncomputable def isoL : Fin (ancL H x).card ≃o ancL H x :=
  (ancL H x).orderIsoOfFin rfl

private noncomputable def isoG : Fin (ancG H x).card ≃o ancG H x :=
  (ancG H x).orderIsoOfFin rfl

private theorem isoG_lt (k : Fin (ancG H x).card) {j : Fin H.graph.size} (hj : j ∈ ancG H x)
    (hjk : j.val < ((isoG H x) k).1.val) : ((isoG H x).symm ⟨j, hj⟩).val < k.val := by
  have : (isoG H x).symm ⟨j, hj⟩ < k := by
    rw [OrderIso.symm_apply_lt]
    exact hjk
  exact this

private noncomputable def resOperand (k : Fin (ancG H x).card)
    (o : ArithmeticOperand Empty (Fin H.leaves) ((isoG H x) k).1.val)
    (ho : ∀ w, H.Refers o w → Relation.ReflTransGen H.Edge w x) :
    ArithmeticOperand Empty (Fin (ancL H x).card) k.val :=
  match o, ho with
  | .constant e, _ => e.elim
  | .input l, ho => .input ((isoL H x).symm ⟨l, (mem_ancL H x).2 (ho (.inl l) rfl)⟩)
  | .node j, ho =>
    .node ⟨((isoG H x).symm ⟨⟨j.val, lt_trans j.isLt ((isoG H x) k).1.isLt⟩,
      (mem_ancG H x).2 (ho (.inr _) rfl)⟩).val, isoG_lt H x k _ j.isLt⟩

private noncomputable def resGate (k : Fin (ancG H x).card) :
    (g : ArithmeticGate Empty (Fin H.leaves) ((isoG H x) k).1.val) →
      (∀ b w, H.Refers (gateOperand g b) w → Relation.ReflTransGen H.Edge w x) →
      ArithmeticGate Empty (Fin (ancL H x).card) k.val
  | .add a c, h => .add (resOperand H x k a (h .left)) (resOperand H x k c (h .right))
  | .sub a c, h => .sub (resOperand H x k a (h .left)) (resOperand H x k c (h .right))
  | .mul a c, h => .mul (resOperand H x k a (h .left)) (resOperand H x k c (h .right))

private theorem gate_anc (k : Fin (ancG H x).card) (b : Side) (w : H.Node)
    (h : H.Refers (gateOperand (H.graph.gate ((isoG H x) k).1) b) w) :
    Relation.ReflTransGen H.Edge w x :=
  Relation.ReflTransGen.head ⟨_, b, rfl, h⟩ ((mem_ancG H x).1 ((isoG H x) k).2)

private noncomputable def resOut : (y : H.Node) → Relation.ReflTransGen H.Edge y x →
    ArithmeticOperand Empty (Fin (ancL H x).card) (ancG H x).card
  | .inl l, h => .input ((isoL H x).symm ⟨l, (mem_ancL H x).2 h⟩)
  | .inr i, h => .node ((isoG H x).symm ⟨i, (mem_ancG H x).2 h⟩)

/-- The subcircuit of `H` at the node `x`: the nodes from which `x` is reachable. -/
private noncomputable abbrev extract : PreCircuit 𝔽 V where
  leaves := (ancL H x).card
  label k := H.label ((isoL H x) k).1
  graph :=
    { size := (ancG H x).card
      gate := fun k => resGate H x k (H.graph.gate ((isoG H x) k).1) (gate_anc H x k)
      output := fun _ => resOut H x x .refl }

private noncomputable def iota : (extract H x).Node → H.Node
  | .inl k => .inl ((isoL H x) k).1
  | .inr k => .inr ((isoG H x) k).1

private theorem iota_reaches (w : (extract H x).Node) :
    Relation.ReflTransGen H.Edge (iota H x w) x := by
  rcases w with k | k
  · exact (mem_ancL H x).1 ((isoL H x) k).2
  · exact (mem_ancG H x).1 ((isoG H x) k).2

private theorem iota_surj {v : H.Node} (hv : Relation.ReflTransGen H.Edge v x) :
    ∃ w, iota H x w = v := by
  rcases v with l | i
  · exact ⟨.inl ((isoL H x).symm ⟨l, (mem_ancL H x).2 hv⟩), by simp [iota]⟩
  · exact ⟨.inr ((isoG H x).symm ⟨i, (mem_ancG H x).2 hv⟩), by simp [iota]⟩

private theorem iota_injective : Function.Injective (iota H x) := by
  rintro (k₁ | k₁) (k₂ | k₂) h <;> simp only [iota, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq] at h
  · exact congrArg _ ((isoL H x).injective (Subtype.ext h))
  · exact congrArg _ ((isoG H x).injective (Subtype.ext h))

private theorem refers_resOperand (k : Fin (ancG H x).card)
    (o : ArithmeticOperand Empty (Fin H.leaves) ((isoG H x) k).1.val)
    (ho : ∀ w, H.Refers o w → Relation.ReflTransGen H.Edge w x) (w : (extract H x).Node) :
    (extract H x).Refers (resOperand H x k o ho) w ↔ H.Refers o (iota H x w) := by
  rcases o with e | l | j
  · exact e.elim
  · rcases w with k' | k'
    · change (isoL H x).symm ⟨l, _⟩ = k' ↔ l = ((isoL H x) k').1
      rw [OrderIso.symm_apply_eq, Subtype.ext_iff]
    · exact ⟨False.elim, False.elim⟩
  · rcases w with k' | k'
    · exact ⟨False.elim, False.elim⟩
    · change ((isoG H x).symm ⟨⟨j.val, _⟩, _⟩).val = k'.val ↔ j.val = ((isoG H x) k').1.val
      rw [← Fin.ext_iff, OrderIso.symm_apply_eq, Subtype.ext_iff, Fin.ext_iff]

private theorem gateOperand_resGate (k : Fin (ancG H x).card)
    (g : ArithmeticGate Empty (Fin H.leaves) ((isoG H x) k).1.val)
    (h : ∀ b w, H.Refers (gateOperand g b) w → Relation.ReflTransGen H.Edge w x) (b : Side) :
    gateOperand (resGate H x k g h) b = resOperand H x k (gateOperand g b) (h b) := by
  cases g <;> cases b <;> rfl

private theorem gateLabel_resGate (k : Fin (ancG H x).card)
    (g : ArithmeticGate Empty (Fin H.leaves) ((isoG H x) k).1.val)
    (h : ∀ b w, H.Refers (gateOperand g b) w → Relation.ReflTransGen H.Edge w x) :
    gateLabel (resGate H x k g h) = gateLabel g := by
  cases g <;> rfl

private theorem refers_extract (k : Fin (ancG H x).card) (b : Side) (w : (extract H x).Node) :
    (extract H x).Refers (gateOperand ((extract H x).graph.gate k) b) w ↔
      H.Refers (gateOperand (H.graph.gate ((isoG H x) k).1) b) (iota H x w) := by
  change (extract H x).Refers
    (gateOperand (resGate H x k (H.graph.gate ((isoG H x) k).1) (gate_anc H x k)) b) w ↔ _
  rw [gateOperand_resGate, refers_resOperand]

private theorem iota_outputNode : iota H x (extract H x).outputNode = x := by
  cases x with
  | inl l => simp [outputNode, extract, resOut, iota]
  | inr i => simp [outputNode, extract, resOut, iota]

private theorem iota_isEmbedding : (extract H x).IsEmbedding H (iota H x) := by
  refine ⟨iota_injective H x, fun k => ⟨_, rfl, rfl⟩, fun k => ⟨_, rfl, ?_,
    fun b w hw => (refers_extract H x k b w).1 hw⟩⟩
  change _ = gateLabel (resGate H x k _ _)
  rw [gateLabel_resGate]

private theorem isSubcircuitAt_extract : H.IsSubcircuitAt x (extract H x) :=
  ⟨iota H x, iota_isEmbedding H x, iota_outputNode H x,
    fun _ => ⟨fun ⟨w, hw⟩ => hw ▸ iota_reaches H x w, iota_surj H x⟩⟩

private theorem iota_closed (v : H.Node) (w : (extract H x).Node)
    (h : H.Edge v (iota H x w)) : ∃ v', iota H x v' = v :=
  iota_surj H x (.head h (iota_reaches H x w))

end Extract

/-! ### Transfer of subcircuits along embeddings -/

private theorem edge_of_embedding {K H : PreCircuit 𝔽 V} {g : K.Node → H.Node}
    (hg : K.IsEmbedding H g) {a b : K.Node} (h : K.Edge a b) : H.Edge (g a) (g b) := by
  obtain ⟨k, s, rfl, hr⟩ := h
  obtain ⟨k', hk', -, href⟩ := hg.2.2 k
  exact ⟨k', s, hk', href s a hr⟩

private theorem edge_reflect {K H : PreCircuit 𝔽 V} {g : K.Node → H.Node}
    (hg : K.IsEmbedding H g) {a b : K.Node} (h : H.Edge (g a) (g b)) : K.Edge a b := by
  obtain ⟨i', s, hb, hr⟩ := h
  rcases b with l | k
  · obtain ⟨l', hl', -⟩ := hg.2.1 l
    rw [hl'] at hb
    exact absurd hb (by simp)
  · obtain ⟨k', hk', -, href⟩ := hg.2.2 k
    rw [hk'] at hb
    have hi : k' = i' := Sum.inr_injective hb
    subst hi
    obtain ⟨r, hr'⟩ := exists_refers K k.isLt.le (gateOperand (K.graph.gate k) s)
    have := refers_unique H (href s r hr') hr
    rw [hg.1 this] at hr'
    exact ⟨k, s, rfl, hr'⟩

private theorem rtg_map {K H : PreCircuit 𝔽 V} {g : K.Node → H.Node}
    (hg : K.IsEmbedding H g) {a b : K.Node} (h : Relation.ReflTransGen K.Edge a b) :
    Relation.ReflTransGen H.Edge (g a) (g b) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (edge_of_embedding hg hbc)

private theorem range_of_rtg {K H : PreCircuit 𝔽 V} {g : K.Node → H.Node}
    (hclosed : ∀ v w, H.Edge v (g w) → ∃ v', g v' = v) {v : H.Node} {x' : K.Node}
    (h : Relation.ReflTransGen H.Edge v (g x')) : ∃ v', g v' = v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨x', rfl⟩
  | head hab _ ih =>
    obtain ⟨c, rfl⟩ := ih
    exact hclosed _ _ hab

private theorem rtg_reflect {K H : PreCircuit 𝔽 V} {g : K.Node → H.Node}
    (hg : K.IsEmbedding H g) (hclosed : ∀ v w, H.Edge v (g w) → ∃ v', g v' = v)
    {v x' : K.Node} (h : Relation.ReflTransGen H.Edge (g v) (g x')) :
    Relation.ReflTransGen K.Edge v x' := by
  suffices ∀ a, Relation.ReflTransGen H.Edge a (g x') → ∀ v, g v = a →
      Relation.ReflTransGen K.Edge v x' from this _ h v rfl
  intro a ha
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro v hv
    rw [hg.1 hv]
  | head hac hc ih =>
    intro v hv
    obtain ⟨c', rfl⟩ := range_of_rtg hclosed hc
    exact .head (edge_reflect hg (hv ▸ hac)) (ih c' rfl)

private theorem isSubcircuitAt_transfer {K H J : PreCircuit 𝔽 V} {g : K.Node → H.Node}
    (hg : K.IsEmbedding H g) (hclosed : ∀ v w, H.Edge v (g w) → ∃ v', g v' = v) {x' : K.Node}
    (hJ : H.IsSubcircuitAt (g x') J) : K.IsSubcircuitAt x' J := by
  obtain ⟨f, hf, hfo, himg⟩ := hJ
  have hr : ∀ w, ∃ v', g v' = f w := fun w => range_of_rtg hclosed ((himg _).1 ⟨w, rfl⟩)
  choose f' hf' using hr
  refine ⟨f', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b h
    apply hf.1
    rw [← hf' a, ← hf' b, h]
  · intro l
    obtain ⟨l', hl', hlab⟩ := hf.2.1 l
    rcases hw : f' (.inl l) with k | k
    · obtain ⟨l'', hl'', hlab'⟩ := hg.2.1 k
      refine ⟨k, rfl, ?_⟩
      have := hf' (.inl l)
      rw [hw, hl'', hl'] at this
      cases this
      rw [← hlab', hlab]
    · exfalso
      obtain ⟨k', hk', -⟩ := hg.2.2 k
      have := hf' (.inl l)
      rw [hw, hk', hl'] at this
      exact absurd this (by simp)
  · intro i
    obtain ⟨i', hi', hlab, href⟩ := hf.2.2 i
    rcases hw : f' (.inr i) with k | k
    · exfalso
      obtain ⟨l'', hl'', -⟩ := hg.2.1 k
      have := hf' (.inr i)
      rw [hw, hl'', hi'] at this
      exact absurd this (by simp)
    · obtain ⟨k', hk', hlab', href'⟩ := hg.2.2 k
      have := hf' (.inr i)
      rw [hw, hk', hi'] at this
      have hk : k' = i' := Sum.inr_injective this
      subst hk
      refine ⟨k, rfl, hlab'.symm.trans hlab, fun b u hu => ?_⟩
      obtain ⟨r, hr⟩ := exists_refers K k.isLt.le (gateOperand (K.graph.gate k) b)
      have h1 := href' b r hr
      have h2 := href b u hu
      rw [← hf' u] at h2
      have := hg.1 (refers_unique H h1 h2)
      rw [← this]
      exact hr
  · apply hg.1
    rw [hf', hfo]
  · intro v
    constructor
    · rintro ⟨w, rfl⟩
      have := (himg (f w)).1 ⟨w, rfl⟩
      rw [← hf' w] at this
      exact rtg_reflect hg hclosed this
    · intro hv
      obtain ⟨w, hw⟩ := (himg _).2 (rtg_map hg hv)
      exact ⟨w, hg.1 ((hf' w).trans hw)⟩

/-! ### Properties of subcircuits -/

private theorem isJoin_extract (H : PreCircuit 𝔽 V) (i : Fin H.graph.size) {op : GateLabel}
    (hop : gateLabel (H.graph.gate i) = some op) {y z : H.Node}
    (hy : H.Refers (gateOperand (H.graph.gate i) .left) y)
    (hz : H.Refers (gateOperand (H.graph.gate i) .right) z) :
    (extract H (.inr i)).IsJoin op (extract H y) (extract H z) := by
  let o := (isoG H (.inr i)).symm ⟨i, (mem_ancG H _).2 .refl⟩
  have ho : (extract H (.inr i)).outputNode = .inr o := rfl
  have hio : ((isoG H (.inr i)) o).1 = i := by simp [o]
  obtain ⟨y', rfl⟩ := iota_surj H (.inr i) (.single ⟨i, .left, rfl, hy⟩)
  obtain ⟨z', rfl⟩ := iota_surj H (.inr i) (.single ⟨i, .right, rfl, hz⟩)
  refine ⟨o, y', z', ho, ?_, ?_, ?_, ?_, ?_⟩
  · change gateLabel (resGate H _ o _ _) = _
    rw [gateLabel_resGate, hio]
    exact hop
  · rw [refers_extract, hio]
    exact hy
  · rw [refers_extract, hio]
    exact hz
  · exact isSubcircuitAt_transfer (iota_isEmbedding H _) (iota_closed H _)
      (isSubcircuitAt_extract H _)
  · exact isSubcircuitAt_transfer (iota_isEmbedding H _) (iota_closed H _)
      (isSubcircuitAt_extract H _)

private theorem isCircuit_extract (H : PreCircuit 𝔽 V)
    (hH : ∀ i, gateLabel (H.graph.gate i) ≠ none) (x : H.Node) : (extract H x).IsCircuit := by
  refine ⟨fun k => ?_, fun w => ?_⟩
  · change gateLabel (resGate H x k _ _) ≠ none
    rw [gateLabel_resGate]
    exact hH _
  rw [outDegree_eq_zero_iff]
  constructor
  · intro h
    by_contra hne
    have hne' : iota H x w ≠ x := fun h' =>
      hne (iota_injective H x (h'.trans (iota_outputNode H x).symm))
    rcases (iota_reaches H x w).cases_head with h' | ⟨c, hc, hcx⟩
    · exact hne' h'
    · obtain ⟨c', rfl⟩ := iota_surj H x hcx
      obtain ⟨k, b, hk, hr⟩ := edge_reflect (iota_isEmbedding H x) hc
      subst hk
      exact h k b hr
  · rintro rfl k b hr
    have he : H.Edge (iota H x (extract H x).outputNode) (iota H x (.inr k)) :=
      edge_of_embedding (iota_isEmbedding H x) ⟨k, b, rfl, hr⟩
    rw [iota_outputNode] at he
    have h1 := edge_rank he
    have h2 := rtg_rank (iota_reaches H x (.inr k))
    omega

private theorem isomorphic_single {P Q : PreCircuit 𝔽 V} (hP : P.graph.size = 0)
    (hQ : Q.graph.size = 0) (hPl : P.leaves = 1) (hQl : Q.leaves = 1)
    (hlab : ∀ a b, P.label a = Q.label b) : P.Isomorphic Q := by
  have hQ0 : 0 < Q.leaves := by omega
  refine ⟨fun _ => .inl ⟨0, hQ0⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) -
    · have : a = b := by omega
      subst this
      rfl
    all_goals omega
  · exact fun l => ⟨⟨0, hQ0⟩, rfl, (hlab _ _).symm⟩
  · exact fun i => absurd i.isLt (by omega)
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · refine ⟨.inl ⟨0, by omega⟩, congrArg Sum.inl (Fin.ext ?_)⟩
      change 0 = c
      omega
    · omega
  · change Sum.inl ⟨0, hQ0⟩ = Q.outputNode
    unfold outputNode
    split
    · rename_i e _
      exact e.elim
    · rename_i l _
      exact congrArg Sum.inl (Fin.ext (by have := l.isLt; change 0 = l.val; omega))
    · rename_i j _
      have := j.isLt
      omega

private theorem rtg_to_leaf {H : PreCircuit 𝔽 V} {v : H.Node} {l : Fin H.leaves}
    (h : Relation.ReflTransGen H.Edge v (.inl l)) : v = .inl l := by
  rcases h.cases_tail with h | ⟨c, -, hc⟩
  · exact h.symm
  · obtain ⟨i, b, hi, -⟩ := hc
    exact absurd hi (by simp)

private theorem isomorphic_extract_leaf (H : PreCircuit 𝔽 V) (l : Fin H.leaves) :
    (extract H (.inl l)).Isomorphic (leaf (H.label l)) := by
  have hG : ancG H (.inl l) = ∅ := by
    ext i
    simp only [mem_ancG, Finset.notMem_empty, iff_false]
    intro h
    exact absurd (rtg_to_leaf h) (by simp)
  have hL : ancL H (.inl l) = {l} := by
    ext l'
    simp only [mem_ancL, Finset.mem_singleton]
    constructor
    · intro h
      exact Sum.inl_injective (rtg_to_leaf h)
    · rintro rfl
      exact .refl
  apply isomorphic_single
  · change (ancG H _).card = 0
    rw [hG]
    rfl
  · rfl
  · change (ancL H _).card = 1
    rw [hL]
    rfl
  · rfl
  · intro a b
    change H.label ((isoL H _) a).1 = H.label l
    have hmem : ((isoL H (.inl l)) a).1 ∈ ancL H (.inl l) := ((isoL H (.inl l)) a).2
    have : ((isoL H (.inl l)) a).1 = l :=
      Sum.inl_injective (rtg_to_leaf ((mem_ancL H _).1 hmem))
    rw [this]

private theorem reaches_output {H : PreCircuit 𝔽 V} (hH : H.IsCircuit) (v : H.Node) :
    Relation.ReflTransGen H.Edge v H.outputNode := by
  suffices ∀ n, ∀ v : H.Node, H.graph.size + 1 - nodeRank v ≤ n →
      Relation.ReflTransGen H.Edge v H.outputNode from this _ v le_rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    exfalso
    rcases v with l | i
    · simp [nodeRank] at hv
    · have := i.isLt
      simp only [nodeRank] at hv
      omega
  | succ n ih =>
    intro v hv
    by_cases hvo : v = H.outputNode
    · rw [hvo]
    · have := (hH.2 v).not.2 hvo
      rw [outDegree_eq_zero_iff] at this
      simp only [not_forall, not_not] at this
      obtain ⟨i, b, h⟩ := this
      have he : H.Edge v (.inr i) := ⟨i, b, rfl, h⟩
      have h1 := edge_rank he
      have h2 : nodeRank (Sum.inr i : H.Node) ≤ H.graph.size := i.isLt
      exact .head he (ih _ (by omega))

private theorem isomorphic_extract_output {H : PreCircuit 𝔽 V} (hH : H.IsCircuit) :
    (extract H H.outputNode).Isomorphic H :=
  ⟨iota H _, iota_isEmbedding H _, fun v => iota_surj H _ (reaches_output hH v),
    iota_outputNode H _⟩

private theorem size_eq_card (P : PreCircuit 𝔽 V) : P.size = Fintype.card P.Node := by
  simp [size, Node]

private theorem size_extract_le (H : PreCircuit 𝔽 V) (x : H.Node) :
    (extract H x).size ≤ H.size := by
  rw [size_eq_card, size_eq_card]
  exact Fintype.card_le_of_injective _ (iota_injective H x)

private theorem isomorphic_refl (P : PreCircuit 𝔽 V) : P.Isomorphic P :=
  ⟨id, ⟨Function.injective_id, fun l => ⟨l, rfl, rfl⟩,
    fun i => ⟨i, rfl, rfl, fun _ _ h => h⟩⟩, Function.surjective_id, rfl⟩

private theorem tree_eq_of_isomorphic {P Q : PreCircuit 𝔽 V} (h : P.Isomorphic Q) :
    tree P = tree Q := by
  obtain ⟨f, hf, -, hfo⟩ := h
  unfold tree
  rw [← hfo, treeAt_embed hf]

private theorem tree_eq_of_isJoin {op : GateLabel} {H F₁ F₂ : PreCircuit 𝔽 V}
    (h : H.IsJoin op F₁ F₂) : tree H = .node op (tree F₁) (tree F₂) := by
  obtain ⟨o, x, y, ho, hlab, hx, hy, ⟨f₁, hf₁, hf₁o, -⟩, ⟨f₂, hf₂, hf₂o, -⟩⟩ := h
  unfold tree
  rw [ho, treeAt_inr H o hx hy, ← hf₁o, ← hf₂o, treeAt_embed hf₁, treeAt_embed hf₂]
  simp [gateOp, hlab]

/-! ### One shared circuit for a list of trees -/

private def Tm.isLeaf : Tm 𝔽 V → Bool
  | .leaf _ => true
  | .node .. => false

private def postorder : Tm 𝔽 V → List (Tm 𝔽 V)
  | .leaf z => [.leaf z]
  | .node op a b => postorder a ++ postorder b ++ [.node op a b]

private theorem mem_postorder_self (t : Tm 𝔽 V) : t ∈ postorder t := by
  cases t <;> simp [postorder]

/-- In the list, the children of every tree occur before it. -/
private def ListWF (ℓ : List (Tm 𝔽 V)) : Prop :=
  ∀ (k : ℕ) (hk : k < ℓ.length) (op : GateLabel) (a b : Tm 𝔽 V), ℓ[k] = .node op a b →
    a ∈ ℓ.take k ∧ b ∈ ℓ.take k

private theorem listWF_append {ℓ₁ ℓ₂ : List (Tm 𝔽 V)} (h₁ : ListWF ℓ₁) (h₂ : ListWF ℓ₂) :
    ListWF (ℓ₁ ++ ℓ₂) := by
  intro k hk op a b h
  by_cases hk1 : k < ℓ₁.length
  · rw [List.getElem_append_left hk1] at h
    rw [List.take_append_of_le_length hk1.le]
    exact h₁ k hk1 op a b h
  · rw [List.getElem_append_right (by omega)] at h
    rw [List.length_append] at hk
    obtain ⟨ha, hb⟩ := h₂ (k - ℓ₁.length) (by omega) op a b h
    rw [List.take_append, List.mem_append, List.mem_append]
    exact ⟨.inr ha, .inr hb⟩

private theorem listWF_snoc {ℓ : List (Tm 𝔽 V)} (h : ListWF ℓ) (t : Tm 𝔽 V)
    (ht : ∀ op a b, t = .node op a b → a ∈ ℓ ∧ b ∈ ℓ) : ListWF (ℓ ++ [t]) := by
  intro k hk op a b hkt
  rw [List.length_append, List.length_singleton] at hk
  by_cases hk1 : k < ℓ.length
  · rw [List.getElem_append_left hk1] at hkt
    rw [List.take_append_of_le_length hk1.le]
    exact h k hk1 op a b hkt
  · have hkl : k = ℓ.length := by omega
    subst hkl
    rw [List.getElem_concat_length rfl] at hkt
    rw [List.take_left' rfl]
    exact ht op a b hkt

private theorem listWF_postorder (t : Tm 𝔽 V) : ListWF (postorder t) := by
  induction t with
  | leaf z =>
    intro k hk op a b h
    simp only [postorder, List.length_singleton] at hk
    have : k = 0 := by omega
    subst this
    simp [postorder] at h
  | node op a b iha ihb =>
    apply listWF_snoc (listWF_append iha ihb)
    intro op' a' b' h
    cases h
    exact ⟨List.mem_append_left _ (mem_postorder_self _),
      List.mem_append_right _ (mem_postorder_self _)⟩

private theorem listWF_flatMap (L : List (Tm 𝔽 V)) : ListWF (L.flatMap postorder) := by
  induction L with
  | nil =>
    intro k hk
    simp at hk
  | cons t L ih =>
    rw [List.flatMap_cons]
    exact listWF_append (listWF_postorder t) ih

private theorem listWF_closed {ℓ : List (Tm 𝔽 V)} (h : ListWF ℓ) {op : GateLabel}
    {a b : Tm 𝔽 V} (hm : Tm.node op a b ∈ ℓ) : a ∈ ℓ ∧ b ∈ ℓ := by
  obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.1 hm
  obtain ⟨ha, hb⟩ := h k hk op a b hkt
  exact ⟨List.mem_of_mem_take ha, List.mem_of_mem_take hb⟩

private theorem idxOf_lt_of_mem_take {α : Type*} [DecidableEq α] {ℓ : List α} {a : α} {k : ℕ}
    (h : a ∈ ℓ.take k) : ℓ.idxOf a < k := by
  have e := List.take_append_drop k ℓ
  rw [← e, List.idxOf_append]
  simp only [h, ↓reduceIte]
  exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem h) (List.length_take_le _ _)

section Build

variable [Zero 𝔽] [DecidableEq 𝔽] [DecidableEq V] (ℓ : List (Tm 𝔽 V)) (hℓ : 0 < ℓ.length)

private def operandFor (k : Fin ℓ.length) (a : Tm 𝔽 V) :
    ArithmeticOperand Empty (Fin ℓ.length) k.val :=
  if h : ℓ.idxOf a < k.val then
    if a.isLeaf then .input ⟨ℓ.idxOf a, lt_trans h k.isLt⟩ else .node ⟨ℓ.idxOf a, h⟩
  else .input k

private def buildGate (k : Fin ℓ.length) : ArithmeticGate Empty (Fin ℓ.length) k.val :=
  match ℓ[k] with
  | .leaf _ => .add (.input k) (.input k)
  | .node op a b => mkGate op (operandFor ℓ k a) (operandFor ℓ k b)

private def lbl : Tm 𝔽 V → LeafLabel 𝔽 V
  | .leaf z => z
  | .node .. => .const 0

/-- One pre-circuit with a leaf and a gate for each position of the list. -/
private abbrev build : PreCircuit 𝔽 V where
  leaves := ℓ.length
  label k := lbl ℓ[k]
  graph := { size := ℓ.length, gate := buildGate ℓ, output := fun _ => .input ⟨0, hℓ⟩ }

/-- The node of `build ℓ hℓ` representing `t ∈ ℓ` (which computes `t` when `ListWF ℓ` holds). -/
private def nu (t : Tm 𝔽 V) (ht : t ∈ ℓ) : (build ℓ hℓ).Node :=
  if t.isLeaf then .inl ⟨ℓ.idxOf t, List.idxOf_lt_length_of_mem ht⟩
  else .inr ⟨ℓ.idxOf t, List.idxOf_lt_length_of_mem ht⟩

private theorem build_labelled (k : Fin (build ℓ hℓ).graph.size) :
    gateLabel ((build ℓ hℓ).graph.gate k) ≠ none := by
  change gateLabel (buildGate ℓ k) ≠ none
  unfold buildGate
  split
  · simp [gateLabel]
  · rw [gateLabel_mkGate]
    simp

private theorem operandFor_refers (k : Fin ℓ.length) (a : Tm 𝔽 V) (ha : a ∈ ℓ)
    (h : ℓ.idxOf a < k.val) : (build ℓ hℓ).Refers (operandFor ℓ k a) (nu ℓ hℓ a ha) := by
  unfold operandFor nu
  simp only [h, ↓reduceDIte]
  by_cases hl : a.isLeaf <;> simp [hl, Refers]

private theorem build_gate_facts (hwf : ListWF ℓ) {op : GateLabel} {a b : Tm 𝔽 V}
    (ht : Tm.node op a b ∈ ℓ) (ha : a ∈ ℓ) (hb : b ∈ ℓ) :
    ∃ k, nu ℓ hℓ (.node op a b) ht = .inr k ∧ gateLabel ((build ℓ hℓ).graph.gate k) = some op ∧
      (build ℓ hℓ).Refers (gateOperand ((build ℓ hℓ).graph.gate k) .left) (nu ℓ hℓ a ha) ∧
      (build ℓ hℓ).Refers (gateOperand ((build ℓ hℓ).graph.gate k) .right) (nu ℓ hℓ b hb) := by
  let k : Fin ℓ.length := ⟨ℓ.idxOf (Tm.node op a b), List.idxOf_lt_length_of_mem ht⟩
  have hk : ℓ[k] = Tm.node op a b := List.getElem_idxOf _
  obtain ⟨ha', hb'⟩ := hwf k.val k.isLt op a b hk
  have hg : buildGate ℓ k = mkGate op (operandFor ℓ k a) (operandFor ℓ k b) := by
    unfold buildGate
    split
    · rename_i h
      rw [hk] at h
      cases h
    · rename_i op' a' b' h
      rw [hk] at h
      cases h
      rfl
  refine ⟨k, by simp [nu, Tm.isLeaf, k], ?_, ?_, ?_⟩
  · change gateLabel (buildGate ℓ k) = _
    rw [hg, gateLabel_mkGate]
  · change (build ℓ hℓ).Refers (gateOperand (buildGate ℓ k) .left) _
    rw [hg, (gateOperand_mkGate _ _ _).1]
    exact operandFor_refers ℓ hℓ k a ha (idxOf_lt_of_mem_take ha')
  · change (build ℓ hℓ).Refers (gateOperand (buildGate ℓ k) .right) _
    rw [hg, (gateOperand_mkGate _ _ _).2]
    exact operandFor_refers ℓ hℓ k b hb (idxOf_lt_of_mem_take hb')

private theorem build_leaf_facts {z : LeafLabel 𝔽 V} (ht : Tm.leaf z ∈ ℓ) :
    ∃ l, nu ℓ hℓ (.leaf z) ht = .inl l ∧ (build ℓ hℓ).label l = z := by
  refine ⟨⟨ℓ.idxOf (Tm.leaf z), List.idxOf_lt_length_of_mem ht⟩, by simp [nu, Tm.isLeaf], ?_⟩
  change lbl (ℓ[ℓ.idxOf (Tm.leaf z)]'(List.idxOf_lt_length_of_mem ht)) = z
  rw [List.getElem_idxOf]
  rfl

end Build

private def subtrees [DecidableEq 𝔽] [DecidableEq V] : Tm 𝔽 V → Finset (Tm 𝔽 V)
  | .leaf z => {.leaf z}
  | .node op a b => insert (.node op a b) (subtrees a ∪ subtrees b)

section Subtrees

variable [DecidableEq 𝔽] [DecidableEq V]

private theorem mem_subtrees_self (t : Tm 𝔽 V) : t ∈ subtrees t := by
  cases t <;> simp [subtrees]

private theorem subtrees_trans {t u : Tm 𝔽 V} (h : u ∈ subtrees t) : subtrees u ⊆ subtrees t := by
  induction t with
  | leaf z =>
    simp only [subtrees, Finset.mem_singleton] at h
    subst h
    exact le_rfl
  | node op a b iha ihb =>
    simp only [subtrees, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · exact (iha h).trans (fun x hx => by simp [subtrees, hx])
    · exact (ihb h).trans (fun x hx => by simp [subtrees, hx])

private theorem left_mem_subtrees (op : GateLabel) (a b : Tm 𝔽 V) :
    a ∈ subtrees (.node op a b) := by
  simp [subtrees, mem_subtrees_self]

private theorem right_mem_subtrees (op : GateLabel) (a b : Tm 𝔽 V) :
    b ∈ subtrees (.node op a b) := by
  simp [subtrees, mem_subtrees_self]

end Subtrees

section BuildSize

variable [Zero 𝔽] [DecidableEq 𝔽] [DecidableEq V] {ℓ : List (Tm 𝔽 V)} {hℓ : 0 < ℓ.length}

private theorem build_anc (hwf : ListWF ℓ) {t : Tm 𝔽 V} (ht : t ∈ ℓ) {v : (build ℓ hℓ).Node}
    (h : Relation.ReflTransGen (build ℓ hℓ).Edge v (nu ℓ hℓ t ht)) :
    ∃ u, ∃ hu : u ∈ ℓ, u ∈ subtrees t ∧ v = nu ℓ hℓ u hu := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨t, ht, mem_subtrees_self t, rfl⟩
  | head hvc _ ih =>
    obtain ⟨u, hu, hut, hc⟩ := ih
    subst hc
    obtain ⟨k, s, hk, hr⟩ := hvc
    cases u with
    | leaf z => simp [nu, Tm.isLeaf] at hk
    | node op a b =>
      obtain ⟨ha, hb⟩ := listWF_closed hwf hu
      obtain ⟨k', hk', -, hl, hr'⟩ := build_gate_facts ℓ hℓ hwf hu ha hb
      rw [hk'] at hk
      cases hk
      cases s
      · exact ⟨a, ha, subtrees_trans hut (left_mem_subtrees op a b),
          refers_unique _ hr hl⟩
      · exact ⟨b, hb, subtrees_trans hut (right_mem_subtrees op a b),
          refers_unique _ hr hr'⟩

private def psi : (build ℓ hℓ).Node → Tm 𝔽 V
  | .inl i => ℓ[i]
  | .inr k => ℓ[k]

private theorem psi_nu (t : Tm 𝔽 V) (ht : t ∈ ℓ) : psi (nu ℓ hℓ t ht) = t := by
  unfold nu
  split <;> simp [psi]

private theorem size_extract_build (hwf : ListWF ℓ) (t : Tm 𝔽 V) (ht : t ∈ ℓ) :
    (extract (build ℓ hℓ) (nu ℓ hℓ t ht)).size ≤ (subtrees t).card := by
  rw [size_eq_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun w => psi (iota _ _ w)) ?_ ?_
  · intro w _
    obtain ⟨u, hu, hut, hw⟩ := build_anc hwf ht (iota_reaches _ _ w)
    simp only [Finset.mem_coe]
    rw [hw, psi_nu]
    exact hut
  · intro w₁ _ w₂ _ h
    obtain ⟨u₁, hu₁, -, hw₁⟩ := build_anc hwf ht (iota_reaches _ _ w₁)
    obtain ⟨u₂, hu₂, -, hw₂⟩ := build_anc hwf ht (iota_reaches _ _ w₂)
    simp only [hw₁, hw₂, psi_nu] at h
    subst h
    exact iota_injective _ _ (hw₁.trans hw₂.symm)

end BuildSize

/-! ### Pruning trees to a finite set -/

section Prune

variable [Zero 𝔽] [DecidableEq 𝔽] [DecidableEq V] (S : Finset (Tm 𝔽 V))

/-- Keep the trees of `S`, read top-down, and cut every other subtree to the leaf `0`. -/
private def prune : Tm 𝔽 V → Tm 𝔽 V
  | .leaf z => if Tm.leaf z ∈ S then .leaf z else .leaf (.const 0)
  | .node op a b => if Tm.node op a b ∈ S then .node op (prune a) (prune b) else .leaf (.const 0)

private theorem prune_node {op : GateLabel} {a b : Tm 𝔽 V} (h : Tm.node op a b ∈ S) :
    prune S (.node op a b) = .node op (prune S a) (prune S b) := by
  simp [prune, h]

private theorem prune_leaf {z : LeafLabel 𝔽 V} (h : Tm.leaf z ∈ S ∨ z = .const 0) :
    prune S (.leaf z) = .leaf z := by
  rcases h with h | rfl
  · simp [prune, h]
  · simp [prune]

private theorem subtrees_prune (t : Tm 𝔽 V) :
    subtrees (prune S t) ⊆ insert (.leaf (.const 0)) (S.image (prune S)) := by
  induction t with
  | leaf z =>
    by_cases h : Tm.leaf z ∈ S
    · have e : prune S (.leaf z) = .leaf z := prune_leaf S (.inl h)
      rw [e]
      intro x hx
      simp only [subtrees, Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h, e⟩)
    · simp [prune, h, subtrees]
  | node op a b iha ihb =>
    by_cases h : Tm.node op a b ∈ S
    · rw [prune_node S h]
      intro x hx
      simp only [subtrees, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h, prune_node S h⟩)
      · exact iha hx
      · exact ihb hx
    · simp [prune, h, subtrees]

private theorem card_subtrees_prune (t : Tm 𝔽 V) :
    (subtrees (prune S t)).card ≤ S.card + 1 :=
  (Finset.card_le_card (subtrees_prune S t)).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))

/-- The list of trees behind the shared circuit for `S`. -/
private noncomputable def treeList : List (Tm 𝔽 V) :=
  (Tm.leaf (.const 0) :: S.toList.map (prune S)).flatMap postorder

private theorem treeList_pos : 0 < (treeList S).length := by
  simp [treeList, postorder]

private theorem treeList_wf : ListWF (treeList S) :=
  listWF_flatMap _

private theorem mem_treeList (t : Tm 𝔽 V) : prune S t ∈ treeList S := by
  unfold treeList
  rw [List.mem_flatMap]
  by_cases h : t ∈ S
  · exact ⟨prune S t, List.mem_cons_of_mem _ (List.mem_map_of_mem (Finset.mem_toList.2 h)),
      mem_postorder_self _⟩
  · refine ⟨.leaf (.const 0), List.mem_cons_self, ?_⟩
    cases t <;> simp [prune, h, postorder]

/-- The shared pre-circuit for `S`. -/
private noncomputable abbrev shared : PreCircuit 𝔽 V :=
  build (treeList S) (treeList_pos S)

/-- The circuit for the pruned tree of `t`: the subcircuit of the shared pre-circuit at its
node. -/
private noncomputable def cir (t : Tm 𝔽 V) : PreCircuit 𝔽 V :=
  extract (shared S) (nu (treeList S) (treeList_pos S) (prune S t) (mem_treeList S t))

private theorem isCircuit_cir (t : Tm 𝔽 V) : (cir S t).IsCircuit :=
  isCircuit_extract _ (build_labelled _ _) _

private theorem size_cir (t : Tm 𝔽 V) : (cir S t).size ≤ S.card + 1 :=
  (size_extract_build (treeList_wf S) _ _).trans (card_subtrees_prune S t)

private theorem isJoin_shared {u : Tm 𝔽 V} (hu : u ∈ treeList S) {op : GateLabel}
    {a b : Tm 𝔽 V} (h : u = .node op a b) (ha : a ∈ treeList S) (hb : b ∈ treeList S) :
    (extract (shared S) (nu _ (treeList_pos S) u hu)).IsJoin op
      (extract (shared S) (nu _ (treeList_pos S) a ha))
      (extract (shared S) (nu _ (treeList_pos S) b hb)) := by
  subst h
  obtain ⟨k, hk, hlab, hl, hr⟩ := build_gate_facts _ (treeList_pos S) (treeList_wf S) hu ha hb
  rw [hk]
  exact isJoin_extract _ k hlab hl hr

private theorem isJoin_cir {op : GateLabel} {a b : Tm 𝔽 V} (h : Tm.node op a b ∈ S) :
    (cir S (.node op a b)).IsJoin op (cir S a) (cir S b) :=
  isJoin_shared S _ (prune_node S h) _ _

private theorem isomorphic_cir_leaf {z : LeafLabel 𝔽 V} (h : prune S (.leaf z) = .leaf z) :
    (cir S (.leaf z)).Isomorphic (leaf z) := by
  unfold cir
  generalize mem_treeList S (.leaf z) = hm
  revert hm
  rw [h]
  intro hm
  obtain ⟨l, hl, hlab⟩ := build_leaf_facts _ (treeList_pos S) hm
  rw [hl]
  have := isomorphic_extract_leaf (shared S) l
  rwa [hlab] at this

end Prune

/-! ### Proofs built line by line -/

private theorem proofSize_le (P : List (Equation 𝔽 V)) (b : ℕ)
    (h : ∀ e ∈ P, e.1.size + e.2.size ≤ b) : proofSize P ≤ P.length * b := by
  induction P with
  | nil => simp [proofSize]
  | cons e P ih =>
    have h1 := h e List.mem_cons_self
    have h2 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [proofSize, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    rw [Nat.succ_mul]
    omega

section Proofs

variable [Semiring 𝔽]

/-- A $\mathbb P_c(\mathbb F)$ proof whose circuits all have size at most `B`. -/
private def Good (B : ℕ) (P : List (Equation 𝔽 V)) : Prop :=
  IsPcProof P ∧ ∀ e ∈ P, e.1.size ≤ B ∧ e.2.size ≤ B

/-- How a line follows from the lines before it. -/
private def Just (P : List (Equation 𝔽 V)) (e : Equation 𝔽 V) : Prop :=
  RingAxiom e ∨ CircuitAxiom e ∨ RuleStep P e

private theorem good_nil (B : ℕ) : Good B ([] : List (Equation 𝔽 V)) := by
  refine ⟨⟨fun e he => by simp at he, fun earlier later e h => ?_⟩, fun e he => by simp at he⟩
  exact absurd h (by simp)

private theorem append_singleton_eq {α : Type*} {P earlier later : List α} {e e' : α}
    (h : P ++ [e] = earlier ++ e' :: later) :
    (earlier = P ∧ e' = e ∧ later = []) ∨
      ∃ later', later = later' ++ [e] ∧ P = earlier ++ e' :: later' := by
  rcases List.eq_nil_or_concat later with rfl | ⟨later', x, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact .inl ⟨h1.symm, h2.symm, rfl⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact .inr ⟨later', by rw [List.concat_eq_append, h2], h1⟩

private theorem good_snoc {B : ℕ} {P : List (Equation 𝔽 V)} (hP : Good B P) {e : Equation 𝔽 V}
    (hc : e.1.IsCircuit ∧ e.2.IsCircuit) (hs : e.1.size ≤ B ∧ e.2.size ≤ B) (hj : Just P e) :
    Good B (P ++ [e]) := by
  refine ⟨⟨fun e' he' => ?_, fun earlier later e' h => ?_⟩, fun e' he' => ?_⟩
  · rcases List.mem_append.1 he' with h | h
    · exact hP.1.1 e' h
    · rw [List.mem_singleton.1 h]
      exact hc
  · rcases append_singleton_eq h with ⟨rfl, rfl, rfl⟩ | ⟨later', rfl, rfl⟩
    · exact hj
    · exact hP.1.2 earlier later' e' rfl
  · rcases List.mem_append.1 he' with h | h
    · exact hP.2 e' h
    · rw [List.mem_singleton.1 h]
      exact hs

/-- Appending at most `n` lines to `P` gives a proof, with circuits of size at most `B`, that
satisfies `goal`. -/
private def Reach (B n : ℕ) (P : List (Equation 𝔽 V)) (goal : List (Equation 𝔽 V) → Prop) :
    Prop :=
  ∃ Q : List (Equation 𝔽 V), Good B (P ++ Q) ∧ Q.length ≤ n ∧ goal (P ++ Q)

private theorem reach_done {B : ℕ} {P : List (Equation 𝔽 V)}
    {goal : List (Equation 𝔽 V) → Prop} (hP : Good B P) (h : goal P) : Reach B 0 P goal :=
  ⟨[], by simpa using hP, le_rfl, by simpa using h⟩

private theorem reach_line {B n : ℕ} {P : List (Equation 𝔽 V)}
    {goal : List (Equation 𝔽 V) → Prop} (hP : Good B P) (A C : PreCircuit 𝔽 V)
    (hA : A.IsCircuit) (hC : C.IsCircuit) (hsA : A.size ≤ B) (hsC : C.size ≤ B)
    (hj : Just P (A, C))
    (h : Good B (P ++ [(A, C)]) → Reach B n (P ++ [(A, C)]) goal) : Reach B (n + 1) P goal := by
  obtain ⟨Q, hQ, hl, hg⟩ := h (good_snoc hP ⟨hA, hC⟩ ⟨hsA, hsC⟩ hj)
  refine ⟨(A, C) :: Q, by simpa using hQ, by simp only [List.length_cons]; omega,
    by simpa using hg⟩

private theorem reach_bind {B n m : ℕ} {P : List (Equation 𝔽 V)}
    {g₁ g₂ : List (Equation 𝔽 V) → Prop} (h : Reach B n P g₁)
    (k : ∀ Q, Good B (P ++ Q) → g₁ (P ++ Q) → Reach B m (P ++ Q) g₂) :
    Reach B (n + m) P g₂ := by
  obtain ⟨Q, hQ, hl, hg⟩ := h
  obtain ⟨R, hR, hl', hg'⟩ := k Q hQ hg
  refine ⟨Q ++ R, by simpa using hR, by simp only [List.length_append]; omega,
    by simpa using hg'⟩

private theorem reach_mono {B n m : ℕ} {P : List (Equation 𝔽 V)}
    {goal : List (Equation 𝔽 V) → Prop} (h : Reach B n P goal) (hnm : n ≤ m) :
    Reach B m P goal := by
  obtain ⟨Q, hQ, hl, hg⟩ := h
  exact ⟨Q, hQ, hl.trans hnm, hg⟩

private theorem reach_list {B c : ℕ} {α : Type*} (L : List α)
    (Inv : List (Equation 𝔽 V) → Prop) (R : List (Equation 𝔽 V) → α → Prop)
    (hInv : ∀ P Q, Inv P → Inv (P ++ Q)) (hR : ∀ P Q a, R P a → R (P ++ Q) a)
    (step : ∀ (i : ℕ) (hi : i < L.length) (P : List (Equation 𝔽 V)), Good B P → Inv P →
      (∀ j (hj : j < i), R P (L[j]'(lt_trans hj hi))) → Reach B c P (fun P' => R P' L[i]))
    (P : List (Equation 𝔽 V)) (hP : Good B P) (hP' : Inv P) :
    Reach B (c * L.length) P (fun P' => Inv P' ∧ ∀ a ∈ L, R P' a) := by
  have key : ∀ n (hn : n ≤ L.length), Reach B (c * n) P
      (fun P' => Inv P' ∧ ∀ j (hj : j < n), R P' (L[j]'(lt_of_lt_of_le hj hn))) := by
    intro n
    induction n with
    | zero => exact fun _ => reach_mono (reach_done hP ⟨hP', fun j hj => absurd hj
        (Nat.not_lt_zero _)⟩) (Nat.zero_le _)
    | succ n ih =>
      intro hn
      refine reach_mono (reach_bind (ih (by omega)) fun Q hQ hg =>
        reach_bind (step n hn (P ++ Q) hQ hg.1 fun j hj => hg.2 j hj) fun Q' hQ' hg' =>
          reach_done hQ' ⟨hInv _ _ hg.1, fun j hj => ?_⟩) ?_
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hR _ _ _ (hg.2 j hj)
        · simpa using hg'
      · rw [Nat.mul_succ]
        omega
  refine reach_mono (reach_bind (key _ le_rfl) fun Q hQ hg => reach_done hQ ⟨hg.1, ?_⟩) (by omega)
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
  simpa using hg.2 j hj

private theorem just_symm {P : List (Equation 𝔽 V)} {A C : PreCircuit 𝔽 V} (h : (A, C) ∈ P) :
    Just P (C, A) :=
  .inr (.inr (.r1 h))

private theorem just_trans {P : List (Equation 𝔽 V)} {A C D : PreCircuit 𝔽 V} (h₁ : (A, C) ∈ P)
    (h₂ : (C, D) ∈ P) : Just P (A, D) :=
  .inr (.inr (.r2 h₁ h₂))

private theorem just_op {P : List (Equation 𝔽 V)} (o : GateLabel) {A A' C C' : PreCircuit 𝔽 V}
    (h₁ : (A, A') ∈ P) (h₂ : (C, C') ∈ P) : Just P (opC o A C, opC o A' C') := by
  cases o
  · exact .inr (.inr (.r3 h₁ h₂))
  · exact .inr (.inr (.r4 h₁ h₂))

private theorem just_join {P : List (Equation 𝔽 V)} {o : GateLabel} {H F₁ F₂ : PreCircuit 𝔽 V}
    (h : H.IsJoin o F₁ F₂) : Just P (H, opC o F₁ F₂) := by
  cases o
  · exact .inr (.inl (.c1 h))
  · exact .inr (.inl (.c2 h))

private theorem just_iso {P : List (Equation 𝔽 V)} {A C : PreCircuit 𝔽 V} (h : A.Isomorphic C) :
    Just P (A, C) :=
  .inl (.a1 h)

end Proofs

/-! ### Expressions over circuits -/

/-- A sum or product of circuits and leaves, as the axioms A2–A10 and rules R3, R4 write them. -/
private inductive Ex (𝔽 : Type u) (V : Type v)
  | atom (C : PreCircuit 𝔽 V)
  | lit (z : LeafLabel 𝔽 V)
  | op (o : GateLabel) (e₁ e₂ : Ex 𝔽 V)

private def Ex.circ (f : PreCircuit 𝔽 V → PreCircuit 𝔽 V) : Ex 𝔽 V → PreCircuit 𝔽 V
  | .atom C => f C
  | .lit z => leaf z
  | .op o e₁ e₂ => opC o (e₁.circ f) (e₂.circ f)

private def Ex.tm : Ex 𝔽 V → Tm 𝔽 V
  | .atom C => tree C
  | .lit z => .leaf z
  | .op o e₁ e₂ => .node o e₁.tm e₂.tm

private def Ex.nodes : Ex 𝔽 V → ℕ
  | .atom _ => 1
  | .lit _ => 1
  | .op _ e₁ e₂ => e₁.nodes + e₂.nodes + 1

private def Ex.IsAtom : Ex 𝔽 V → Prop
  | .atom _ => True
  | _ => False

private def Ex.Shallow1 : Ex 𝔽 V → Prop
  | .op _ e₁ e₂ => e₁.IsAtom ∧ e₂.IsAtom
  | _ => True

private def Ex.Shallow : Ex 𝔽 V → Prop
  | .op _ e₁ e₂ => e₁.Shallow1 ∧ e₂.Shallow1
  | _ => True

private theorem tree_circ_id (e : Ex 𝔽 V) : tree (e.circ id) = e.tm := by
  induction e with
  | atom C => rfl
  | lit z => rfl
  | op o e₁ e₂ ih₁ ih₂ => rw [Ex.circ, tree_opC, ih₁, ih₂, Ex.tm]

private theorem nodes_pos (e : Ex 𝔽 V) : 1 ≤ e.nodes := by
  cases e <;> simp only [Ex.nodes] <;> omega

private def kids [DecidableEq 𝔽] [DecidableEq V] : Tm 𝔽 V → Finset (Tm 𝔽 V)
  | .leaf _ => ∅
  | .node _ a b => {a, b}

/-- The trees of both sides of a line and their children. -/
private def lineTrees [DecidableEq 𝔽] [DecidableEq V] (e : Equation 𝔽 V) : Finset (Tm 𝔽 V) :=
  insert (tree e.1) (insert (tree e.2) (kids (tree e.1) ∪ kids (tree e.2)))

private theorem card_kids_le [DecidableEq 𝔽] [DecidableEq V] (t : Tm 𝔽 V) : (kids t).card ≤ 2 := by
  cases t with
  | leaf z => simp [kids]
  | node o a b => exact (Finset.card_insert_le _ _).trans (by simp)

private theorem card_lineTrees_le [DecidableEq 𝔽] [DecidableEq V] (e : Equation 𝔽 V) :
    (lineTrees e).card ≤ 6 := by
  unfold lineTrees
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right (Finset.card_insert_le _ _) 1 |>.trans ?_
  have := (Finset.card_union_le (kids (tree e.1)) (kids (tree e.2))).trans
    (Nat.add_le_add (card_kids_le _) (card_kids_le _))
  omega

section Link

variable [DecidableEq 𝔽] [DecidableEq V] (S : Finset (Tm 𝔽 V))

private def Ex.Ok [Zero 𝔽] : Ex 𝔽 V → Prop
  | .atom _ => True
  | .lit z => prune S (.leaf z) = .leaf z
  | .op o e₁ e₂ => Tm.node o e₁.tm e₂.tm ∈ S ∧ e₁.Ok ∧ e₂.Ok

private theorem ok_of_isAtom [Zero 𝔽] {e : Ex 𝔽 V} (h : e.IsAtom) : e.Ok S := by
  cases e with
  | atom C => trivial
  | lit z => exact h.elim
  | op o a b => exact h.elim

private theorem ok_of_shallow1 [Zero 𝔽] {e : Ex 𝔽 V} (hsh : e.Shallow1) (hm : e.tm ∈ S) :
    e.Ok S := by
  cases e with
  | atom C => trivial
  | lit z => exact prune_leaf S (.inl hm)
  | op o a b => exact ⟨hm, ok_of_isAtom S hsh.1, ok_of_isAtom S hsh.2⟩

private theorem ok_of_shallow [Zero 𝔽] {e : Ex 𝔽 V} (hsh : e.Shallow) (hm : e.tm ∈ S)
    (hk : kids e.tm ⊆ S) : e.Ok S := by
  cases e with
  | atom C => trivial
  | lit z => exact prune_leaf S (.inl hm)
  | op o e₁ e₂ =>
    exact ⟨hm, ok_of_shallow1 S hsh.1 (hk (by simp [kids, Ex.tm])),
      ok_of_shallow1 S hsh.2 (hk (by simp [kids, Ex.tm]))⟩

variable [Semiring 𝔽]

private theorem size_circ (e : Ex 𝔽 V) :
    (e.circ (fun C => cir S (tree C))).size ≤ e.nodes * (S.card + 2) := by
  induction e with
  | atom C =>
    have := size_cir S (tree C)
    simp only [Ex.circ, Ex.nodes]
    omega
  | lit z =>
    simp only [Ex.circ, Ex.nodes, size_leaf]
    omega
  | op o e₁ e₂ ih₁ ih₂ =>
    simp only [Ex.circ, Ex.nodes, size_opC, Nat.add_mul, Nat.one_mul]
    omega

private theorem isCircuit_circ (e : Ex 𝔽 V) : (e.circ (fun C => cir S (tree C))).IsCircuit := by
  induction e with
  | atom C => exact isCircuit_cir S _
  | lit z => exact isCircuit_leaf z
  | op o e₁ e₂ ih₁ ih₂ => exact isCircuit_opC _ _ o ih₁ ih₂

private theorem link {B : ℕ} (e : Ex 𝔽 V) (hok : e.Ok S) (hB : e.nodes * (S.card + 2) ≤ B)
    (P : List (Equation 𝔽 V)) (hP : Good B P) :
    Reach B (4 * e.nodes) P (fun P' => (cir S e.tm, e.circ (fun C => cir S (tree C))) ∈ P') := by
  induction e generalizing P with
  | atom C =>
    have hs : (cir S (tree C)).size ≤ B := by
      have := size_cir S (tree C)
      simp only [Ex.nodes] at hB
      omega
    refine reach_mono (reach_line hP _ _ (isCircuit_cir S _) (isCircuit_cir S _) hs hs
      (just_iso (isomorphic_refl _)) fun h => reach_done h ?_) (by simp [Ex.nodes])
    simp [Ex.tm, Ex.circ]
  | lit z =>
    have hs : (cir S (.leaf z)).size ≤ B := by
      have := size_cir S (.leaf z)
      simp only [Ex.nodes] at hB
      omega
    have hs1 : (leaf z : PreCircuit 𝔽 V).size ≤ B := by
      rw [size_leaf]
      simp only [Ex.nodes] at hB
      omega
    refine reach_mono (reach_line hP (cir S (.leaf z)) (leaf z) (isCircuit_cir S _)
      (isCircuit_leaf z) hs hs1 (just_iso (isomorphic_cir_leaf S hok)) fun h => reach_done h ?_)
      (by simp [Ex.nodes])
    simp [Ex.tm, Ex.circ]
  | op o e₁ e₂ ih₁ ih₂ =>
    obtain ⟨hmem, hok₁, hok₂⟩ := hok
    have hn₁ := nodes_pos e₁
    have hn₂ := nodes_pos e₂
    simp only [Ex.nodes, Nat.add_mul, Nat.one_mul] at hB
    have hp₁ : S.card + 2 ≤ e₁.nodes * (S.card + 2) := Nat.le_mul_of_pos_left _ hn₁
    have hp₂ : S.card + 2 ≤ e₂.nodes * (S.card + 2) := Nat.le_mul_of_pos_left _ hn₂
    have hc₁ := size_cir S e₁.tm
    have hc₂ := size_cir S e₂.tm
    have hc := size_cir S (Tm.node o e₁.tm e₂.tm)
    have hx₁ := size_circ S e₁
    have hx₂ := size_circ S e₂
    refine reach_mono (reach_bind (ih₁ hok₁ (by omega) P hP) fun Q₁ hQ₁ hg₁ =>
      reach_bind (m := 3) (ih₂ hok₂ (by omega) (P ++ Q₁) hQ₁) fun Q₂ hQ₂ hg₂ => ?_)
      (by simp only [Ex.nodes]; omega)
    have hg₁' := List.mem_append_left Q₂ hg₁
    refine reach_line hQ₂ (cir S (.node o e₁.tm e₂.tm)) (opC o (cir S e₁.tm) (cir S e₂.tm))
      (isCircuit_cir S _) (isCircuit_opC _ _ o (isCircuit_cir S _) (isCircuit_cir S _))
      (by omega) (by rw [size_opC]; omega) (just_join (isJoin_cir S hmem)) fun h₁ => ?_
    refine reach_line h₁ (opC o (cir S e₁.tm) (cir S e₂.tm))
      (opC o (e₁.circ fun C => cir S (tree C)) (e₂.circ fun C => cir S (tree C)))
      (isCircuit_opC _ _ o (isCircuit_cir S _) (isCircuit_cir S _))
      (isCircuit_opC _ _ o (isCircuit_circ S _) (isCircuit_circ S _))
      (by rw [size_opC]; omega) (by rw [size_opC]; omega)
      (just_op o (List.mem_append_left _ hg₁') (List.mem_append_left _ hg₂)) fun h₂ => ?_
    refine reach_line h₂ (cir S (.node o e₁.tm e₂.tm))
      (opC o (e₁.circ fun C => cir S (tree C)) (e₂.circ fun C => cir S (tree C)))
      (isCircuit_cir S _) (isCircuit_opC _ _ o (isCircuit_circ S _) (isCircuit_circ S _))
      (by omega) (by rw [size_opC]; omega)
      (just_trans (C := opC o (cir S e₁.tm) (cir S e₂.tm)) (by simp) (by simp)) fun h₃ => ?_
    exact reach_done h₃ (by simp [Ex.tm, Ex.circ])

private theorem gadget {B : ℕ} (hB : 7 * (S.card + 2) ≤ B) (e : Equation 𝔽 V) (eL eR : Ex 𝔽 V)
    (he : e = (eL.circ id, eR.circ id)) (hS : lineTrees e ⊆ S) (hshL : eL.Shallow)
    (hshR : eR.Shallow) (hnL : eL.nodes ≤ 7) (hnR : eR.nodes ≤ 7) (P : List (Equation 𝔽 V))
    (hP : Good B P)
    (hmid : ∀ P' : List (Equation 𝔽 V), (∀ x ∈ P, x ∈ P') →
      Just P' (eL.circ (fun C => cir S (tree C)), eR.circ (fun C => cir S (tree C)))) :
    Reach B 60 P (fun P' => (cir S (tree e.1), cir S (tree e.2)) ∈ P') := by
  subst he
  change Reach B 60 P (fun P' => (cir S (tree (eL.circ id)), cir S (tree (eR.circ id))) ∈ P')
  rw [tree_circ_id, tree_circ_id]
  have h1 : tree (eL.circ id) ∈ lineTrees (eL.circ id, eR.circ id) := by simp [lineTrees]
  have h2 : tree (eR.circ id) ∈ lineTrees (eL.circ id, eR.circ id) := by simp [lineTrees]
  have h3 : kids (tree (eL.circ id)) ⊆ lineTrees (eL.circ id, eR.circ id) :=
    fun x hx => by simp [lineTrees, hx]
  have h4 : kids (tree (eR.circ id)) ⊆ lineTrees (eL.circ id, eR.circ id) :=
    fun x hx => by simp [lineTrees, hx]
  rw [tree_circ_id] at h1 h3
  rw [tree_circ_id] at h2 h4
  have hokL := ok_of_shallow S hshL (hS h1) (h3.trans hS)
  have hokR := ok_of_shallow S hshR (hS h2) (h4.trans hS)
  have hBL : eL.nodes * (S.card + 2) ≤ B := (Nat.mul_le_mul_right _ hnL).trans hB
  have hBR : eR.nodes * (S.card + 2) ≤ B := (Nat.mul_le_mul_right _ hnR).trans hB
  have hxL := size_circ S eL
  have hxR := size_circ S eR
  have hcL := size_cir S eL.tm
  have hcR := size_cir S eR.tm
  refine reach_mono (reach_bind (link S eL hokL hBL P hP) fun Q₁ hQ₁ hg₁ =>
    reach_bind (m := 4) (link S eR hokR hBR (P ++ Q₁) hQ₁) fun Q₂ hQ₂ hg₂ => ?_) (by omega)
  have hg₁' := List.mem_append_left Q₂ hg₁
  refine reach_line hQ₂ (eL.circ (fun C => cir S (tree C))) (eR.circ (fun C => cir S (tree C)))
    (isCircuit_circ S _) (isCircuit_circ S _) (by omega) (by omega)
    (hmid _ fun x hx => by simp [hx]) fun h₁ => ?_
  refine reach_line h₁ (cir S eL.tm) (eR.circ (fun C => cir S (tree C)))
    (isCircuit_cir S _) (isCircuit_circ S _) (by omega) (by omega)
    (just_trans (List.mem_append_left _ hg₁') (by simp)) fun h₂ => ?_
  refine reach_line h₂ (eR.circ (fun C => cir S (tree C))) (cir S eR.tm)
    (isCircuit_circ S _) (isCircuit_cir S _) (by omega) (by omega)
    (just_symm (List.mem_append_left _ (List.mem_append_left _ hg₂))) fun h₃ => ?_
  refine reach_line h₃ (cir S eL.tm) (cir S eR.tm)
    (isCircuit_cir S _) (isCircuit_cir S _) (by omega) (by omega)
    (just_trans (C := eR.circ (fun C => cir S (tree C))) (by simp) (by simp)) fun h₄ => ?_
  exact reach_done h₄ (by simp)

private theorem refl_step {B : ℕ} (hB : 7 * (S.card + 2) ≤ B) (e : Equation 𝔽 V)
    (h : tree e.1 = tree e.2) (P : List (Equation 𝔽 V)) (hP : Good B P) :
    Reach B 60 P (fun P' => (cir S (tree e.1), cir S (tree e.2)) ∈ P') := by
  have hsz : (cir S (tree e.2)).size ≤ B := by
    have := size_cir S (tree e.2)
    omega
  rw [h]
  exact reach_mono (reach_line hP (cir S (tree e.2)) (cir S (tree e.2)) (isCircuit_cir S _)
    (isCircuit_cir S _) hsz hsz (just_iso (isomorphic_refl _)) fun h' => reach_done h' (by simp))
    (by omega)

private theorem ring_step {B : ℕ} (hB : 7 * (S.card + 2) ≤ B) (e : Equation 𝔽 V)
    (hS : lineTrees e ⊆ S) (hr : RingAxiom e) (P : List (Equation 𝔽 V)) (hP : Good B P) :
    Reach B 60 P (fun P' => (cir S (tree e.1), cir S (tree e.2)) ∈ P') := by
  let f : PreCircuit 𝔽 V → PreCircuit 𝔽 V := fun C => cir S (tree C)
  cases hr with
  | a1 h => exact refl_step S hB _ (tree_eq_of_isomorphic h) P hP
  | a2 F G =>
    exact gadget S hB (F + G, G + F) (.op .plus (.atom F) (.atom G))
      (.op .plus (.atom G) (.atom F)) rfl hS ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (by simp [Ex.nodes]) (by simp [Ex.nodes]) P hP fun _ _ => .inl (.a2 (f F) (f G))
  | a3 F G H =>
    exact gadget S hB (F + (G + H), F + G + H)
      (.op .plus (.atom F) (.op .plus (.atom G) (.atom H)))
      (.op .plus (.op .plus (.atom F) (.atom G)) (.atom H)) rfl hS
      ⟨trivial, trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ (by simp [Ex.nodes])
      (by simp [Ex.nodes]) P hP fun _ _ => .inl (.a3 (f F) (f G) (f H))
  | a4 F G =>
    exact gadget S hB (F * G, G * F) (.op .times (.atom F) (.atom G))
      (.op .times (.atom G) (.atom F)) rfl hS ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (by simp [Ex.nodes]) (by simp [Ex.nodes]) P hP fun _ _ => .inl (.a4 (f F) (f G))
  | a5 F G H =>
    exact gadget S hB (F * (G * H), F * G * H)
      (.op .times (.atom F) (.op .times (.atom G) (.atom H)))
      (.op .times (.op .times (.atom F) (.atom G)) (.atom H)) rfl hS
      ⟨trivial, trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩ (by simp [Ex.nodes])
      (by simp [Ex.nodes]) P hP fun _ _ => .inl (.a5 (f F) (f G) (f H))
  | a6 F G H =>
    exact gadget S hB (F * (G + H), F * G + F * H)
      (.op .times (.atom F) (.op .plus (.atom G) (.atom H)))
      (.op .plus (.op .times (.atom F) (.atom G)) (.op .times (.atom F) (.atom H))) rfl hS
      ⟨trivial, trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial, trivial⟩ (by simp [Ex.nodes])
      (by simp [Ex.nodes]) P hP fun _ _ => .inl (.a6 (f F) (f G) (f H))
  | a7 F =>
    exact gadget S hB (F + leaf (.const 0), F) (.op .plus (.atom F) (.lit (.const 0))) (.atom F)
      rfl hS ⟨trivial, trivial⟩ trivial (by simp [Ex.nodes]) (by simp [Ex.nodes]) P hP
      fun _ _ => .inl (.a7 (f F))
  | a8 F =>
    exact gadget S hB (F * leaf (.const 0), leaf (.const 0))
      (.op .times (.atom F) (.lit (.const 0))) (.lit (.const 0)) rfl hS ⟨trivial, trivial⟩ trivial
      (by simp [Ex.nodes]) (by simp [Ex.nodes]) P hP fun _ _ => .inl (.a8 (f F))
  | a9 F =>
    exact gadget S hB (F * leaf (.const 1), F) (.op .times (.atom F) (.lit (.const 1)))
      (.atom F) rfl hS ⟨trivial, trivial⟩ trivial (by simp [Ex.nodes]) (by simp [Ex.nodes]) P hP
      fun _ _ => .inl (.a9 (f F))
  | a10Add a b c h =>
    exact gadget S hB (leaf (.const a), leaf (.const b) + leaf (.const c)) (.lit (.const a))
      (.op .plus (.lit (.const b)) (.lit (.const c))) rfl hS trivial ⟨trivial, trivial⟩
      (by simp [Ex.nodes]) (by simp [Ex.nodes]) P hP fun _ _ => .inl (.a10Add a b c h)
  | a10Mul a b c h =>
    exact gadget S hB (leaf (.const a), leaf (.const b) * leaf (.const c)) (.lit (.const a))
      (.op .times (.lit (.const b)) (.lit (.const c))) rfl hS trivial ⟨trivial, trivial⟩
      (by simp [Ex.nodes]) (by simp [Ex.nodes]) P hP fun _ _ => .inl (.a10Mul a b c h)

private theorem circuit_step {B : ℕ} (hB : 7 * (S.card + 2) ≤ B) (e : Equation 𝔽 V)
    (hc : CircuitAxiom e) (P : List (Equation 𝔽 V)) (hP : Good B P) :
    Reach B 60 P (fun P' => (cir S (tree e.1), cir S (tree e.2)) ∈ P') := by
  refine refl_step S hB e ?_ P hP
  cases hc with
  | c1 h =>
    change tree _ = tree (opC .plus _ _)
    rw [tree_eq_of_isJoin h, tree_opC]
  | c2 h =>
    change tree _ = tree (opC .times _ _)
    rw [tree_eq_of_isJoin h, tree_opC]

private theorem rule_step {B : ℕ} (hB : 7 * (S.card + 2) ≤ B) (P₀ : List (Equation 𝔽 V))
    (e : Equation 𝔽 V) (hS : lineTrees e ⊆ S) (hr : RuleStep P₀ e) (P : List (Equation 𝔽 V))
    (hP : Good B P) (hprev : ∀ e' ∈ P₀, (cir S (tree e'.1), cir S (tree e'.2)) ∈ P) :
    Reach B 60 P (fun P' => (cir S (tree e.1), cir S (tree e.2)) ∈ P') := by
  have hsz : ∀ t, (cir S t).size ≤ B := fun t => by
    have := size_cir S t
    omega
  cases hr with
  | @r1 F G h =>
    exact reach_mono (reach_line hP (cir S (tree G)) (cir S (tree F)) (isCircuit_cir S _)
      (isCircuit_cir S _) (hsz _) (hsz _) (just_symm (hprev (F, G) h))
      fun h' => reach_done h' (by simp)) (by omega)
  | @r2 F G H h₁ h₂ =>
    exact reach_mono (reach_line hP (cir S (tree F)) (cir S (tree H)) (isCircuit_cir S _)
      (isCircuit_cir S _) (hsz _) (hsz _) (just_trans (hprev (F, G) h₁) (hprev (G, H) h₂))
      fun h' => reach_done h' (by simp)) (by omega)
  | @r3 F₁ G₁ F₂ G₂ h₁ h₂ =>
    have m₁ : (cir S (tree F₁), cir S (tree G₁)) ∈ P := hprev (F₁, G₁) h₁
    have m₂ : (cir S (tree F₂), cir S (tree G₂)) ∈ P := hprev (F₂, G₂) h₂
    exact gadget S hB (F₁ + F₂, G₁ + G₂) (.op .plus (.atom F₁) (.atom F₂))
      (.op .plus (.atom G₁) (.atom G₂)) rfl hS ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (by simp [Ex.nodes]) (by simp [Ex.nodes]) P hP
      fun _ hP' => just_op .plus (hP' _ m₁) (hP' _ m₂)
  | @r4 F₁ G₁ F₂ G₂ h₁ h₂ =>
    have m₁ : (cir S (tree F₁), cir S (tree G₁)) ∈ P := hprev (F₁, G₁) h₁
    have m₂ : (cir S (tree F₂), cir S (tree G₂)) ∈ P := hprev (F₂, G₂) h₂
    exact gadget S hB (F₁ * F₂, G₁ * G₂) (.op .times (.atom F₁) (.atom F₂))
      (.op .times (.atom G₁) (.atom G₂)) rfl hS ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (by simp [Ex.nodes]) (by simp [Ex.nodes]) P hP
      fun _ hP' => just_op .times (hP' _ m₁) (hP' _ m₂)

private theorem line_step {B : ℕ} (hB : 7 * (S.card + 2) ≤ B) (P₀ : List (Equation 𝔽 V))
    (e : Equation 𝔽 V) (hS : lineTrees e ⊆ S) (hj : Just P₀ e) (P : List (Equation 𝔽 V))
    (hP : Good B P) (hprev : ∀ e' ∈ P₀, (cir S (tree e'.1), cir S (tree e'.2)) ∈ P) :
    Reach B 60 P (fun P' => (cir S (tree e.1), cir S (tree e.2)) ∈ P') := by
  rcases hj with hr | hc | hr
  · exact ring_step S hB e hS hr P hP
  · exact circuit_step S hB e hc P hP
  · exact rule_step S hB P₀ e hS hr P hP hprev

end Link

/-! ### Normalizing a circuit to its shared form -/

section Normal

variable [DecidableEq 𝔽] [DecidableEq V] [Semiring 𝔽] (S : Finset (Tm 𝔽 V))

private theorem leaf_step {B s : ℕ} (H : PreCircuit 𝔽 V) (hH : H.IsCircuit) (hHs : H.size ≤ s)
    (hHS : ∀ u, treeAt H u ∈ S) (hB : 2 * s + 2 * S.card + 3 ≤ B) (l : Fin H.leaves)
    (P : List (Equation 𝔽 V)) (hP : Good B P) :
    Reach B 6 P (fun P' => (extract H (.inl l), cir S (treeAt H (.inl l))) ∈ P') := by
  have hx : (extract H (.inl l)).size ≤ B := by
    have := size_extract_le H (.inl l)
    omega
  have hc : (cir S (treeAt H (.inl l))).size ≤ B := by
    have := size_cir S (treeAt H (.inl l))
    omega
  have hl : (leaf (H.label l)).size ≤ B := by
    rw [size_leaf]
    omega
  have hiso : (cir S (treeAt H (.inl l))).Isomorphic (leaf (H.label l)) :=
    isomorphic_cir_leaf S (prune_leaf S (.inl (hHS (.inl l))))
  refine reach_mono (n := 4) ?_ (by omega)
  refine reach_line hP (extract H (.inl l)) (leaf (H.label l))
    (isCircuit_extract H hH.1 _) (isCircuit_leaf _) hx hl
    (just_iso (isomorphic_extract_leaf H l)) fun h₁ => ?_
  refine reach_line h₁ (cir S (treeAt H (.inl l))) (leaf (H.label l)) (isCircuit_cir S _)
    (isCircuit_leaf _) hc hl (just_iso hiso) fun h₂ => ?_
  refine reach_line h₂ (leaf (H.label l)) (cir S (treeAt H (.inl l))) (isCircuit_leaf _)
    (isCircuit_cir S _) hl hc (just_symm (by simp)) fun h₃ => ?_
  refine reach_line h₃ (extract H (.inl l)) (cir S (treeAt H (.inl l)))
    (isCircuit_extract H hH.1 _) (isCircuit_cir S _) hx hc
    (just_trans (C := leaf (H.label l)) (by simp) (by simp)) fun h₄ => ?_
  exact reach_done h₄ (by simp)

private theorem gate_step {B s : ℕ} (H : PreCircuit 𝔽 V) (hH : H.IsCircuit) (hHs : H.size ≤ s)
    (hHS : ∀ u, treeAt H u ∈ S) (hB : 2 * s + 2 * S.card + 3 ≤ B) (g : Fin H.graph.size)
    (P : List (Equation 𝔽 V)) (hP : Good B P)
    (hprev : ∀ u : H.Node, nodeRank u < nodeRank (Sum.inr g : H.Node) →
      (extract H u, cir S (treeAt H u)) ∈ P) :
    Reach B 6 P (fun P' => (extract H (.inr g), cir S (treeAt H (.inr g))) ∈ P') := by
  obtain ⟨x, hx⟩ := exists_refers H g.isLt.le (gateOperand (H.graph.gate g) .left)
  obtain ⟨y, hy⟩ := exists_refers H g.isLt.le (gateOperand (H.graph.gate g) .right)
  obtain ⟨op, hop⟩ := Option.ne_none_iff_exists'.1 (hH.1 g)
  have ht : treeAt H (.inr g) = .node op (treeAt H x) (treeAt H y) := by
    rw [treeAt_inr H g hx hy]
    simp [gateOp, hop]
  have hmx := hprev x (by have := refers_rank H hx; change _ < g.val + 1; omega)
  have hmy := hprev y (by have := refers_rank H hy; change _ < g.val + 1; omega)
  have hmem : Tm.node op (treeAt H x) (treeAt H y) ∈ S := ht ▸ hHS (.inr g)
  rw [ht]
  have hsx := size_extract_le H x
  have hsy := size_extract_le H y
  have hsg := size_extract_le H (.inr g)
  have hcx := size_cir S (treeAt H x)
  have hcy := size_cir S (treeAt H y)
  have hcg := size_cir S (.node op (treeAt H x) (treeAt H y))
  have cx := isCircuit_extract H hH.1 x
  have cy := isCircuit_extract H hH.1 y
  have cg := isCircuit_extract H hH.1 (.inr g)
  have dx := isCircuit_cir S (treeAt H x)
  have dy := isCircuit_cir S (treeAt H y)
  have dg := isCircuit_cir S (.node op (treeAt H x) (treeAt H y))
  refine reach_line hP (extract H (.inr g)) (opC op (extract H x) (extract H y))
    cg (isCircuit_opC _ _ op cx cy) (by omega) (by rw [size_opC]; omega)
    (just_join (isJoin_extract H g hop hx hy)) fun h₁ => ?_
  refine reach_line h₁ (opC op (extract H x) (extract H y))
    (opC op (cir S (treeAt H x)) (cir S (treeAt H y))) (isCircuit_opC _ _ op cx cy)
    (isCircuit_opC _ _ op dx dy) (by rw [size_opC]; omega) (by rw [size_opC]; omega)
    (just_op op (List.mem_append_left _ hmx) (List.mem_append_left _ hmy)) fun h₂ => ?_
  refine reach_line h₂ (cir S (.node op (treeAt H x) (treeAt H y)))
    (opC op (cir S (treeAt H x)) (cir S (treeAt H y))) dg (isCircuit_opC _ _ op dx dy)
    (by omega) (by rw [size_opC]; omega) (just_join (isJoin_cir S hmem)) fun h₃ => ?_
  refine reach_line h₃ (opC op (cir S (treeAt H x)) (cir S (treeAt H y)))
    (cir S (.node op (treeAt H x) (treeAt H y))) (isCircuit_opC _ _ op dx dy) dg
    (by rw [size_opC]; omega) (by omega) (just_symm (by simp)) fun h₄ => ?_
  refine reach_line h₄ (extract H (.inr g)) (opC op (cir S (treeAt H x)) (cir S (treeAt H y)))
    cg (isCircuit_opC _ _ op dx dy) (by omega) (by rw [size_opC]; omega)
    (just_trans (C := opC op (extract H x) (extract H y)) (by simp) (by simp)) fun h₅ => ?_
  refine reach_line h₅ (extract H (.inr g)) (cir S (.node op (treeAt H x) (treeAt H y)))
    cg dg (by omega) (by omega)
    (just_trans (C := opC op (cir S (treeAt H x)) (cir S (treeAt H y))) (by simp) (by simp))
    fun h₆ => ?_
  exact reach_done h₆ (by simp)

private theorem normalize {B s : ℕ} (H : PreCircuit 𝔽 V) (hH : H.IsCircuit) (hHs : H.size ≤ s)
    (hHS : ∀ u, treeAt H u ∈ S) (hB : 2 * s + 2 * S.card + 3 ≤ B) (P : List (Equation 𝔽 V))
    (hP : Good B P) : Reach B (6 * H.size + 3) P (fun P' => (H, cir S (tree H)) ∈ P') := by
  have h1 := reach_list (B := B) (c := 6) (List.finRange H.leaves) (fun _ => True)
    (fun P' l => (extract H (.inl l), cir S (treeAt H (.inl l))) ∈ P')
    (fun _ _ _ => trivial) (fun _ _ _ h => List.mem_append_left _ h)
    (fun i _ P hP _ _ => leaf_step S H hH hHs hHS hB _ P hP) P hP trivial
  refine reach_mono (reach_bind (m := 6 * H.graph.size + 3) h1 fun Q₁ hQ₁ hg₁ => ?_)
    (by simp only [size, List.length_finRange]; omega)
  have h2 := reach_list (B := B) (c := 6) (List.finRange H.graph.size)
    (fun P' => ∀ l, (extract H (.inl l), cir S (treeAt H (.inl l))) ∈ P')
    (fun P' g => (extract H (.inr g), cir S (treeAt H (.inr g))) ∈ P')
    (fun _ _ h l => List.mem_append_left _ (h l)) (fun _ _ _ h => List.mem_append_left _ h)
    (fun i hi P hP hInv hprev => gate_step S H hH hHs hHS hB _ P hP fun u hu => by
      rcases u with l | g'
      · exact hInv l
      · have hg' : g'.val < i := by
          simp only [nodeRank, List.getElem_finRange] at hu
          change g'.val + 1 < i + 1 at hu
          omega
        simpa using hprev g'.val hg')
    (P ++ Q₁) hQ₁ fun l => hg₁.2 l (List.mem_finRange l)
  refine reach_mono (reach_bind (m := 3) h2 fun Q₂ hQ₂ hg₂ => ?_)
    (by simp only [List.length_finRange]; omega)
  have hout : (extract H H.outputNode, cir S (treeAt H H.outputNode)) ∈ P ++ Q₁ ++ Q₂ := by
    rcases hu : H.outputNode with l | g
    · exact hg₂.1 l
    · exact hg₂.2 g (List.mem_finRange g)
  have hsH := size_extract_le H H.outputNode
  have hcH := size_cir S (treeAt H H.outputNode)
  have hcT := size_cir S (tree H)
  have cE := isCircuit_extract H hH.1 H.outputNode
  refine reach_line hQ₂ (extract H H.outputNode) H cE hH (by omega) (by omega)
    (just_iso (isomorphic_extract_output hH)) fun h₁ => ?_
  refine reach_line h₁ H (extract H H.outputNode) hH cE (by omega) (by omega)
    (just_symm (by simp)) fun h₂ => ?_
  refine reach_line h₂ H (cir S (tree H)) hH (isCircuit_cir S _) (by omega) (by omega)
    (just_trans (C := extract H H.outputNode) (by simp) (List.mem_append_left _
      (List.mem_append_left _ hout))) fun h₃ => ?_
  exact reach_done h₃ (by simp)

end Normal

/-! ### The bound -/

private theorem main_bound [Field 𝔽] (s : ℕ) (F G : PreCircuit 𝔽 V) (hF : F.IsCircuit)
    (hG : G.IsCircuit) (hFs : F.size ≤ s) (hGs : G.size ≤ s) (π : List (Equation 𝔽 V))
    (hπ : IsPcProofOf π F G) :
    ∃ π' : List (Equation 𝔽 V), IsPcProofOf π' F G ∧
      proofSize π' ≤ 6144 * (s + π.length + 1) ^ 2 := by
  classical
  set S : Finset (Tm 𝔽 V) := π.toFinset.biUnion lineTrees ∪ Finset.univ.image (treeAt F) ∪
    Finset.univ.image (treeAt G) with hSdef
  have hSc : S.card ≤ 6 * π.length + 2 * s := by
    have h1 : (π.toFinset.biUnion lineTrees).card ≤ π.length * 6 :=
      (Finset.card_biUnion_le_card_mul _ _ 6 fun e _ => card_lineTrees_le e).trans
        (Nat.mul_le_mul_right _ (List.toFinset_card_le _))
    have h2 : (Finset.univ.image (treeAt F)).card ≤ s :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, ← size_eq_card]; exact hFs)
    have h3 : (Finset.univ.image (treeAt G)).card ≤ s :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, ← size_eq_card]; exact hGs)
    have := Finset.card_union_le (π.toFinset.biUnion lineTrees ∪ Finset.univ.image (treeAt F))
      (Finset.univ.image (treeAt G))
    have := Finset.card_union_le (π.toFinset.biUnion lineTrees) (Finset.univ.image (treeAt F))
    rw [hSdef]
    omega
  have hFS : ∀ u, treeAt F u ∈ S := fun u => by simp [hSdef]
  have hGS : ∀ u, treeAt G u ∈ S := fun u => by simp [hSdef]
  have hLS : ∀ e ∈ π, lineTrees e ⊆ S := fun e he x hx => by
    simp only [hSdef, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact .inl (.inl ⟨e, he, hx⟩)
  set B := 8 * (S.card + s + 2) with hBdef
  have hB7 : 7 * (S.card + 2) ≤ B := by omega
  have hB2 : 2 * s + 2 * S.card + 3 ≤ B := by omega
  have hFG : (F, G) ∈ π := List.mem_of_getLast? hπ.2
  have hR : Reach B ((6 * F.size + 3) + ((6 * G.size + 3) + (60 * π.length + 3))) []
      (fun P' => P'.getLast? = some (F, G)) := by
    refine reach_bind (normalize S F hF hFs hFS hB2 [] (good_nil B)) fun Q₁ hQ₁ hg₁ => ?_
    refine reach_bind (normalize S G hG hGs hGS hB2 _ hQ₁) fun Q₂ hQ₂ hg₂ => ?_
    have h3 := reach_list (B := B) (c := 60) π (fun _ => True)
      (fun P' e => (cir S (tree e.1), cir S (tree e.2)) ∈ P') (fun _ _ _ => trivial)
      (fun _ _ _ h => List.mem_append_left _ h)
      (fun i hi P hP _ hprev => by
        have hj : Just (π.take i) π[i] := by
          refine hπ.1.2 (π.take i) (π.drop (i + 1)) π[i] ?_
          rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
        refine line_step S hB7 (π.take i) π[i] (hLS _ (List.getElem_mem hi)) hj P hP ?_
        intro e' he'
        obtain ⟨j, hj', rfl⟩ := List.mem_take_iff_getElem.1 he'
        exact hprev j (by omega))
      _ hQ₂ trivial
    refine reach_bind (m := 3) h3 fun Q₃ hQ₃ hg₃ => ?_
    have hm₃ := hg₃.2 (F, G) hFG
    have hm₁ : (F, cir S (tree F)) ∈ [] ++ Q₁ ++ Q₂ ++ Q₃ :=
      List.mem_append_left _ (List.mem_append_left _ hg₁)
    have hm₂ : (G, cir S (tree G)) ∈ [] ++ Q₁ ++ Q₂ ++ Q₃ := List.mem_append_left _ hg₂
    have hsF := size_cir S (tree F)
    have hsG := size_cir S (tree G)
    refine reach_line hQ₃ F (cir S (tree G)) hF (isCircuit_cir S _) (by omega) (by omega)
      (just_trans hm₁ hm₃) fun h₁ => ?_
    refine reach_line h₁ (cir S (tree G)) G (isCircuit_cir S _) hG (by omega) (by omega)
      (just_symm (List.mem_append_left _ hm₂)) fun h₂ => ?_
    refine reach_line h₂ F G hF hG (by omega) (by omega)
      (just_trans (C := cir S (tree G)) (by simp) (by simp)) fun h₃ => ?_
    exact reach_done h₃ (by simp)
  obtain ⟨Q, hQ, hl, hg⟩ := hR
  rw [List.nil_append] at hQ hg
  refine ⟨Q, ⟨hQ.1, hg⟩, ?_⟩
  have hsize : proofSize Q ≤ Q.length * (2 * B) :=
    proofSize_le Q _ fun e he => by
      have := hQ.2 e he
      omega
  calc proofSize Q ≤ Q.length * (2 * B) := hsize
    _ ≤ (60 * (s + π.length + 1)) * (96 * (s + π.length + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = 5760 * (s + π.length + 1) ^ 2 := by ring
    _ ≤ 6144 * (s + π.length + 1) ^ 2 := Nat.mul_le_mul_right _ (by norm_num)

end Helpers

/-! ### The theorem -/

/-- **Size of $\mathbb P_c(\mathbb F)$ proofs in terms of their lines.** For every field
$\mathbb F$ and every type $V$ of variables there is a polynomial $q$ in two variables with
natural-number coefficients such that, for every $s \in \mathbb N$ and all circuits $F, G$ of
size at most $s$, every $\mathbb P_c(\mathbb F)$ proof of $F = G$ with $k$ lines yields a
$\mathbb P_c(\mathbb F)$ proof of $F = G$ of size at most $q(s, k)$.

Source: Pavel Hrubeš and Iddo Tzameret, "Short Proofs for the Determinant Identities",
*SIAM Journal on Computing*, 2015 (conference version STOC 2012),
https://doi.org/10.1137/130917788; numbering as in arXiv:1112.6265v2 (Section 1.1,
Proposition 2(ii), p. 7), including its hypotheses that $F$ and $G$ are circuits. The source
does not prove it. Reading its size bounds as upper bounds, by a polynomial with natural-number
coefficients for each field and type of variables, is derived here. -/
public theorem exists_poly_pc_proofSize_le (𝔽 : Type u) [Field 𝔽] (V : Type v) :
    ∃ q : MvPolynomial (Fin 2) ℕ, ∀ (s : ℕ) (F G : PreCircuit 𝔽 V) (_hF : F.IsCircuit)
      (_hG : G.IsCircuit), F.size ≤ s → G.size ≤ s →
      ∀ π : List (Equation 𝔽 V), IsPcProofOf π F G →
        ∃ π' : List (Equation 𝔽 V), IsPcProofOf π' F G ∧
          proofSize π' ≤ MvPolynomial.eval ![s, numLines π] q := by
  refine ⟨MvPolynomial.C 6144 * (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) ^ 2, ?_⟩
  intro s F G hF hG hFs hGs π hπ
  obtain ⟨π', hπ', h⟩ := main_bound s F G hF hG hFs hGs π hπ
  refine ⟨π', hπ', h.trans (le_of_eq ?_)⟩
  simp [numLines]

end Cslib.Logic.ArithmeticProofSystems
