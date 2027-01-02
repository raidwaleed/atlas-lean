/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Combinatorics.Graph.ArcNetwork
public import PhyslibExt.Circuits.NetworkStorageBalance
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linear modified nodal analysis stamping

## i. Overview

Modified nodal analysis (MNA) assembles a lumped circuit into nodal
equations by stamping each branch class into blocks of a shared
incidence matrix. This module formalizes that assembly for finite
resistor, inductor, capacitor and independent voltage-source
networks on the branch-partition carrier: branches indexed by
`Fin nB` are partitioned exactly once into the four classes, branch
voltages are `Bᵀ *ᵥ v` for node potentials `v`, and branch currents
satisfy `B *ᵥ i = j` for an independently supplied nodal injection
`j`. The electrical incidence `B` is tail-positive, the negation
of the head-positive arc incidence matrix. Restricting the columns
of `B` to each class gives the capacitor, resistor, inductor and
voltage-source blocks. The stamped system couples the assembled
nodal equation `Cn *ᵥ deriv v t + G *ᵥ v t + Bl *ᵥ iL t + Bv *ᵥ iV t = j t`,
with `Cn = Bc * diagonal C * Bcᵀ` and `G = Br * diagonal (1/R) * Brᵀ`,
to the inductor equation `diagonal L *ᵥ deriv iL t - Blᵀ *ᵥ v t = 0`
and the source constraint `Bvᵀ *ᵥ v t = e`. Every resistor,
capacitor and inductor value is strictly positive on its class;
a zero-resistance branch and a prescribed-current branch are
outside the model, and a prescribed current enters only through
`j`. The ground node carries zero potential and its row is
retained. No existence or solver claim is made: an inconsistent
set of voltage sources stays inconsistent after stamping.

The equivalence between the stamped system and the branch
equations assumes differentiability of the node potentials and
of the restricted inductor current. The branch inductor law
reads the scalar derivative of each inductor current, while the
stamped equation reads the derivative of the restricted current
as one function into the branch subtype; differentiability is
what makes the two readings agree componentwise. Proofs split
nodal sums over the four disjoint branch classes, rewrite block
actions through incidence transposes, and push `deriv` through
the finite incidence combinations under those hypotheses. The
backward direction builds branch currents class by class from
the stamped data and recovers the nodal balance from the column
partition.

## ii. Key results

- `physicalIncidence_eq_neg_incidenceMatrix`: the tail-positive
  incidence is the negation of the arc incidence matrix.
- `physicalIncidence_mulVec_apply`: at a node, tail-positive
  incidence applied to branch currents is outgoing minus
  incoming current.
- `incidence_mulVec_eq_sum_restricted`: nodal current balance
  splits over the four branch classes.
- `satisfiesStampedEquations_of_satisfiesBranchEquations`:
  branch equations give the stamped equations for the restricted
  inductor and voltage-source currents.
- `exists_satisfiesBranchEquations_of_satisfiesStampedEquations`:
  stamped equations come from branch equations with the given
  restricted currents.
- `stampedEquations_iff_exists_satisfiesBranchEquations`:
  the stamped system holds exactly when branch quantities
  satisfying the branch equations exist with those restricted
  currents.
- `not_exists_satisfiesBranchEquations_of_parallel_sourceValues_ne`:
  parallel voltage sources with equal incidence columns and
  different values have no branch solution.
- `not_satisfiesStampingHypotheses_of_resistance_eq_zero`:
  a zero-resistance branch does not satisfy the stamping
  hypotheses.
- `nodalCapacitance_singleCapacitor`: a single capacitor branch
  with unit incidence stamps to nodal capacitance `3` at value `3`.

## iii. Table of contents

- A. Incidence sign adapter and column restrictions
- B. Hypotheses and the two systems
- C. Column-partition conversion
- D. Stamping equivalence and validation

## iv. References

- C. W. Ho, A. E. Ruehli, and P. A. Brennan, The modified nodal
  approach to network analysis, *IEEE Transactions on Circuits
  and Systems* 22(6), 1975, pp. 504-509: the stamped nodal
  formulation with voltage-source currents as unknowns.
- J. W. Nilsson and S. A. Riedel, *Electric Circuits*, eleventh
  edition, Pearson, 2019: branch constitutive laws, incidence
  and nodal current balance.

## A. Incidence sign adapter and column restrictions
-/

@[expose] public section

namespace PhyslibExt.Circuits.LinearMNAStamping

open Matrix PhyslibExt.Circuits.NetworkStorageBalance
  MathlibExt.Combinatorics.Graph.ArcNetwork

/-! ### A. Incidence sign adapter and column restrictions -/

/-- The tail-positive electrical incidence matrix: the negation of
the head-positive arc incidence matrix. -/
def physicalIncidence {nN nB : ℕ} (tail head : Fin nB → Fin nN) :
    Matrix (Fin nN) (Fin nB) ℝ :=
  -incidenceMatrix tail head

/-- The capacitor columns of an incidence matrix. -/
def capacitorIncidence {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Cset : Finset (Fin nB)) : Matrix (Fin nN) ↥Cset ℝ :=
  fun v e => B v (e : Fin nB)

/-- The resistor columns of an incidence matrix. -/
def resistorIncidence {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset : Finset (Fin nB)) : Matrix (Fin nN) ↥Rset ℝ :=
  fun v e => B v (e : Fin nB)

/-- The inductor columns of an incidence matrix. -/
def inductorIncidence {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Lset : Finset (Fin nB)) : Matrix (Fin nN) ↥Lset ℝ :=
  fun v e => B v (e : Fin nB)

/-- The voltage-source columns of an incidence matrix. -/
def voltageSourceIncidence {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Sset : Finset (Fin nB)) : Matrix (Fin nN) ↥Sset ℝ :=
  fun v e => B v (e : Fin nB)

/-- A branch vector restricted to one branch class. -/
def restrictVector {nB : ℕ} (s : Finset (Fin nB)) (u : Fin nB → ℝ) : ↥s → ℝ :=
  fun e => u (e : Fin nB)

/-- The nodal capacitance matrix `Bc * diagonal C * Bcᵀ`. -/
def nodalCapacitance {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Cset : Finset (Fin nB)) (Cval : Fin nB → ℝ) : Matrix (Fin nN) (Fin nN) ℝ :=
  capacitorIncidence B Cset *
    Matrix.diagonal (fun e : ↥Cset => Cval (e : Fin nB)) *
    (capacitorIncidence B Cset)ᵀ

/-- The nodal conductance matrix `Br * diagonal (1 / R) * Brᵀ`. With `0⁻¹ = 0` a branch with
zero resistance contributes conductance `0`; the intended domain is positive resistances. -/
noncomputable def nodalConductance {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset : Finset (Fin nB)) (Rval : Fin nB → ℝ) : Matrix (Fin nN) (Fin nN) ℝ :=
  resistorIncidence B Rset *
    Matrix.diagonal (fun e : ↥Rset => (Rval (e : Fin nB))⁻¹) *
    (resistorIncidence B Rset)ᵀ

/-- The diagonal inductance matrix on the inductor branches. -/
def inductanceDiagonal {nB : ℕ} (Lset : Finset (Fin nB)) (Lval : Fin nB → ℝ) :
    Matrix ↥Lset ↥Lset ℝ :=
  Matrix.diagonal (fun e : ↥Lset => Lval (e : Fin nB))

/-! ### B. Hypotheses and the two systems -/

/-- The stamping hypotheses on the carrier: the classes partition
the branches exactly once and every resistor, capacitor and
inductor value is strictly positive on its class. Source branches
carry the voltage-source law in the branch equations below; no
prescribed-current branch law appears anywhere. -/
def satisfiesStampingHypotheses {nB : ℕ} (Rset Lset Cset Sset : Finset (Fin nB))
    (Rval Lval Cval : Fin nB → ℝ) : Prop :=
  IsBranchPartition nB Rset Lset Cset Sset ∧
    (∀ e : Fin nB, e ∈ Rset → 0 < Rval e) ∧
    (∀ e : Fin nB, e ∈ Cset → 0 < Cval e) ∧
    (∀ e : Fin nB, e ∈ Lset → 0 < Lval e)

/-- The carrier branch equations: zero potential at the ground
node, branch voltages from node potentials, nodal current balance
against the supplied injection, and the resistor, capacitor,
inductor and independent voltage-source element laws (`deriv` is `0`
where the function is not differentiable). -/
def satisfiesBranchEquations {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset Lset Cset Sset : Finset (Fin nB)) (Rval Lval Cval sourceVal : Fin nB → ℝ)
    (ground : Fin nN) (j : ℝ → Fin nN → ℝ)
    (v : ℝ → Fin nN → ℝ) (vb iB : ℝ → Fin nB → ℝ) : Prop :=
  (∀ t : ℝ, v t ground = 0) ∧
    (∀ t : ℝ, vb t = Bᵀ *ᵥ v t) ∧
    (∀ t : ℝ, B *ᵥ iB t = j t) ∧
    (∀ (t : ℝ) (e : Fin nB), e ∈ Rset → vb t e = Rval e * iB t e) ∧
    (∀ (t : ℝ) (e : Fin nB), e ∈ Cset →
      iB t e = Cval e * deriv (fun s => vb s e) t) ∧
    (∀ (t : ℝ) (e : Fin nB), e ∈ Lset →
      vb t e = Lval e * deriv (fun s => iB s e) t) ∧
    (∀ (t : ℝ) (e : Fin nB), e ∈ Sset → vb t e = sourceVal e)

/-- The stamped equations: zero potential at the ground node, the
assembled nodal equation with capacitor, resistor, inductor and
voltage-source blocks, the inductor voltage equation, and the
voltage-source constraint on node potentials (`deriv` is `0` where the
function is not differentiable). -/
def satisfiesStampedEquations {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset Lset Cset Sset : Finset (Fin nB)) (Rval Lval Cval sourceVal : Fin nB → ℝ)
    (ground : Fin nN) (j : ℝ → Fin nN → ℝ)
    (v : ℝ → Fin nN → ℝ) (iL : ℝ → ↥Lset → ℝ) (iV : ℝ → ↥Sset → ℝ) : Prop :=
  (∀ t : ℝ, v t ground = 0) ∧
    (∀ t : ℝ, nodalCapacitance B Cset Cval *ᵥ deriv v t +
        nodalConductance B Rset Rval *ᵥ v t +
        inductorIncidence B Lset *ᵥ iL t +
        voltageSourceIncidence B Sset *ᵥ iV t = j t) ∧
    (∀ t : ℝ, inductanceDiagonal Lset Lval *ᵥ deriv iL t -
        (inductorIncidence B Lset)ᵀ *ᵥ v t = 0) ∧
    (∀ t : ℝ, (voltageSourceIncidence B Sset)ᵀ *ᵥ v t =
      fun e : ↥Sset => sourceVal (e : Fin nB))

/-! ### C. Column-partition conversion -/

/-- The electrical incidence matrix is the negation of the arc
incidence matrix, by definition of the sign adapter. -/
lemma physicalIncidence_eq_neg_incidenceMatrix {nN nB : ℕ}
    (tail head : Fin nB → Fin nN) :
    physicalIncidence tail head = -incidenceMatrix tail head := by
  rfl

/-- At a node, tail-positive incidence applied to branch currents
is outgoing current minus incoming current. -/
lemma physicalIncidence_mulVec_apply {nN nB : ℕ}
    (tail head : Fin nB → Fin nN) (iB : Fin nB → ℝ) (vnode : Fin nN) :
    (physicalIncidence tail head *ᵥ iB) vnode =
      (∑ e ∈ (Finset.univ : Finset (Fin nB)).filter (fun e => tail e = vnode), iB e) -
        ∑ e ∈ (Finset.univ : Finset (Fin nB)).filter (fun e => head e = vnode), iB e := by
  rw [physicalIncidence, neg_mulVec, Pi.neg_apply, incidence_mulVec, neg_sub]

/-- **Column partition of nodal current balance.** For a partition of the branches into the four
classes, applied to a branch current vector, the full incidence matrix splits as the sum of its four
class blocks applied to the restricted currents. -/
lemma incidence_mulVec_eq_sum_restricted {nN nB : ℕ}
    (B : Matrix (Fin nN) (Fin nB) ℝ) (Rset Lset Cset Sset : Finset (Fin nB))
    (hpart : IsBranchPartition nB Rset Lset Cset Sset) (iB : Fin nB → ℝ) :
    B *ᵥ iB = capacitorIncidence B Cset *ᵥ restrictVector Cset iB +
      resistorIncidence B Rset *ᵥ restrictVector Rset iB +
      inductorIncidence B Lset *ᵥ restrictVector Lset iB +
      voltageSourceIncidence B Sset *ᵥ restrictVector Sset iB := by
  obtain ⟨hRL, hRC, hRS, hLC, hLS, hCS, hunion⟩ := hpart
  have dRLC : Disjoint (Rset ∪ Lset) Cset :=
    Finset.disjoint_union_left.mpr ⟨hRC, hLC⟩
  have dRLCS : Disjoint (Rset ∪ Lset ∪ Cset) Sset :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hRS, hLS⟩, hCS⟩
  funext n
  have hclass : ∀ s : Finset (Fin nB), (∑ e : ↥s, B n e * iB e) = ∑ e ∈ s, B n e * iB e :=
    fun s => Finset.sum_coe_sort s fun e => B n e * iB e
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, capacitorIncidence, resistorIncidence,
    inductorIncidence, voltageSourceIncidence, restrictVector, hclass]
  rw [← hunion, Finset.sum_union dRLCS, Finset.sum_union dRLC, Finset.sum_union hRL]
  ac_rfl

/-! ### D. Stamping equivalence and validation -/

/-- For node potentials `v` differentiable at `t` with branch voltages `vb s = Bᵀ *ᵥ v s` for
every `s : ℝ`, the capacitance block applied to `deriv v t` equals the capacitor incidence applied
to `restrictVector Cset i`, for any branch current vector `i` with
`i e = Cval e * deriv (fun s => vb s e) t` on every capacitor branch `e`. -/
private theorem nodalCapacitance_mulVec_deriv_eq {nN nB : ℕ}
    (B : Matrix (Fin nN) (Fin nB) ℝ) (Cset : Finset (Fin nB)) (Cval : Fin nB → ℝ)
    {v : ℝ → Fin nN → ℝ} {vb : ℝ → Fin nB → ℝ} (hvb : ∀ s : ℝ, vb s = Bᵀ *ᵥ v s)
    {t : ℝ} (hv : DifferentiableAt ℝ v t) (i : Fin nB → ℝ)
    (hi : ∀ e : Fin nB, e ∈ Cset → i e = Cval e * deriv (fun s => vb s e) t) :
    nodalCapacitance B Cset Cval *ᵥ deriv v t =
      capacitorIncidence B Cset *ᵥ restrictVector Cset i := by
  rw [nodalCapacitance, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext e
  rw [mulVec_diagonal, restrictVector, hi e e.property]
  simp only [hvb]
  exact congrArg _ (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 hv.hasDerivAt j).const_mul (B j e)).deriv.symm

/-- For resistances positive on `Rset` and branch voltages `vb = Bᵀ *ᵥ w`, the conductance block
applied to `w` equals the resistor incidence applied to `restrictVector Rset i`, for any branch
current vector `i` with `vb e = Rval e * i e` on every resistor branch `e`. -/
private theorem nodalConductance_mulVec_eq {nN nB : ℕ}
    (B : Matrix (Fin nN) (Fin nB) ℝ) (Rset : Finset (Fin nB)) (Rval : Fin nB → ℝ)
    (hRpos : ∀ e : Fin nB, e ∈ Rset → 0 < Rval e) {w : Fin nN → ℝ} {vb : Fin nB → ℝ}
    (hvb : vb = Bᵀ *ᵥ w) (i : Fin nB → ℝ) (hi : ∀ e : Fin nB, e ∈ Rset → vb e = Rval e * i e) :
    nodalConductance B Rset Rval *ᵥ w = resistorIncidence B Rset *ᵥ restrictVector Rset i := by
  subst hvb
  rw [nodalConductance, ← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext e
  rw [mulVec_diagonal, inv_mul_eq_iff_eq_mul₀ (hRpos e e.property).ne']
  exact hi e e.property

/-- Forward stamping: under the stamping hypotheses, branch equations with node potentials and
restricted inductor currents differentiable on `ℝ` give the stamped equations for the restricted
inductor and voltage-source currents. -/
theorem satisfiesStampedEquations_of_satisfiesBranchEquations
    {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset Lset Cset Sset : Finset (Fin nB)) (Rval Lval Cval sourceVal : Fin nB → ℝ)
    (ground : Fin nN) (j : ℝ → Fin nN → ℝ)
    (v : ℝ → Fin nN → ℝ) (vb iB : ℝ → Fin nB → ℝ)
    (hhyp : satisfiesStampingHypotheses Rset Lset Cset Sset Rval Lval Cval)
    (hv : Differentiable ℝ v)
    (hiL : Differentiable ℝ (fun t => restrictVector Lset (iB t)))
    (h : satisfiesBranchEquations B Rset Lset Cset Sset Rval Lval Cval sourceVal
      ground j v vb iB) :
    satisfiesStampedEquations B Rset Lset Cset Sset Rval Lval Cval sourceVal
      ground j v (fun t => restrictVector Lset (iB t))
      (fun t => restrictVector Sset (iB t)) := by
  obtain ⟨hpart, hRpos, _, _⟩ := hhyp
  obtain ⟨hground, hvb, hkcl, hR, hC, hL, hS⟩ := h
  refine ⟨hground, ?_, ?_, ?_⟩
  · intro t
    rw [nodalCapacitance_mulVec_deriv_eq B Cset Cval hvb (hv t) (iB t) (hC t),
      nodalConductance_mulVec_eq B Rset Rval hRpos (hvb t) (iB t) (hR t),
      ← incidence_mulVec_eq_sum_restricted B Rset Lset Cset Sset hpart, hkcl]
  · intro t
    rw [sub_eq_zero]
    funext e
    rw [inductanceDiagonal, mulVec_diagonal, ← (hasDerivAt_pi.1 (hiL t).hasDerivAt e).deriv]
    exact (hL t e e.property).symm.trans (congrFun (hvb t) e)
  · intro t
    funext e
    exact (congrFun (hvb t) e).symm.trans (hS t e e.property)

/-- Backward assembly: under the stamping hypotheses, stamped equations with node potentials and
inductor currents differentiable on `ℝ` come from branch voltages and branch currents satisfying the
carrier equations, with the prescribed restricted currents. -/
theorem exists_satisfiesBranchEquations_of_satisfiesStampedEquations
    {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset Lset Cset Sset : Finset (Fin nB)) (Rval Lval Cval sourceVal : Fin nB → ℝ)
    (ground : Fin nN) (j : ℝ → Fin nN → ℝ)
    (v : ℝ → Fin nN → ℝ) (iL : ℝ → ↥Lset → ℝ) (iV : ℝ → ↥Sset → ℝ)
    (hhyp : satisfiesStampingHypotheses Rset Lset Cset Sset Rval Lval Cval)
    (hv : Differentiable ℝ v)
    (hiL : Differentiable ℝ iL)
    (h : satisfiesStampedEquations B Rset Lset Cset Sset Rval Lval Cval sourceVal
      ground j v iL iV) :
    ∃ (vb iB : ℝ → Fin nB → ℝ),
      satisfiesBranchEquations B Rset Lset Cset Sset Rval Lval Cval sourceVal
        ground j v vb iB ∧
        (∀ t : ℝ, restrictVector Lset (iB t) = iL t) ∧
        (∀ t : ℝ, restrictVector Sset (iB t) = iV t) := by
  obtain ⟨hpart, hRpos, _, _⟩ := hhyp
  obtain ⟨hground, hnodal, hind, hsrc⟩ := h
  have ⟨hRL, hRC, hRS, hLC, hLS, hCS, _⟩ := hpart
  rw [Finset.disjoint_right] at hRL hRC hRS hLS hCS
  rw [Finset.disjoint_left] at hLC
  let vb := fun t => Bᵀ *ᵥ v t
  let iB : ℝ → Fin nB → ℝ := fun t e =>
    if e ∈ Rset then vb t e / Rval e
    else if e ∈ Cset then Cval e * deriv (fun s => vb s e) t
    else if hLe : e ∈ Lset then iL t ⟨e, hLe⟩
    else if hSe : e ∈ Sset then iV t ⟨e, hSe⟩
    else 0
  have hBR (t : ℝ) (e : Fin nB) (he : e ∈ Rset) : vb t e = Rval e * iB t e := by
    simp only [iB, ite_eq_left he, mul_div_cancel₀ _ (hRpos e he).ne']
  have hBC (t : ℝ) (e : Fin nB) (he : e ∈ Cset) :
      iB t e = Cval e * deriv (fun s => vb s e) t := by
    simp [iB, hRC he, he]
  have hiB_L (t : ℝ) (e : Fin nB) (he : e ∈ Lset) : iB t e = iL t ⟨e, he⟩ := by
    simp [iB, hRL he, hLC he, he]
  have hresL (t : ℝ) : restrictVector Lset (iB t) = iL t :=
    funext fun e => hiB_L t e e.property
  have hresS (t : ℝ) : restrictVector Sset (iB t) = iV t := by
    funext ⟨e, he⟩
    simp [restrictVector, iB, hRS he, hCS he, hLS he, he]
  refine ⟨vb, iB, ?_, hresL, hresS⟩
  refine ⟨hground, fun _ => rfl, ?_, hBR, hBC, ?_, ?_⟩
  · intro t
    rw [incidence_mulVec_eq_sum_restricted B Rset Lset Cset Sset hpart,
      ← nodalCapacitance_mulVec_deriv_eq B Cset Cval (fun _ => rfl) (hv t) (iB t) (hBC t),
      ← nodalConductance_mulVec_eq B Rset Rval hRpos rfl (iB t) (hBR t), hresL, hresS]
    exact hnodal t
  · intro t e he
    have hindt := congrFun (sub_eq_zero.mp (hind t)) ⟨e, he⟩
    rw [inductanceDiagonal, mulVec_diagonal] at hindt
    rw [funext fun s => hiB_L s e he, (hasDerivAt_pi.1 (hiL t).hasDerivAt ⟨e, he⟩).deriv]
    exact hindt.symm
  · intro t e he
    exact congrFun (hsrc t) ⟨e, he⟩

/-- **Stamping correctness.** Under the stamping hypotheses, with node potentials and inductor
currents differentiable on `ℝ`, the stamped equations hold for given inductor and voltage-source
currents if and only if branch voltages and branch currents satisfying the carrier equations exist
with those restricted currents. -/
theorem stampedEquations_iff_exists_satisfiesBranchEquations
    {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset Lset Cset Sset : Finset (Fin nB)) (Rval Lval Cval sourceVal : Fin nB → ℝ)
    (ground : Fin nN) (j : ℝ → Fin nN → ℝ)
    (v : ℝ → Fin nN → ℝ) (iL : ℝ → ↥Lset → ℝ) (iV : ℝ → ↥Sset → ℝ)
    (hhyp : satisfiesStampingHypotheses Rset Lset Cset Sset Rval Lval Cval)
    (hv : Differentiable ℝ v)
    (hiL : Differentiable ℝ iL) :
    satisfiesStampedEquations B Rset Lset Cset Sset Rval Lval Cval sourceVal
        ground j v iL iV ↔
      ∃ (vb iB : ℝ → Fin nB → ℝ),
        satisfiesBranchEquations B Rset Lset Cset Sset Rval Lval Cval sourceVal
          ground j v vb iB ∧
          (∀ t : ℝ, restrictVector Lset (iB t) = iL t) ∧
          (∀ t : ℝ, restrictVector Sset (iB t) = iV t) := by
  refine ⟨exists_satisfiesBranchEquations_of_satisfiesStampedEquations
    B Rset Lset Cset Sset Rval Lval Cval sourceVal ground j v iL iV hhyp hv hiL, ?_⟩
  rintro ⟨vb, iB, hbr, hresL, hresS⟩
  obtain rfl := funext hresL
  obtain rfl := funext hresS
  exact satisfiesStampedEquations_of_satisfiesBranchEquations
    B Rset Lset Cset Sset Rval Lval Cval sourceVal ground j v vb iB hhyp hv hiL hbr

/-! ### D. Stamping equivalence and validation (continued) -/

/-- Parallel voltage-source branches with the same incidence column
and different source values have no branch solution at all:
stamping does not create a solver for an inconsistent source set. -/
lemma not_exists_satisfiesBranchEquations_of_parallel_sourceValues_ne
    {nN nB : ℕ} (B : Matrix (Fin nN) (Fin nB) ℝ)
    (Rset Lset Cset Sset : Finset (Fin nB)) (Rval Lval Cval sourceVal : Fin nB → ℝ)
    (ground : Fin nN) (j : ℝ → Fin nN → ℝ) (v : ℝ → Fin nN → ℝ)
    (e₁ e₂ : Fin nB) (he₁ : e₁ ∈ Sset) (he₂ : e₂ ∈ Sset)
    (hcol : ∀ vnode : Fin nN, B vnode e₁ = B vnode e₂)
    (hne : sourceVal e₁ ≠ sourceVal e₂) :
    ¬ ∃ (vb iB : ℝ → Fin nB → ℝ),
      satisfiesBranchEquations B Rset Lset Cset Sset Rval Lval Cval sourceVal
        ground j v vb iB := by
  rintro ⟨vb, iB, _, hvb, _, _, _, _, hS⟩
  apply hne
  rw [← hS 0 e₁ he₁, ← hS 0 e₂ he₂, hvb 0]
  simp only [mulVec_apply_eq_sum, transpose_apply, hcol]

/-- A zero-resistance branch is outside the stamping hypotheses:
it is excluded by the strict positivity clause, not filtered out
of the network. -/
lemma not_satisfiesStampingHypotheses_of_resistance_eq_zero
    {nB : ℕ} (Rset Lset Cset Sset : Finset (Fin nB))
    (Rval Lval Cval : Fin nB → ℝ) (e : Fin nB) (he : e ∈ Rset) (hR : Rval e = 0) :
    ¬ satisfiesStampingHypotheses Rset Lset Cset Sset Rval Lval Cval := by
  rintro ⟨_, hRpos, _, _⟩
  exact (hRpos e he).ne' hR

/-- A single capacitor branch on a single node with unit incidence
stamps to the scalar nodal capacitance `3` for capacitance value
`3`. -/
lemma nodalCapacitance_singleCapacitor :
    nodalCapacitance (1 : Matrix (Fin 1) (Fin 1) ℝ) {0} (fun _ => 3) =
      !![(3 : ℝ)] := by
  ext i j
  simp [nodalCapacitance, Matrix.mul_apply, capacitorIncidence, Matrix.diagonal_apply,
    Matrix.one_apply, Fin.eq_zero]

end PhyslibExt.Circuits.LinearMNAStamping
