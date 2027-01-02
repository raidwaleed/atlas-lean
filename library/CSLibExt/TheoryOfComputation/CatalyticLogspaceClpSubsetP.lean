/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.CatalyticLogspace
public import CSLibExt.Computability.Complexity.Classes

import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Machines.Turing.MultiTape.BinaryStackCompiler
import CSLibExt.Computability.Machines.Turing.MultiTape.ToTM2

/-!
# CLP is contained in P

Every decision problem $L$ in polynomial-time catalytic logspace, the class
`Cslib.Complexity.Catalytic.CLP` defined on CSLib's multi-tape Turing machines, has its language
$\{x : L(x) = \mathrm{true}\}$ in `Cslib.Turing.MultiTapeTM.Classes.P`, the class of languages
decided in polynomial time by CSLib's multi-tape Turing machines
(`Cslib.CatalyticLogspaceWanted.clp_subset_p`).

Let a catalytic machine compute $x \mapsto [L(x)]$ with catalytic space $n^d$ and be halted after
$p(n)$ steps on every input of length $n$ from every catalytic content. Started on $x$ with the
catalytic content $0^{n^d}$, it is halted after $p(n)$ steps with output $[L(x)]$. A multi-stack
program computes this output in polynomial time: it writes $x$ on the simulated input tape while
counting $n$ in unary, computes $n^d$ in unary, writes $0^{n^d}$ on the simulated catalytic tape,
and then simulates the machine step for step with the simulator of
`Cslib.Turing.MultiTapeTM.ToTM2` until it halts, within $p(n)$ steps, with the output on the
simulated output tape. The reduction host `Cslib.Complexity.Host.reduction` turns this program
into a polynomial-time multi-stack decider on raw bitstrings, and
`Cslib.Turing.MultiTapeTM.BinaryStackCompiler.compileBitDecider` turns that decider into a
multi-tape machine deciding the language within a polynomial number of steps.

## Main results

- `Cslib.CatalyticLogspaceWanted.clp_subset_p`: $\mathsf{CLP} \subseteq \mathsf{P}$.

## References

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read): §1.2 before Theorem 1.2, and §1.3 (p. 555); Definitions 2.1, 2.3 and 2.4
(pp. 558–559).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CatalyticLogspaceWanted

open _root_.Turing Function MetaMathlibExt MetaMathlibExt.TM2Program
  Cslib.Turing.MultiTapeTM.ToTM2 Cslib.Complexity.Catalytic Cslib.Complexity.Classes

/-! ### The simulating program -/

/-- The further stacks of the simulating program: the input bits, a scratch copy of them, the
unary counter, the result, product and scratch stacks of the power, its inner loop index, the
exponent and the outer loop index. -/
private inductive XS
  | X | T | N | H | R | U | Ad | Ex | Ed
  deriving DecidableEq

private instance : Fintype XS :=
  ⟨{.X, .T, .N, .H, .R, .U, .Ad, .Ex, .Ed}, fun x => by cases x <;> decide⟩

/-- The phases of the unary power computation. -/
private inductive PwL
  | head | mHead | mBody | mL2 | mRest | drn | mov | rest
  deriving DecidableEq

private instance : Fintype PwL :=
  ⟨{.head, .mHead, .mBody, .mL2, .mRest, .drn, .mov, .rest}, fun x => by cases x <;> decide⟩

/-- The control labels of the simulating program. -/
private inductive CtlL
  | init | mv1 | mv2 | ini1 | fill | exit
  deriving DecidableEq

private instance : Fintype CtlL :=
  ⟨{.init, .mv1, .mv2, .ini1, .fill, .exit}, fun x => by cases x <;> decide⟩

/-- The stack alphabets: those of the simulation, with bits on the further stacks. -/
private abbrev ΓC (k : ℕ) : SK k XS → Type := SΓ (k := k) fun _ : XS => Bool

/-- Stack contents of the simulating program. -/
private abbrev CStk (k : ℕ) : Type := Stk k (fun _ : XS => Bool)

/-- Labels: a simulation label for each state, the control labels, and the labels of the
power. -/
private abbrev Lab (State : Type) : Type := State ⊕ CtlL ⊕ PwL

/-- Statements of the simulating program. -/
private abbrev CSt (k : ℕ) (State : Type) : Type := TM2.Stmt (ΓC k) (Lab State) Bool

/-- A control label. -/
private abbrev ctl {State : Type} (c : CtlL) : Lab State := .inr (.inl c)

/-- A label of the power. -/
private abbrev pwl {State : Type} (ph : PwL) : Lab State := .inr (.inr ph)

/-- The statements of the unary power: the result `H` is multiplied by the base `N` once per unit
of the exponent `Ex`. -/
private def pwStmt {k : ℕ} {State : Type} : PwL → CSt k State
  | .head => forHead (.ext .Ex) (.ext .Ed) true (pwl .mHead) (pwl .rest)
  | .mHead => forHead (.ext .H) (.ext .Ad) true (pwl .mBody) (pwl .mRest)
  | .mBody => xfer (.ext .N) [⟨.ext .R, true⟩, ⟨.ext .U, true⟩] (pwl .mBody) (pwl .mL2)
  | .mL2 => xfer (.ext .U) [⟨.ext .N, true⟩] (pwl .mL2) (pwl .mHead)
  | .mRest => xfer (.ext .Ad) [⟨.ext .H, true⟩] (pwl .mRest) (pwl .drn)
  | .drn => xfer (.ext .H) [] (pwl .drn) (pwl .mov)
  | .mov => xfer (.ext .R) [⟨.ext .H, true⟩] (pwl .mov) (pwl .head)
  | .rest => xfer (.ext .Ed) [⟨.ext .Ex, true⟩] (pwl .rest) (ctl .fill)

/-- The simulating program for the catalytic machine `tm` and the catalytic exponent `d`. -/
private noncomputable def prog {k : ℕ} {State : Type} (tm : MultiTapeTM (k + 1) Bool State)
    (d : ℕ) : Lab State → CSt (k + 1) State
  | .inl q => simStmt (ΓE := fun _ : XS => Bool) Sum.inl (ctl .exit) tm q
  | .inr (.inl .init) => pushS .il (some none) (pushS .ir none (jump (ctl .mv1)))
  | .inr (.inl .mv1) =>
    drain (.ext .X) (fun x q => pushS (.ext .T) x (pushS (.ext .N) true q)) (ctl .mv1) (ctl .mv2)
  | .inr (.inl .mv2) =>
    drain (.ext .T) (fun x q => pushS .ir (some (some x)) q) (ctl .mv2) (ctl .ini1)
  | .inr (.inl .ini1) => pushS (.ext .H) true (pushN (.ext .Ex) true d (jump (pwl .head)))
  | .inr (.inr ph) => pwStmt ph
  | .inr (.inl .fill) => xfer (.ext .H) [⟨.wr 0, some false⟩] (ctl .fill) (.inl tm.q₀)
  | .inr (.inl .exit) => .halt

/-- The simulating program as a component of the reduction host. -/
private noncomputable def comp {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM (k + 1) Bool State) (d : ℕ) : Cslib.Complexity.Host.Comp where
  K := SK (k + 1) XS
  Γ := ΓC (k + 1)
  finΓ := instFintypeSΓ _
  L := Lab State
  decL := Classical.decEq _
  prog := prog tm d
  ks := (Finset.univ : Finset (SK (k + 1) XS)).toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := fun s => Finset.mem_toList.2 (Finset.mem_univ s)

/-- The catalytic start configuration on `x` with catalytic content `0^{n^d}`. -/
private def startCfg {k : ℕ} {State : Type} (tm : MultiTapeTM (k + 1) Bool State) (d : ℕ)
    (x : List Bool) : Cfg (k + 1) Bool State x :=
  catalyticStart tm.q₀ x (List.replicate (x.length ^ d) false)

/-- An upper bound on the number of steps of the program before the simulation starts. -/
private def tbound (d n : ℕ) : ℕ :=
  1 + (n + 1) + (n + 1) + 1 + (d * ((n + 1) ^ d * (3 * n + 5) + 4 + 1) + d + 2) + (n ^ d + 1)

open Polynomial in
/-- An upper bound on the number of setup steps before the simulation, as a polynomial. -/
private noncomputable def tpoly (d : ℕ) : Polynomial ℕ :=
  C 1 + (X + C 1) + (X + C 1) + C 1 +
    (C d * ((X + C 1) ^ d * (C 3 * X + C 5) + C 4 + C 1) + C d + C 2) + (X ^ d + C 1)

open Polynomial in
/-- The polynomial evaluates to the setup-step upper bound `tbound`. -/
private theorem eval_tpoly (d n : ℕ) : (tpoly d).eval n = tbound d n := by
  simp only [tpoly, tbound, eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-! ### Runs of the program -/

/-- A unary power: if the program runs the statements of a power at the labels `head`, ..., `rest`
on seven distinct stacks, then from `head`, with the exponent `e` on `ex`, the base `β` on `n`, one
unit on `h` and the stacks `ed`, `ad`, `r`, `u` empty, it reaches `next` within
`e ((β + 1) ^ e (3 β + 5) + 5) + e + 2` steps, with `β ^ e` on `h` and every other stack as
before. -/
private theorem pow_run {K : Type} [DecidableEq K] {Γ : K → Type} {Λ : Type}
    {M : Λ → TM2.Stmt Γ Λ Bool} {ex ed h ad n r u : K} {uex : Γ ex} {ued : Γ ed} {uh : Γ h}
    {uad : Γ ad} {un : Γ n} {ur : Γ r} {uu : Γ u}
    {head mHead mBody mL2 mRest drn mov rest next : Λ}
    (h₁ : M head = forHead ex ed ued mHead rest)
    (h₂ : M mHead = forHead h ad uad mBody mRest)
    (h₃ : M mBody = xfer n [⟨r, ur⟩, ⟨u, uu⟩] mBody mL2)
    (h₄ : M mL2 = xfer u [⟨n, un⟩] mL2 mHead)
    (h₅ : M mRest = xfer ad [⟨h, uh⟩] mRest drn)
    (h₆ : M drn = xfer h [] drn mov)
    (h₇ : M mov = xfer r [⟨h, uh⟩] mov head)
    (h₈ : M rest = xfer ed [⟨ex, uex⟩] rest next)
    (hnd : [ex, ed, h, ad, n, r, u].Nodup) (β e : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hex : S ex = cnt uex e) (hed : S ed = []) (hh : S h = [uh]) (hn : S n = cnt un β)
    (hr : S r = []) (hu : S u = []) (had : S ad = []) :
    ∃ S' : ∀ k, List (Γ k),
      RunLe M (e * ((β + 1) ^ e * (3 * β + 5) + 4 + 1) + e + 2) ⟨some head, v, S⟩
        ⟨some next, false, S'⟩ ∧ S' h = cnt uh (β ^ e) ∧ ∀ k, k ≠ h → S' k = S k := by
  have hnd' : [h, ad, n, r, u].Nodup := hnd.of_cons.of_cons
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hexed, hexh, hexad, hexn, hexr, hexu⟩, ⟨hedh, hedad, hedn, hedr, hedu⟩,
    ⟨hhad, hhn, hhr, hhu⟩, -⟩ := hnd
  have hP : ∀ i (S₁ S₂ : ∀ k, List (Γ k)), (∀ k, k ≠ ex → k ≠ ed → S₂ k = S₁ k) →
      (S₁ h = cnt uh (β ^ i) ∧ ∀ k, k ≠ h → k ≠ ex → k ≠ ed → S₁ k = S k) →
      S₂ h = cnt uh (β ^ i) ∧ ∀ k, k ≠ h → k ≠ ex → k ≠ ed → S₂ k = S k := by
    rintro i S₁ S₂ hS ⟨h1, h2⟩
    exact ⟨by rw [hS h (Ne.symm hexh) (Ne.symm hedh), h1],
      fun k k1 k2 k3 => by rw [hS k k2 k3, h2 k k1 k2 k3]⟩
  have hbody : ∀ i < e, ∀ S₁ : ∀ k, List (Γ k), S₁ ex = cnt uex (e - 1 - i) →
      S₁ ed = cnt ued (i + 1) →
      (S₁ h = cnt uh (β ^ i) ∧ ∀ k, k ≠ h → k ≠ ex → k ≠ ed → S₁ k = S k) →
      ∃ (v' : Bool) (S₂ : ∀ k, List (Γ k)),
        RunLe M ((β + 1) ^ e * (3 * β + 5) + 4) ⟨some mHead, Flag.tag true, S₁⟩
          ⟨some head, v', S₂⟩ ∧ S₂ ex = S₁ ex ∧ S₂ ed = S₁ ed ∧
          S₂ h = cnt uh (β ^ (i + 1)) ∧ ∀ k, k ≠ h → k ≠ ex → k ≠ ed → S₂ k = S k := by
    rintro i hi S₁ - - ⟨hP1, hP2⟩
    have hn₁ : S₁ n = cnt un β := by
      rw [hP2 n (Ne.symm hhn) (Ne.symm hexn) (Ne.symm hedn), hn]
    have hr₁ : S₁ r = [] := by rw [hP2 r (Ne.symm hhr) (Ne.symm hexr) (Ne.symm hedr), hr]
    have hu₁ : S₁ u = [] := by rw [hP2 u (Ne.symm hhu) (Ne.symm hexu) (Ne.symm hedu), hu]
    have had₁ : S₁ ad = [] := by
      rw [hP2 ad (Ne.symm hhad) (Ne.symm hexad) (Ne.symm hedad), had]
    have r₁ := mul_run h₂ h₃ h₄ h₅ hnd' (β ^ i) β 0 (Flag.tag true) S₁ hP1 had₁ hn₁ hr₁ hu₁
    have h₂h : update S₁ r (cnt ur (β ^ i * β + 0)) h = cnt uh (β ^ i) := by
      rw [update_of_ne hhr, hP1]
    have r₂ := xfer_run h₆ List.nodupKeys_nil (by simp) uh (β ^ i) (Flag.tag false) _ h₂h
    have h₃ : ∀ k, addU ([] : List (Σ k, Γ k)) (β ^ i)
        (update (update S₁ r (cnt ur (β ^ i * β + 0))) h []) k =
        update (update S₁ r (cnt ur (β ^ i * β + 0))) h [] k :=
      fun k => addU_of_not_mem (by simp) _ _
    have h₃r : addU ([] : List (Σ k, Γ k)) (β ^ i)
        (update (update S₁ r (cnt ur (β ^ i * β + 0))) h []) r = cnt ur (β ^ i * β + 0) := by
      rw [h₃, update_of_ne (Ne.symm hhr), update_self]
    have r₃ := xfer_run h₇ (single_nodupKeys uh) (by simpa using Ne.symm hhr) ur
      (β ^ i * β + 0) (Flag.tag false) _ h₃r
    refine ⟨Flag.tag false, _, Run.le ((r₁.trans r₂).trans r₃) ?_, ?_, ?_, ?_, ?_⟩
    · have hm : β ^ i ≤ (β + 1) ^ e :=
        (Nat.pow_le_pow_left (Nat.le_succ β) i).trans
          (Nat.pow_le_pow_right (Nat.succ_pos β) hi.le)
      have hm2 := Nat.mul_le_mul_right (3 * β + 5) hm
      have heq : β ^ i * (2 * β + 3) + β ^ i + 2 + (β ^ i + 1) + (β ^ i * β + 0 + 1) =
          β ^ i * (3 * β + 5) + 4 := by ring
      omega
    · rw [addU_single_ne _ _ _ hexh, update_of_ne hexr, h₃, update_of_ne hexh,
        update_of_ne hexr]
    · rw [addU_single_ne _ _ _ hedh, update_of_ne hedr, h₃, update_of_ne hedh,
        update_of_ne hedr]
    · rw [addU_single_self, update_of_ne hhr, h₃, update_self, List.append_nil, Nat.add_zero,
        pow_succ]
    · intro k k1 k2 k3
      rw [addU_single_ne _ _ _ k1]
      by_cases hkr : k = r
      · rw [hkr, update_self, hr]
      · rw [update_of_ne hkr, h₃, update_of_ne k1, update_of_ne hkr, hP2 k k1 k2 k3]
  obtain ⟨S', hrun, h'ex, h'ed, h'h, h'o⟩ := forLoop_le (P := fun i S' =>
      S' h = cnt uh (β ^ i) ∧ ∀ k, k ≠ h → k ≠ ex → k ≠ ed → S' k = S k)
    h₁ h₈ hexed e ((β + 1) ^ e * (3 * β + 5) + 4) hP hbody v S hex hed
    ⟨by rw [hh, pow_zero]; rfl, fun _ _ _ _ => rfl⟩
  refine ⟨S', hrun, h'h, fun k hk => ?_⟩
  by_cases k1 : k = ex
  · rw [k1, h'ex, hex]
  by_cases k2 : k = ed
  · rw [k2, h'ed, hed]
  exact h'o k hk k1 k2

/-- A tape holding `l` from cell `0` on, with its head on cell `0`. -/
private theorem tapeRep_init (l : List Bool) : TapeRep [] (l.map some) (tapeOfList l) 0 where
  right j := by
    cases h : l[j]? <;> simp [List.getD_eq_getElem?_getD, h]
  left j := by
    have h : tapeOfList l ((0 : ℤ) - 1 - j) = none :=
      (tapeOfList_eq_none_iff l _).2 (Or.inl (by omega))
    rw [h]
    simp

/-- Stacks holding the input, the catalytic content `τ` on tape `0` and blank work tapes represent
the catalytic start configuration. -/
private theorem rep_start {k : ℕ} {State : Type} (q₀ : State) (x τ : List Bool)
    (St : CStk (k + 1)) (hil : St .il = [some none])
    (hir : St .ir = x.map (fun b => some (some b)) ++ [none]) (hwl : ∀ i, St (.wl i) = [])
    (hw0 : St (.wr 0) = τ.map some) (hw : ∀ j : Fin k, St (.wr j.succ) = [])
    (hout : St .out = []) :
    Rep (catalyticStart q₀ x τ) St where
  il := by rw [hil]; simp [inExt]
  ir := by rw [hir]; simp [inExt]
  tape i := by
    have hr : St (.wr i) =
        ((Fin.cons τ fun _ : Fin k => [] : Fin (k + 1) → List Bool) i).map some := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]; exact hw0
      · rw [Fin.cons_succ]; exact hw j
    rw [hwl i, hr]
    exact tapeRep_init _
  out := by rw [hout]; rfl

/-- The whole run of the simulating program: if the catalytic machine, started on `x` with
catalytic content `0^{n^d}`, is halted after `T` steps, then from `init`, with `x` on `X` and every
other stack empty, the program reaches `exit` within `tbound d |x| + T` steps, with the output of
the machine after `T` steps, reversed, on the output stack. -/
private theorem run_all {k : ℕ} {State : Type} (tm : MultiTapeTM (k + 1) Bool State)
    (d T : ℕ) (x : List Bool) (hT : (tm.runFrom (startCfg tm d x) T).Halted) (S₀ : CStk (k + 1))
    (h₀X : S₀ (.ext .X) = x) (h₀o : ∀ s, s ≠ .ext .X → S₀ s = []) :
    ∃ St' : CStk (k + 1), RunLe (prog tm d) (tbound d x.length + T)
      ⟨some (ctl .init), false, S₀⟩ ⟨some (ctl .exit), false, St'⟩ ∧
      St' .out = (tm.runFrom (startCfg tm d x) T).output.reverse := by
  -- `init`: the blank cell before the input and the end marker after it
  obtain ⟨S₁, r₁, h₁il, h₁ir, h₁o⟩ : ∃ S₁ : CStk (k + 1),
      Run (prog tm d) 1 ⟨some (ctl .init), false, S₀⟩ ⟨some (ctl .mv1), false, S₁⟩ ∧
      S₁ .il = [some none] ∧ S₁ .ir = [none] ∧ ∀ s, s ≠ .il → s ≠ .ir → S₁ s = S₀ s :=
    ⟨_, Ind.run (M := prog tm d) (l := ctl .init) (S := S₀)
      (Ind.push (Ind.push (ind_jump _ _))) false,
      by simp [h₀o], by simp [h₀o], fun s h1 h2 => by simp [h1, h2]⟩
  -- `mv1`: the input bits onto `T`, reversed, and their number onto `N`
  obtain ⟨S₂, r₂, -, h₂T, h₂N, h₂o⟩ := drain2_run (M := prog tm d) (a := .ext .X)
    (b := .ext .T) (b' := .ext .N) (by simp) (by simp) (by simp) (self := ctl .mv1)
    (next := ctl .mv2) (fun x => x) (fun _ => true) rfl S₁ false
  have hl₁ : (S₁ (.ext .X)).length = x.length := by rw [h₁o _ (by simp) (by simp), h₀X]
  rw [hl₁] at r₂
  -- `mv2`: the input bits onto the input tape, in order
  obtain ⟨S₃, r₃, -, h₃ir, h₃o⟩ := drain1_run (M := prog tm d) (a := .ext .T)
    (b := .ir) (by simp) (self := ctl .mv2) (next := ctl .ini1) (fun x => some (some x)) rfl
    S₂ false
  have hl₂ : (S₂ (.ext .T)).length = x.length := by
    simp [h₂T, h₁o, h₀o, h₀X]
  rw [hl₂] at r₃
  -- `ini1`: the result `1` and the exponent `d` of the power
  obtain ⟨S₄, r₄, h₄H, h₄E, h₄o⟩ : ∃ S₄ : CStk (k + 1),
      Run (prog tm d) 1 ⟨some (ctl .ini1), false, S₃⟩ ⟨some (pwl .head), false, S₄⟩ ∧
      S₄ (.ext .H) = true :: S₃ (.ext .H) ∧
      S₄ (.ext .Ex) = List.replicate d true ++ S₃ (.ext .Ex) ∧
      ∀ s, s ≠ .ext .H → s ≠ .ext .Ex → S₄ s = S₃ s :=
    ⟨_, Ind.run (M := prog tm d) (l := ctl .ini1) (S := S₃)
      (Ind.push (Ind.pushN d _ (ind_jump _ _))) false, by simp, by simp,
      fun s h1 h2 => by simp [h1, h2]⟩
  -- the power: `n ^ d` on `H`
  obtain ⟨S₅, r₅, h₅H, h₅o⟩ := pow_run (M := prog tm d) (ex := .ext .Ex)
    (ed := .ext .Ed) (h := .ext .H) (ad := .ext .Ad) (n := .ext .N) (r := .ext .R)
    (u := .ext .U) (uex := true) (ued := true) (uh := true) (uad := true) (un := true)
    (ur := true) (uu := true) (head := pwl .head) (mHead := pwl .mHead)
    (mBody := pwl .mBody) (mL2 := pwl .mL2) (mRest := pwl .mRest) (drn := pwl .drn)
    (mov := pwl .mov) (rest := pwl .rest) (next := ctl .fill)
    rfl rfl rfl rfl rfl rfl rfl rfl (by simp) x.length d false S₄
    (by simp [h₄E, h₃o, h₂o, h₁o, h₀o]) (by simp [h₄o, h₃o, h₂o, h₁o, h₀o])
    (by simp [h₄H, h₃o, h₂o, h₁o, h₀o]) (by simp [h₄o, h₃o, h₂N, h₁o, h₀o, h₀X])
    (by simp [h₄o, h₃o, h₂o, h₁o, h₀o]) (by simp [h₄o, h₃o, h₂o, h₁o, h₀o])
    (by simp [h₄o, h₃o, h₂o, h₁o, h₀o])
  -- `fill`: the catalytic content `0^{n^d}` on tape `0`
  obtain ⟨S₆, r₆, h₆W, h₆o⟩ : ∃ S₆ : CStk (k + 1),
      Run (prog tm d) (x.length ^ d + 1) ⟨some (ctl .fill), false, S₅⟩
        ⟨some (.inl tm.q₀), false, S₆⟩ ∧
      S₆ (.wr 0) = cnt (some false) (x.length ^ d) ++ S₅ (.wr 0) ∧
      ∀ s, s ≠ .wr 0 → s ≠ .ext .H → S₆ s = S₅ s :=
    ⟨_, xfer_run (M := prog tm d) (self := ctl .fill) (next := .inl tm.q₀)
        (k := .ext .H) (ps := [⟨.wr 0, some false⟩]) rfl (single_nodupKeys _) (by simp) true
        (x.length ^ d) false S₅ h₅H,
      by rw [addU_single_self, update_of_ne (by simp)],
      fun s h1 h2 => by rw [addU_single_ne _ _ _ h1, update_of_ne h2]⟩
  -- the simulation
  have hR : Rep (startCfg tm d x) S₆ := rep_start tm.q₀ x _ S₆
    (by simp [h₆o, h₅o, h₄o, h₃o, h₂o, h₁il])
    (by simp [h₆o, h₅o, h₄o, h₃ir, h₂T, h₂o, h₁o, h₁ir, h₀o, h₀X])
    (fun i => by simp [h₆o, h₅o, h₄o, h₃o, h₂o, h₁o, h₀o])
    (by simp [h₆W, h₅o, h₄o, h₃o, h₂o, h₁o, h₀o])
    (fun j => by simp [h₆o, h₅o, h₄o, h₃o, h₂o, h₁o, h₀o, Fin.succ_ne_zero])
    (by simp [h₆o, h₅o, h₄o, h₃o, h₂o, h₁o, h₀o])
  obtain ⟨m, hm, S₇, hR₇, -, -, r₇⟩ :=
    sim_run tm (M := prog tm d) (ι := Sum.inl) (exit := ctl .exit) (fun _ => rfl) T
      (startCfg tm d x) S₆ hR hT
  have base := ((((((r₁.le le_rfl).trans (r₂.le le_rfl)).trans (r₃.le le_rfl)).trans
    (r₄.le le_rfl)).trans r₅).trans (r₆.le le_rfl)).trans (r₇.le hm)
  exact ⟨S₇, base.mono (by unfold tbound; omega), hR₇.out⟩

/-- A polynomial with natural-number coefficients is bounded by `p(1) n ^ (deg p) + p(1)`. -/
private theorem eval_le_mul_pow_add (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree + p.eval 1 := by
  rw [← Nat.mul_add_one, Polynomial.eval_eq_sum_range (x := n),
    Polynomial.eval_eq_sum_range (x := 1), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  refine Nat.mul_le_mul_left _ ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases i <;> simp
  · exact (Nat.pow_le_pow_right hn hi').trans (Nat.le_succ _)

/-- **CLP is contained in P.** For every decision problem $L$ in $\mathsf{CLP}$, its language
$\{x : L(x) = \mathrm{true}\}$ lies in the class $\mathrm{P}$ of languages decided in polynomial
time by multi-tape Turing machines: $\mathsf{CLP} \subseteq \mathsf{P}$.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), §1.2, before Theorem 1.2 (p. 555). -/
public theorem clp_subset_p : CLP ⊆ {L | langOf L ∈ Cslib.Turing.MultiTapeTM.Classes.P} := by
  rintro L ⟨d, p, k, State, hState, tm, hcomp, htime⟩
  have : Fintype State := Fintype.ofFinite State
  -- from the catalytic content `0^{n^d}`, the machine is halted after `p(n)` steps with `[L x]`
  have hans : ∀ x : List Bool, (tm.runFrom (startCfg tm d x) (p.eval x.length)).Halted ∧
      (tm.runFrom (startCfg tm d x) (p.eval x.length)).output = [L x] := by
    intro x
    obtain ⟨T, hT⟩ := hcomp x fun _ => false
    have hp := htime x fun _ => false
    have hh := hT.halted
    have ho : (tm.runFrom (catalyticStart tm.q₀ x (List.ofFn fun _ => false)) T).output =
        [L x] := hT.output_eq
    simp only [List.ofFn_const] at hp hh ho
    refine ⟨hp, ?_⟩
    rcases le_total T (p.eval x.length) with hle | hle
    · rw [startCfg, Turing.MultiTapeTM.runFrom_eq_of_halt tm _ hle hh, ho]
    · rw [startCfg, ← Turing.MultiTapeTM.runFrom_eq_of_halt tm _ hle hp]
      exact ho
  -- a polynomial-time multi-stack decider on raw bitstrings
  let m := Cslib.Complexity.Host.reduction (c := comp tm d) (cX := SK.ext XS.X)
    (cO := SK.out) (gX := fun b => b) (start := ctl .init) (done := ctl .exit) (Equiv.refl Bool)
    (fun x => [L x]) (tpoly d + p) rfl fun x => by
      obtain ⟨St', hr, hout⟩ := run_all tm d (p.eval x.length) x (hans x).1
        (update (fun _ => []) (SK.ext XS.X) (x.map fun b => b)) (by simp)
        (fun s h => by simp [h])
      refine ⟨false, St', hr.mono ?_, ?_⟩
      · rw [Polynomial.eval_add, eval_tpoly]
      · rw [hout, (hans x).2]
        rfl
  let m' : TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) L :=
    ⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩
  obtain ⟨k', N, A, T, H⟩ :=
    Cslib.Turing.MultiTapeTM.BinaryStackCompiler.compileBitDecider m' (by intro h; cases h)
  -- a polynomial bound on its running time
  let q : Polynomial ℕ :=
    Polynomial.C A * m'.time + Polynomial.C 2 * (Polynomial.X + 1) + Polynomial.C 4
  have hq : ∀ n, A * m'.time.eval n + 2 * (n + 1) + 4 ≤ q.eval 1 * n ^ q.natDegree + q.eval 1 :=
    fun n => (le_of_eq (by simp [q])).trans (eval_le_mul_pow_add q n)
  have ht : Cslib.Turing.MultiTapeTM.TimeBoundedBy T
      (fun n => q.eval 1 * n ^ q.natDegree + q.eval 1) :=
    fun w => (H w).2.mono (hq _)
  refine Set.mem_iUnion.mpr ⟨q.natDegree, Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mpr
    ⟨q.eval 1, q.eval 1, k', Fin N, inferInstance, T, fun w => ?_, ht, _, ht.spaceBoundedBy⟩⟩
  have he : Turing.MultiTapeTM.indicator (langOf L) w = L w := by
    cases h : L w <;> simp [Turing.MultiTapeTM.indicator, langOf, h]
  rw [he]
  exact (H w).1

end Cslib.CatalyticLogspaceWanted
