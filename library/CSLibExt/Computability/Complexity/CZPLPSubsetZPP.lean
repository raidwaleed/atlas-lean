/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CatalyticLogspace
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Machines.Turing.MultiTape.ToTM2

/-!
# CZPLP is contained in ZPP

The inclusion $\mathsf{CZPLP} \subseteq \mathsf{ZPP}$ (`czplp_subset_zpp`), where
$\mathsf{CZPLP}$ is the class `Cslib.Complexity.Catalytic.CZPLP` of decision problems decided with
zero error by randomized catalytic logspace machines with a polynomial step bound, on CSLib's
multi-tape Turing machines, and $\mathsf{ZPP} = \mathsf{RP} \cap \mathsf{coRP}$ is
`Cslib.Complexity.Classes.ZPP`, whose verifiers run in polynomial time on Mathlib's multi-stack
Turing machines.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112, §1.3,
after Theorem 1.7 (p. 555).
-/

public section

set_option autoImplicit false

namespace Cslib.CatalyticLogspaceWanted

open Cslib.Complexity.Catalytic Cslib.Complexity.Classes

section Simulation

open _root_.Turing Function MetaMathlibExt MetaMathlibExt.TM2Program BitstringEncoding
  ComplexityTheory Cslib.Complexity Cslib.Complexity.PolyTimeKit
  Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Turing.MultiTapeTM.ToTM2

variable {k : ℕ} {Λ State : Type}

/-! ### A multi-stack machine running a multi-tape machine on given words -/

-- The stacks of the simulation with one further stack of bits, the input stack.
private abbrev LStk (k : ℕ) : Type := Stk (k + 2) fun _ : Unit => Bool

-- Read one block `delimit l` off the input stack and push `g b` onto `s` for each bit `b` of `l`.
private noncomputable def blockStmt (s : SK (k + 2) Unit)
    (g : Bool → SΓ (fun _ : Unit => Bool) s) (self next : Λ) :
    SStmt (k + 2) (fun _ : Unit => Bool) Λ :=
  caseTop (.ext ()) fun o => match o with
    | some true => popS (.ext ()) (caseTop (.ext ()) fun o' => match o' with
      | some b => popS (.ext ()) (pushS s (g b) (jump self))
      | none => jump next)
    | some false => popS (.ext ()) (jump next)
    | none => jump next

-- One run of the loop `blockStmt`: it consumes the block and pushes its bits onto `s`, last on top.
private theorem block_run {M : Λ → SStmt (k + 2) (fun _ : Unit => Bool) Λ}
    {s : SK (k + 2) Unit} {g : Bool → SΓ (fun _ : Unit => Bool) s} {self next : Λ}
    (hM : M self = blockStmt s g self next) (hs : s ≠ .ext ()) (rest : List Bool) :
    ∀ (l : List Bool) (S : LStk k) (v : Bool), S (.ext ()) = delimit l ++ rest →
      ∃ S' : LStk k, Run M (l.length + 1) ⟨some self, v, S⟩ ⟨some next, false, S'⟩ ∧
        S' (.ext ()) = rest ∧ S' s = (l.map g).reverse ++ S s ∧
        ∀ s', s' ≠ .ext () → s' ≠ s → S' s' = S s'
  | [], S, v, hS => by
    refine ⟨update S (.ext ()) rest, Ind.run ?_ v, by simp, by simp [update_of_ne hs],
      fun s' h _ => update_of_ne h _ _⟩
    rw [hM]
    refine Ind.caseTop_of (o := some false) (by rw [hS]; rfl) (Ind.pop ?_)
    rw [hS]
    exact ind_jump _ _
  | b :: l, S, v, hS => by
    have hS' : S (.ext ()) = true :: b :: (delimit l ++ rest) := hS
    have r₁ : Run M 1 ⟨some self, v, S⟩ ⟨some self, false,
        update (update S (.ext ()) (delimit l ++ rest)) s (g b :: S s)⟩ := by
      refine Ind.run ?_ v
      rw [hM]
      refine Ind.caseTop_of (o := some true) (by rw [hS']; rfl) (Ind.pop ?_)
      rw [hS', List.tail_cons]
      refine Ind.caseTop_of (o := some b) (by rw [update_self]; rfl) (Ind.pop ?_)
      rw [update_self, List.tail_cons, update_idem]
      refine Ind.push ?_
      rw [update_of_ne hs]
      exact ind_jump _ _
    obtain ⟨S', r₂, h₁, h₂, h₃⟩ := block_run hM hs rest l
      (update (update S (.ext ()) (delimit l ++ rest)) s (g b :: S s)) false
      (by rw [update_of_ne hs.symm, update_self])
    refine ⟨S', (r₁.trans r₂).of_eq (by simp; omega), h₁, ?_, fun s' h h' => ?_⟩
    · rw [h₂, update_self]; simp
    · rw [h₃ s' h h', update_of_ne h', update_of_ne h]

-- The component machine: move the three blocks of the input stack onto the input tape, tape `0`
-- and tape `1`, then run `tm` step for step.
private noncomputable abbrev runComp [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM (k + 2) Bool State) : Host.Comp where
  K := SK (k + 2) Unit
  Γ := SΓ fun _ => Bool
  L := State ⊕ Fin 5
  prog
    | .inl q => simStmt .inl (.inr 4) tm q
    | .inr 0 => pushS .ir none (pushS .il (some none) (jump (.inr 1)))
    | .inr 1 => blockStmt .ir (fun b => some (some b)) (.inr 1) (.inr 2)
    | .inr 2 => blockStmt (.wr 0) some (.inr 2) (.inr 3)
    | .inr 3 => blockStmt (.wr 1) some (.inr 3) (.inl tm.q₀)
    | .inr 4 => .halt
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := by simp

-- The input of the component machine for the start configuration with input `x`, catalytic content
-- `τ` and random bits `ρ`. The words are reversed because `block_run` reverses each block.
private def startWord (x τ ρ : List Bool) : List Bool :=
  delimit x.reverse ++ (delimit τ.reverse ++ delimit ρ.reverse)

-- With the head at the start of a word, the cells to the right of the head hold the word.
private theorem tapeRep_word (w : List Bool) : TapeRep [] (w.map some) (tapeOfList w) 0 where
  right j := by
    rw [zero_add, tapeOfList_ofNat, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[j]? <;> rfl
  left j := by
    rw [show (0 : ℤ) - 1 - j = Int.negSucc j by omega]
    simp

-- If `tm` is halted after `|ρ|` steps, then the component machine reaches its last label within
-- linear time, with the output of `tm`, reversed, on its output stack.
private theorem runComp_run [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM (k + 2) Bool State) (x τ ρ : List Bool)
    (h : (tm.runFrom (randomizedStart tm.q₀ x τ ρ) ρ.length).Halted) :
    ∃ v S', RunLe (runComp tm).prog ((startWord x τ ρ).length + 1)
      ⟨some (.inr 0), false, update (fun _ => []) (.ext ()) (startWord x τ ρ)⟩
      ⟨some (.inr 4), v, S'⟩ ∧
        S' .out = (tm.runFrom (randomizedStart tm.q₀ x τ ρ) ρ.length).output.reverse := by
  set S₀ : LStk k := update (fun _ => []) (.ext ()) (startWord x τ ρ) with hS₀
  have h₀ : ∀ s, s ≠ .ext () → S₀ s = [] := fun s hs => by rw [hS₀, update_of_ne hs]
  set S₁ : LStk k := update (update S₀ .ir [none]) .il [some none] with hS₁
  have r₁ : Run (runComp tm).prog 1 ⟨some (.inr 0), false, S₀⟩ ⟨some (.inr 1), false, S₁⟩ := by
    refine Ind.run (Ind.push (Ind.push ?_)) false
    rw [h₀ .ir (by simp), update_of_ne (by simp), h₀ .il (by simp)]
    exact ind_jump _ _
  obtain ⟨S₂, r₂, h₂e, h₂s, h₂f⟩ := block_run (M := (runComp tm).prog) (self := .inr 1)
    (next := .inr 2) rfl (by simp) (delimit τ.reverse ++ delimit ρ.reverse) x.reverse S₁ false
    (by rw [hS₁, update_of_ne (by simp), update_of_ne (by simp), hS₀, update_self]; rfl)
  obtain ⟨S₃, r₃, h₃e, h₃s, h₃f⟩ := block_run (M := (runComp tm).prog) (self := .inr 2)
    (next := .inr 3) rfl (by simp) (delimit ρ.reverse) τ.reverse S₂ false h₂e
  obtain ⟨S₄, r₄, -, h₄s, h₄f⟩ := block_run (M := (runComp tm).prog) (self := .inr 3)
    (next := .inl tm.q₀) rfl (by simp) [] ρ.reverse S₃ false (by rw [h₃e, List.append_nil])
  have h₁ : ∀ s, s ≠ .ext () → s ≠ .ir → s ≠ .il → S₁ s = [] := fun s h h' h'' => by
    rw [hS₁, update_of_ne h'', update_of_ne h', h₀ s h]
  have hwl : ∀ i, S₄ (.wl i) = [] := fun i => by
    rw [h₄f _ (by simp) (by simp), h₃f _ (by simp) (by simp), h₂f _ (by simp) (by simp),
      h₁ _ (by simp) (by simp) (by simp)]
  have hwr : ∀ i, S₄ (.wr i) =
      ((Fin.cons τ (Fin.cons ρ fun _ => []) : Fin (k + 2) → List Bool) i).map some := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · rw [h₄f _ (by simp) (by simp), h₃s, h₂f _ (by simp) (by simp),
        h₁ _ (by simp) (by simp) (by simp)]
      simp
    · change S₄ (.wr 1) = ρ.map some
      rw [h₄s, h₃f _ (by simp) (by simp), h₂f _ (by simp) (by simp),
        h₁ _ (by simp) (by simp) (by simp)]
      simp
    · rw [h₄f _ (by simp) (by simp [Fin.ext_iff]), h₃f _ (by simp) (by simp [Fin.ext_iff]),
        h₂f _ (by simp) (by simp), h₁ _ (by simp) (by simp) (by simp)]
      simp
  have hrep : Rep (randomizedStart tm.q₀ x τ ρ) S₄ := by
    refine ⟨?_, ?_, fun i => ?_, ?_⟩
    · rw [h₄f _ (by simp) (by simp), h₃f _ (by simp) (by simp), h₂f _ (by simp) (by simp), hS₁,
        update_self]
      rfl
    · rw [h₄f _ (by simp) (by simp), h₃f _ (by simp) (by simp), h₂s, hS₁,
        update_of_ne (by simp), update_self, List.map_reverse, List.reverse_reverse]
      rfl
    · rw [hwl, hwr]
      exact tapeRep_word _
    · rw [h₄f _ (by simp) (by simp), h₃f _ (by simp) (by simp), h₂f _ (by simp) (by simp),
        h₁ _ (by simp) (by simp) (by simp)]
      rfl
  obtain ⟨m, hm, S₅, h₅, -, -, r₅⟩ := sim_run (M := (runComp tm).prog) (ι := .inl)
    (exit := .inr 4) tm (fun _ => rfl) ρ.length _ S₄ hrep h
  refine ⟨false, S₅, ⟨_, ?_, (((r₁.trans r₂).trans r₃).trans r₄).trans r₅⟩, h₅.out⟩
  simp only [startWord, List.length_append, length_delimit, List.length_reverse]
  omega

-- If `tm` is always halted after `|ρ|` steps, then its output is a polynomial-time function of the
-- data from which the three words of the start configuration are computed in polynomial time.
private theorem polyRunOutput {α : Type} [BitstringEncoding α] [Decodable α] [Finite State]
    (tm : MultiTapeTM (k + 2) Bool State) {x τ ρ : α → List Bool} (hx : IsPolyTime x)
    (hτ : IsPolyTime τ) (hρ : IsPolyTime ρ)
    (h : ∀ a, (tm.runFrom (randomizedStart tm.q₀ (x a) (τ a) (ρ a)) (ρ a).length).Halted) :
    IsPolyTime fun a =>
      (tm.runFrom (randomizedStart tm.q₀ (x a) (τ a) (ρ a)) (ρ a).length).output.reverse := by
  classical
  let := Fintype.ofFinite State
  have hw : IsPolyTime fun a => startWord (x a) (τ a) (ρ a) :=
    polyListAppend ((polyListReverse hx).comp polyDelimit)
      (polyListAppend ((polyListReverse hτ).comp polyDelimit)
        ((polyListReverse hρ).comp polyDelimit))
  obtain ⟨m₁⟩ := hw
  obtain ⟨m₂⟩ := tm2ComputableInPolyTime_comp m₁ DenseSAT.DecodeBits.computable
  let m₃ : TM2ComputableInPolyTime (bitEncode (α := α))
      (fun a => startWord (x a) (τ a) (ρ a)) id := { m₂ with outputsFun := m₂.outputsFun }
  let m₄ : TM2ComputableInPolyTime (fun a => startWord (x a) (τ a) (ρ a))
      (fun l : List Bool => l) fun a =>
        (tm.runFrom (randomizedStart tm.q₀ (x a) (τ a) (ρ a)) (ρ a).length).output.reverse :=
    { tm := Host.rtm (runComp tm) (.ext ()) .out id (.inr 0) (.inr 4)
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Host.rtime (runComp tm) (.ext ()) .out id (.inr 0) (.inr 4) (Polynomial.X + 1)
      outputsFun := fun a => Classical.choice <| by
        let w := List.map (Equiv.refl Bool).invFun (startWord (x a) (τ a) (ρ a))
        have hw : w = startWord (x a) (τ a) (ρ a) := List.map_id _
        obtain ⟨n, hn, hr⟩ := Host.rprog_run_at (c := runComp tm) (cX := .ext ()) (cO := .out)
          (gX := id) (start := .inr 0) (done := .inr 4) (Equiv.refl Bool)
          (tm.runFrom (randomizedStart tm.q₀ (x a) (τ a) (ρ a)) (ρ a).length).output.reverse
          (Polynomial.X + 1) rfl w (by
            obtain ⟨v, S', hr, hO⟩ := runComp_run tm (x a) (τ a) (ρ a) (h a)
            refine ⟨v, S', ?_, by simpa using hO⟩
            rw [List.map_id, hw]
            exact hr.mono (by simp))
        refine ⟨⟨⟨n, ?_⟩, hn.trans (by rw [hw])⟩⟩
        rw [Host.initList_eq, Option.map_some, Host.haltList_eq]
        exact hr }
  obtain ⟨m₅⟩ := tm2ComputableInPolyTime_comp m₃ m₄
  exact tm2ComputableInPolyTime_comp m₅ DenseSAT.EncodeBits.computable

/-! ### The verifiers -/

-- For a bit `b`, the problem `L x = b` has a one-sided-error verifier: run the machine from the
-- all-`false` catalytic content on the given random string, cut or padded to length `p(|x|)`, and
-- accept when the output is `[b]`.
private theorem mem_RP_of_zeroErrorDecides [Finite State] {tm : MultiTapeTM (k + 2) Bool State}
    {s : ℕ → ℕ} {d : ℕ} {p : Polynomial ℕ} {L : DecisionProblem}
    (h : ZeroErrorDecides tm s (fun n ↦ n ^ d) (fun n ↦ p.eval n) L) (b : Bool) :
    (fun x => L x == b) ∈ RP := by
  let τ : List Bool × List Bool → List Bool := fun q => List.replicate (q.1.length ^ d) false
  let ρ : List Bool × List Bool → List Bool := fun q =>
    (q.2 ++ List.replicate (p.eval q.1.length) false).take (p.eval q.1.length)
  let o : List Bool × List Bool → List Bool := fun q =>
    (tm.runFrom (randomizedStart tm.q₀ q.1 (τ q) (ρ q)) (ρ q).length).output
  have hρl : ∀ q, (ρ q).length = p.eval q.1.length := fun q => by simp [ρ]
  have hrun : ∀ q, RunsZeroError tm (s q.1.length) (q.1.length ^ d) q.1 (τ q) (ρ q) (ρ q).length
      (L q.1) := by
    intro q
    have hr : ∀ (n : ℕ) (l : List Bool), l.length = n → ∃ r : Fin n → Bool, List.ofFn r = l := by
      rintro _ l rfl
      exact ⟨l.get, List.ofFn_get l⟩
    obtain ⟨r, hr⟩ := hr _ (ρ q) (hρl q)
    have h' := (h q.1 fun _ => false).1 r
    rw [List.ofFn_const, hr] at h'
    rw [hρl q]
    exact h'
  have hx : IsPolyTime fun q : List Bool × List Bool => q.1 := polyFst isPolyTime_id
  have hrep : ∀ P : Polynomial ℕ, IsPolyTime fun q : List Bool × List Bool =>
      List.replicate (P.eval q.1.length) false := fun P =>
    hx.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize P)
  have hτ : IsPolyTime τ := by simpa using hrep (Polynomial.X ^ d)
  have hρ : IsPolyTime ρ := by
    simpa using polyListTake (polyListLength (hrep p))
      (polyListAppend (polySnd isPolyTime_id) (hrep p))
  have ho : IsPolyTime fun q => (o q).reverse :=
    polyRunOutput tm hx hτ hρ fun q => (hrun q).halted
  refine ⟨p, fun q => (o q).reverse.headD (!b) == b, ?_, fun x => ?_⟩
  · cases b
    · simpa using polyNot (polyListHeadD ho true)
    · simpa using polyListHeadD ho false
  have hρx : ∀ r : Fin (p.eval x.length) → Bool, ρ (x, List.ofFn r) = List.ofFn r := fun r =>
    List.take_left' (by simp)
  have hox : ∀ r : Fin (p.eval x.length) → Bool, o (x, List.ofFn r) = [L x] ∨
      o (x, List.ofFn r) = [] := fun r => (hrun (x, List.ofFn r)).answers
  have hbot : 2 * Set.ncard {r : Fin (p.eval x.length) → Bool | o (x, List.ofFn r) = []} ≤
      2 ^ p.eval x.length := by
    simpa only [o, τ, hρx, List.length_ofFn, List.ofFn_const] using (h x fun _ => false).2
  constructor
  · intro hL
    have hL' : L x = b := by simpa using hL
    have hset : {r : Fin (p.eval x.length) → Bool |
        ((o (x, List.ofFn r)).reverse.headD (!b) == b) = true} =
        {r | o (x, List.ofFn r) = []}ᶜ := by
      ext r
      rcases hox r with hr | hr <;> simp [hr, hL']
    have hc := Set.ncard_add_ncard_compl {r : Fin (p.eval x.length) → Bool |
      o (x, List.ofFn r) = []}
    have hcard : Nat.card (Fin (p.eval x.length) → Bool) = 2 ^ p.eval x.length := by simp
    rw [hset]
    omega
  · intro hL
    have hL' : L x ≠ b := by simpa using hL
    rw [Set.ncard_eq_zero]
    ext r
    rcases hox r with hr | hr <;> simp [hr, hL']

end Simulation

/-- **CZPLP is contained in ZPP.** Every decision problem in $\mathsf{CZPLP}$ lies in
$\mathsf{ZPP} = \mathsf{RP} \cap \mathsf{coRP}$: $\mathsf{CZPLP} \subseteq \mathsf{ZPP}$. Here
$\mathsf{RP}$ and $\mathsf{coRP}$ are defined by verifiers that run in polynomial time on
Mathlib's multi-stack Turing machines, while $\mathsf{CZPLP}$ is defined on CSLib's multi-tape
Turing machines.

Source: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space:
Capturing Randomness and Time via Compression*, STOC (2025), doi:10.1145/3717823.3718112 (the
version read), §1.3, after Theorem 1.7 (p. 555). -/
theorem czplp_subset_zpp : CZPLP ⊆ ZPP := by
  rintro L ⟨d, p, k, State, _, tm, h⟩
  refine ⟨by simpa using mem_RP_of_zeroErrorDecides h true, ?_⟩
  have hc : Lᶜ = fun x => L x == false := by
    funext x
    cases hx : L x <;> simp [hx]
  rw [mem_coRP, hc]
  exact mem_RP_of_zeroErrorDecides h false

end Cslib.CatalyticLogspaceWanted
