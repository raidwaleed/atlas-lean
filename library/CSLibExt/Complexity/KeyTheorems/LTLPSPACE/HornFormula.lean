/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.Encoding
public import CSLibExt.Logics.LTL.Satisfiability
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.TokenScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierSpec
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst

/-!
# LTL formulas for propagation rules

Facts are named by lists of natural numbers. A propagation rule says that a fact holds at some
time, or at the next one, when all facts of a list hold at that time. A system of initial facts,
rules and one forbidden fact is written as an LTL formula, in polynomial time
(`polyHornFormula`), and the formula is satisfiable exactly when some sequence of sets of facts
obeys the system (`satisfiable_hornFormula`).

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.LTL Cslib.LTL.Word

set_option autoImplicit false

/-! ### Atoms named by codes -/

-- The atom for the fact named by a list of numbers.
private noncomputable def name (l : List ℕ) : ℕ := decodeNat (bitEncode l ++ [true])

private theorem name_injective : Function.Injective name := fun a b h => by
  have key (l : List ℕ) : encodeNat (name l) = bitEncode l ++ [true] :=
    (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mpr (.inr (by simp))
  have := (key a).symm.trans ((congrArg encodeNat h).trans (key b))
  simpa using congrArg (bitDecode (α := List ℕ)) (List.append_cancel_right this)

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

private theorem polyName : PolyRaw name := by
  obtain ⟨C, hC, hCe⟩ := polyCanonical_nat
  exact ⟨fun x => C (x ++ [true]), (polyAppend polyId (PHCollapse.polyConst _)).comp hC,
    fun l => hCe _ _ rfl⟩

/-! ### Conjunctions -/

private def conj {ι : Type} (f : ι → Formula ℕ) : List ι → Formula ℕ
  | [] => .top
  | d :: l => .and (f d) (conj f l)

private theorem tokens_conj {ι : Type} (f : ι → Formula ℕ) (l : List ι) :
    (conj f l).tokens = (l.flatMap fun d => Nat.pair 3 0 :: (f d).tokens) ++ [Nat.pair 1 0] := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [conj, Formula.tokens, ih]

private theorem satisfiesAt_conj {ι : Type} (f : ι → Formula ℕ) (l : List ι)
    (w : Cslib.ωSequence (Set ℕ)) (t : ℕ) :
    SatisfiesAt (fun s a => a ∈ s) w t (conj f l) ↔
      ∀ d ∈ l, SatisfiesAt (fun s a => a ∈ s) w t (f d) := by
  induction l with
  | nil => simp [conj, SatisfiesAt, Satisfies]
  | cons d l ih =>
    rw [List.forall_mem_cons, ← ih]
    exact Satisfies.and_iff

private theorem polyConj {h : α → List δ} {f : δ → Formula ℕ} (hh : PolyRaw h)
    (hf : PolyRaw fun d => (f d).tokens) : PolyRaw fun a => (conj f (h a)).tokens :=
  ((PolyRaw.listFlatMap (f := fun _ d => Nat.pair 3 0 :: (f d).tokens) hh
    ((PolyRaw.const _).cons (PolyRaw.snd.comp hf))).append (.const [Nat.pair 1 0])).congr
      fun a => (tokens_conj f (h a)).symm

/-! ### Rules -/

/-- **Propagation rules.** A rule $(P, f, c)$ consists of a list $P$ of facts, its premises, a
Boolean flag $f$ and a fact $c$, its conclusion, where a fact is a list of natural numbers. It is
read as follows: if all premises hold at a time $t$, then the conclusion holds at time $t + 1$ when
$f$ is true, and at time $t$ when $f$ is false. -/
public abbrev Rule := List (List ℕ) × (Bool × List ℕ)

private noncomputable def atom (l : List ℕ) : Formula ℕ := .atom (name l)

private noncomputable def ruleFormula (r : Rule) : Formula ℕ :=
  .not (.and (conj atom r.1) (.not (if r.2.1 then .next (atom r.2.2) else atom r.2.2)))

/-- **The LTL formula of a rule system.** Let a rule system consist of a list of initial facts, a
list of propagation rules and one forbidden fact, where facts are lists of natural numbers. Its LTL
formula, with atoms in $\mathbb{N}$, says that all initial facts hold at time $0$ and that at every
time all rules hold and the forbidden fact does not hold. Here each fact stands for one atom, under
a fixed injective numbering of the facts by natural numbers. -/
public noncomputable def hornFormula (p : List (List ℕ) × (List Rule × List ℕ)) : Formula ℕ :=
  .and (conj atom p.1) (.always (.and (conj ruleFormula p.2.1) (.not (atom p.2.2))))

private theorem polyAtom : PolyRaw fun l => (atom l).tokens :=
  (PolyRaw.natMul polyName polyName).singleton.congr fun l => by
    simp [atom, Formula.tokens, pair_zero]

private theorem polyRule : PolyRaw fun r => (ruleFormula r).tokens := by
  have h : PolyRaw fun r : Rule => (atom r.2.2).tokens := (PolyRaw.snd.comp .snd).comp polyAtom
  refine ((PolyRaw.const (Nat.pair 2 0)).cons ((PolyRaw.const (Nat.pair 3 0)).cons
    ((polyConj .fst polyAtom).append ((PolyRaw.const (Nat.pair 2 0)).cons
      ((PolyRaw.snd.comp .fst).ite ((PolyRaw.const (Nat.pair 4 0)).cons h) h))))).congr fun r => ?_
  rcases r with ⟨ps, _ | _, c⟩ <;> rfl

/-- **The formula of a rule system is built in polynomial time.** The map sending a rule system,
given by its list of initial facts, its list of propagation rules and its forbidden fact, to the
token list of its LTL formula is raw polynomial-time. -/
public theorem polyHornFormula : PolyRaw fun p => (hornFormula p).tokens := by
  have h : PolyRaw fun p : List (List ℕ) × (List Rule × List ℕ) => (atom p.2.2).tokens :=
    (PolyRaw.snd.comp .snd).comp polyAtom
  refine ((PolyRaw.const [Nat.pair 3 0]).append ((polyConj .fst polyAtom).append
    ((PolyRaw.const [Nat.pair 2 0, Nat.pair 5 0, Nat.pair 1 0, Nat.pair 2 0, Nat.pair 3 0]).append
      ((polyConj (PolyRaw.snd.comp .fst) polyRule).append
        ((PolyRaw.const [Nat.pair 2 0]).append h))))).congr fun p => ?_
  simp [hornFormula, Formula.always, Formula.eventually, Formula.tokens]

private theorem satisfiesAt_atom' (w : Cslib.ωSequence (Set ℕ)) (t : ℕ) (l : List ℕ) :
    SatisfiesAt (fun s a => a ∈ s) w t (atom l) ↔ name l ∈ w t := satisfiesAt_atom

private theorem satisfiesAt_rule (w : Cslib.ωSequence (Set ℕ)) (t : ℕ) (r : Rule) :
    SatisfiesAt (fun s a => a ∈ s) w t (ruleFormula r) ↔
      ((∀ l ∈ r.1, name l ∈ w t) → name r.2.2 ∈ w (if r.2.1 then t + 1 else t)) := by
  have h₁ := satisfiesAt_conj atom r.1 w t
  simp only [satisfiesAt_atom'] at h₁
  have h₂ : SatisfiesAt (fun s a => a ∈ s) w t
      (if r.2.1 then .next (atom r.2.2) else atom r.2.2) ↔
        name r.2.2 ∈ w (if r.2.1 then t + 1 else t) := by
    split
    · exact satisfiesAt_next.trans (satisfiesAt_atom' _ _ _)
    · exact satisfiesAt_atom' _ _ _
  rw [← h₁, ← h₂]
  simp only [ruleFormula, SatisfiesAt, Satisfies.not_iff, Satisfies.and_iff]
  tauto

/-- **Satisfiability of the formula of a rule system.** Let $I$ be a list of initial facts, $R$ a
list of propagation rules and $z$ a forbidden fact. Some infinite word over sets of atoms satisfies
the LTL formula of this rule system if and only if there are sets of facts $N_0, N_1, \dots$ such
that $N_0$ contains every fact of $I$ and, for every $t \in \mathbb{N}$, $z \notin N_t$ and every
rule $(P, f, c)$ of $R$ whose premises $P$ all lie in $N_t$ has its conclusion $c$ in $N_{t+1}$ when
$f$ is true, and in $N_t$ when $f$ is false.

Source: derived here. -/
public theorem satisfiable_hornFormula {I : List (List ℕ)} {R : List Rule} {bad : List ℕ} :
    Satisfiable (fun (s : Set ℕ) a => a ∈ s) (hornFormula (I, (R, bad))) ↔
      ∃ N : ℕ → Set (List ℕ), (∀ l ∈ I, l ∈ N 0) ∧ ∀ t,
        (∀ r ∈ R, (∀ l ∈ r.1, l ∈ N t) → r.2.2 ∈ N (if r.2.1 then t + 1 else t)) ∧
          bad ∉ N t := by
  have key (w : Cslib.ωSequence (Set ℕ)) :
      Satisfies (fun (s : Set ℕ) a => a ∈ s) w (hornFormula (I, (R, bad))) ↔
        (∀ l ∈ I, name l ∈ w 0) ∧ ∀ t, (∀ r ∈ R, (∀ l ∈ r.1, name l ∈ w t) →
          name r.2.2 ∈ w (if r.2.1 then t + 1 else t)) ∧ name bad ∉ w t := by
    rw [hornFormula, Satisfies.and_iff, Satisfies.always_iff, ← satisfiesAt_zero, satisfiesAt_conj]
    simp only [SatisfiesAt, Satisfies.and_iff, Satisfies.not_iff]
    simp only [satisfies_drop, satisfiesAt_conj, satisfiesAt_rule, satisfiesAt_atom']
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨h₁, h₂⟩ := (key w).mp hw
    exact ⟨fun t => {l | name l ∈ w t}, h₁, h₂⟩
  · rintro ⟨N, h₁, h₂⟩
    have hN (l : List ℕ) (t : ℕ) : name l ∈ name '' N t ↔ l ∈ N t :=
      name_injective.mem_set_image
    refine ⟨⟨fun t => name '' N t⟩, (key _).mpr ?_⟩
    simpa only [Cslib.ωSequence.get_fun, hN] using And.intro h₁ h₂

end MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
