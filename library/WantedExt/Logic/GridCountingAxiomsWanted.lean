/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Semantics

public section

namespace WantedExt.Logic.GridCountingAxiomsWanted

universe u

/-- **Counting axioms for grid encodings.** In the relational language with ternary
symbol $R$ and unary symbol $E$, the sentence $\eta$ is the right-associated
conjunction of the following seven sentences, in order:

1. $\exists x\,E(x)$.
2. $\forall x\,\exists^{=1}y\,\exists z\,(R(x,y,z)\land(E(x)\leftrightarrow E(y)))$.
3. $\forall x\,\exists^{=1}y\,\exists z\,(R(x,y,z)\land(E(x)\leftrightarrow\neg E(y)))$.
4. $\forall x\,\exists^{=1}z\,\exists y\,R(x,y,z)$.
5. $\forall x\,\forall y\,\forall z\,(R(x,y,z)\to(E(x)\leftrightarrow\neg E(z)))$.
6. $\forall x\,\exists^{=1}y\,\exists z\,((E(x)\leftrightarrow E(y))\land(R(z,x,y)\lor R(x,y,z)))$.
7. $\forall x\,\exists^{=1}y\,\exists z\,((E(x)\leftrightarrow\neg E(y))\land
   (R(z,x,y)\lor R(x,y,z)))$.

On a nonempty domain, $\exists^{=1}u\,\varphi(u)$ requires exactly one value of $u$
to satisfy $\varphi$. If $\varphi$ itself asks for a witness, each candidate for $u$
is tested with its own witness. Distinct variable symbols need not take distinct values.

Source: E. Kieroński and A. Kuusisto, “Complexity and Expressivity of Uniform
One-Dimensional Fragment with Equality,” MFCS 2014, Part I, LNCS 8634 (2014),
doi:10.1007/978-3-662-44522-8_31; arXiv:1409.0731v1, §5, p. 15, (7)–(13). -/
def_wanted η :
    let L : FirstOrder.Language.{0, 0} :=
      { Functions := fun _ => Empty
        Relations := fun
          | 1 => Unit
          | 3 => Unit
          | _ => Empty }
    let Body (n : ℕ) := L.BoundedFormula Empty n
    let slot {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) := .var (.inr i)
    let relationAt {n : ℕ} (k : ℕ) (r : L.Relations k)
        (ts : Fin k → L.Term (Empty ⊕ Fin n)) : Body n := .rel r ts
    let marked {n : ℕ} (x : Fin n) : Body n :=
      relationAt 1 () (fun _ => slot x)
    let triple {n : ℕ} (x y z : Fin n) : Body n :=
      relationAt 3 () ![slot x, slot y, slot z]
    let markTest {n : ℕ} (negateSecond : Bool) (x y : Fin n) : Body n :=
      let p := marked x
      let q := if negateSecond then (marked y).imp .falsum else marked y
      (p.imp q) ⊓ (q.imp p)
    -- Count the second argument. Each candidate has a separately bound witness.
    let countSecond (p : {n : ℕ} → Fin n → Fin n → Fin n → Body n) : Body 0 :=
      let existence : Body 1 := (p (n := 3) 0 1 2).ex.ex
      let firstCandidate : Body 3 := (p (n := 4) 0 1 3).ex
      let secondCandidate : Body 3 := (p (n := 4) 0 2 3).ex
      let equalCandidates : Body 3 := .equal (slot 1) (slot 2)
      let uniqueness : Body 1 :=
        (firstCandidate.imp (secondCandidate.imp equalCandidates)).all.all
      (existence ⊓ uniqueness).all
    let c₁ : Body 0 := (marked (n := 1) 0).ex
    let c₂ := countSecond (fun {_} x y z => triple x y z ⊓ markTest false x y)
    let c₃ := countSecond (fun {_} x y z => triple x y z ⊓ markTest true x y)
    let c₄ := countSecond (fun {_} x z y => triple x y z)
    let c₅ : Body 0 := ((triple (n := 3) 0 1 2).imp (markTest true 0 2)).all.all.all
    let c₆ := countSecond (fun {_} x y z => markTest false x y ⊓ (triple z x y ⊔ triple x y z))
    let c₇ := countSecond (fun {_} x y z => markTest true x y ⊓ (triple z x y ⊔ triple x y z))
    let clauses : L.Sentence := c₁ ⊓ (c₂ ⊓ (c₃ ⊓ (c₄ ⊓ (c₅ ⊓ (c₆ ⊓ c₇)))))
    { s : L.Sentence //
      s = clauses ∧
      ∀ (D : Type u) [Nonempty D] [I : L.Structure D],
        let E : D → Prop := fun x =>
          @FirstOrder.Language.Structure.RelMap L D I 1 () (fun _ => x)
        let R : D → D → D → Prop := fun x y z =>
          @FirstOrder.Language.Structure.RelMap L D I 3 () ![x, y, z]
        FirstOrder.Language.Sentence.Realize (M := D) s ↔
          (∃ x : D, E x) ∧
          (∀ x : D, ∃! y : D, ∃ z : D, R x y z ∧ (E x ↔ E y)) ∧
          (∀ x : D, ∃! y : D, ∃ z : D, R x y z ∧ (E x ↔ ¬ E y)) ∧
          (∀ x : D, ∃! z : D, ∃ y : D, R x y z) ∧
          (∀ x y z : D, R x y z → (E x ↔ ¬ E z)) ∧
          (∀ x : D, ∃! y : D, ∃ z : D, (E x ↔ E y) ∧ (R z x y ∨ R x y z)) ∧
          (∀ x : D, ∃! y : D, ∃ z : D, (E x ↔ ¬ E y) ∧ (R z x y ∨ R x y z)) }

end WantedExt.Logic.GridCountingAxiomsWanted
