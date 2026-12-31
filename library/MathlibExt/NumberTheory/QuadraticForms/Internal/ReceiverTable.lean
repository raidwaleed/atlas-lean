/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReceiverCertificate

/-!
# Representatives of the receiving ternary forms

The first matrix of each list is the original ternary form. For each reduced candidate
in the order of `TernaryData.candidates`, we give an integral change of basis into the list
or a radical vector and two moduli excluding it. The kernel checks the data
against the same candidate enumeration for which the completeness lemma is proved.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Receiver

/- A ternary step, its possible receiving forms and their classification witnesses. -/
structure Entry where
  /- Ternary step of the escalation. -/
  stage : Stage
  /- The representatives other than the starting form. -/
  others : List (Matrix (Fin 3) (Fin 3) ℤ)
  /- One check per reduced candidate. -/
  cert : List Witness

/- The full list of representatives, including the starting form. -/
def Entry.family (e : Entry) := e.stage.T :: e.others

/- The Boolean check on a single classification row. -/
def Entry.check (e : Entry) : Bool := classified e.stage.T e.family e.cert

/- Classification data for the ternary step of index 0. -/
def entry0 : Entry :=
  ⟨stage0, [],
   [.change 0 !![-1,0,0; 0,-1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 1. -/
def entry1 : Entry :=
  ⟨stage1, [],
   [.change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩]⟩

/- Classification data for the ternary step of index 2. -/
def entry2 : Entry :=
  ⟨stage2, [],
   [.change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,1,1]⟩,
    .reject ⟨2, 2, ![0,1,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩]⟩

/- Classification data for the ternary step of index 3. -/
def entry3 : Entry :=
  ⟨stage3, [],
   [.change 0 !![-1,0,0; 0,-1,-1; 0,-1,0],
    .change 0 !![-1,0,0; 0,-1,-1; 0,0,1],
    .change 0 !![0,-1,-1; -1,0,0; 0,0,1],
    .change 0 !![0,-1,-1; 0,0,1; -1,0,0]]⟩

/- Classification data for the ternary step of index 4. -/
def entry4 : Entry :=
  ⟨stage4, [],
   [.change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 0 !![0,-1,0; -1,0,0; 0,0,1]]⟩

/- Classification data for the ternary step of index 5. -/
def entry5 : Entry :=
  ⟨stage5, [!![2,-1,1; -1,2,-1; 1,-1,8]],
   [.change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 0 !![0,-1,0; -1,0,0; 0,0,1],
    .change 1 !![-1,0,0; 0,1,-1; 0,0,-1],
    .change 1 !![-1,0,0; 0,1,-1; 0,0,1],
    .change 1 !![-1,0,-1; 0,1,0; 0,0,1],
    .change 1 !![-1,0,0; 0,1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 6. -/
def entry6 : Entry :=
  ⟨stage6, [],
   [.change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,0; -1,0,1; 1,-1,-1],
    .change 0 !![-1,0,0; 0,0,1; 0,-1,0],
    .change 0 !![-1,0,0; 0,0,1; 0,-1,-1],
    .change 0 !![-1,-1,0; 0,1,0; 0,1,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,1,1]]⟩

/- Classification data for the ternary step of index 7. -/
def entry7 : Entry :=
  ⟨stage7, [],
   [.change 0 !![-1,0,0; 0,-1,1; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .reject ⟨4, 2, ![1,3,2]⟩,
    .reject ⟨4, 2, ![1,3,2]⟩,
    .reject ⟨4, 2, ![1,3,2]⟩,
    .reject ⟨4, 2, ![1,3,2]⟩,
    .reject ⟨4, 2, ![1,3,2]⟩,
    .reject ⟨4, 2, ![1,3,2]⟩]⟩

/- Classification data for the ternary step of index 8. -/
def entry8 : Entry :=
  ⟨stage8, [],
   [.reject ⟨2, 2, ![1,0,1]⟩,
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .reject ⟨2, 2, ![1,0,0]⟩,
    .reject ⟨2, 2, ![1,0,0]⟩,
    .reject ⟨2, 2, ![1,0,0]⟩,
    .reject ⟨2, 2, ![1,0,0]⟩,
    .reject ⟨2, 2, ![1,0,0]⟩,
    .reject ⟨2, 2, ![1,0,0]⟩]⟩

/- Classification data for the ternary step of index 9. -/
def entry9 : Entry :=
  ⟨stage9, [],
   [.reject ⟨3, 3, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩]⟩

/- Classification data for the ternary step of index 10. -/
def entry10 : Entry :=
  ⟨stage10, [],
   [.reject ⟨2, 2, ![1,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![1,0,0]⟩,
    .reject ⟨2, 2, ![1,0,0]⟩,
    .reject ⟨2, 2, ![1,0,0]⟩]⟩

/- Classification data for the ternary step of index 11. -/
def entry11 : Entry :=
  ⟨stage11, [],
   [.reject ⟨4, 2, ![0,1,2]⟩,
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨4, 2, ![0,1,2]⟩,
    .reject ⟨4, 2, ![0,1,2]⟩,
    .reject ⟨4, 2, ![0,1,2]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩]⟩

/- Classification data for the ternary step of index 12. -/
def entry12 : Entry :=
  ⟨stage12, [!![2,0,0; 0,2,1; 0,1,12],
    !![2,1,1; 1,2,0; 1,0,16]],
   [.change 1 !![-1,0,0; 0,-1,-1; 0,0,-1],
    .change 1 !![-1,0,0; 0,-1,-1; 0,0,1],
    .change 1 !![0,-1,-1; -1,0,0; 0,0,1],
    .change 2 !![-1,-1,0; 0,1,-1; 0,0,-1],
    .change 2 !![-1,-1,0; 0,1,-1; 0,0,1],
    .change 2 !![-1,-1,-1; 0,1,0; 0,0,1],
    .change 2 !![-1,-1,0; 0,1,0; 0,0,-1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 13. -/
def entry13 : Entry :=
  ⟨stage13, [!![2,1,-1; 1,4,1; -1,1,10],
    !![2,0,0; 0,2,-1; 0,-1,16]],
   [.change 2 !![-1,0,0; 0,-1,0; 0,0,-1],
    .change 2 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 2 !![0,-1,0; -1,0,0; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .change 1 !![-1,-1,0; 0,1,1; 0,0,1],
    .change 1 !![-1,-1,0; 0,1,1; 0,0,-1],
    .change 1 !![-1,-1,1; 0,1,0; 0,0,-1],
    .change 1 !![-1,-1,0; 0,1,0; 0,0,1]]⟩

/- Classification data for the ternary step of index 14. -/
def entry14 : Entry :=
  ⟨stage14, [!![2,-1,-1; -1,6,2; -1,2,8]],
   [.reject ⟨3, 3, ![0,1,2]⟩,
    .reject ⟨3, 3, ![0,1,2]⟩,
    .reject ⟨3, 3, ![0,1,2]⟩,
    .reject ⟨3, 3, ![0,1,2]⟩,
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .reject ⟨3, 3, ![0,1,2]⟩,
    .reject ⟨3, 3, ![0,1,2]⟩,
    .change 1 !![-1,0,1; 0,1,0; 0,0,-1],
    .change 1 !![-1,0,0; 0,1,0; 0,0,1]]⟩

/- Classification data for the ternary step of index 15. -/
def entry15 : Entry :=
  ⟨stage15, [!![2,-1,0; -1,2,0; 0,0,10]],
   [.reject ⟨3, 3, ![0,1,2]⟩,
    .reject ⟨3, 3, ![0,1,2]⟩,
    .reject ⟨3, 3, ![0,1,2]⟩,
    .change 1 !![-1,0,0; 0,1,0; 0,0,-1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 16. -/
def entry16 : Entry :=
  ⟨stage16, [!![2,0,0; 0,2,0; 0,0,14]],
   [.change 1 !![-1,0,0; 0,-1,0; 0,0,-1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,1,0]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩]⟩

/- Classification data for the ternary step of index 17. -/
def entry17 : Entry :=
  ⟨stage17, [],
   [.reject ⟨9, 3, ![0,1,2]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .reject ⟨3, 3, ![0,1,2]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨2, 2, ![0,0,1]⟩,
    .reject ⟨9, 3, ![0,1,2]⟩]⟩

/- Classification data for the ternary step of index 18. -/
def entry18 : Entry :=
  ⟨stage18, [],
   [.reject ⟨3, 3, ![1,1,0]⟩,
    .reject ⟨3, 3, ![1,1,0]⟩,
    .change 0 !![-1,-1,0; 0,1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 19. -/
def entry19 : Entry :=
  ⟨stage19, [],
   [.reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩]⟩

/- Classification data for the ternary step of index 20. -/
def entry20 : Entry :=
  ⟨stage20, [!![2,1,-1; 1,2,0; -1,0,26]],
   [.reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .change 1 !![-1,-1,0; 0,1,1; 0,0,1],
    .change 1 !![-1,-1,0; 0,1,1; 0,0,-1],
    .change 1 !![-1,-1,1; 0,1,0; 0,0,-1],
    .change 1 !![-1,-1,0; 0,1,0; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩,
    .reject ⟨4, 2, ![0,1,0]⟩]⟩

/- Classification data for the ternary step of index 21. -/
def entry21 : Entry :=
  ⟨stage21, [],
   [.change 0 !![-1,0,-1; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .change 0 !![-1,0,-1; 0,0,1; 0,-1,0],
    .change 0 !![-1,0,0; 0,0,-1; 0,-1,0]]⟩

/- Classification data for the ternary step of index 22. -/
def entry22 : Entry :=
  ⟨stage22, [!![2,-1,0; -1,6,-2; 0,-2,6],
    !![2,1,1; 1,2,0; 1,0,20]],
   [.change 2 !![-1,-1,0; 0,1,-1; 0,0,-1],
    .change 2 !![-1,-1,0; 0,1,-1; 0,0,1],
    .change 2 !![-1,-1,-1; 0,1,0; 0,0,1],
    .change 2 !![-1,-1,0; 0,1,0; 0,0,-1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,1; 0,-1,0; 0,0,-1],
    .change 1 !![-1,0,0; 0,0,1; 0,1,0],
    .change 1 !![-1,0,0; 0,0,-1; 0,1,0],
    .change 1 !![-1,0,0; 0,1,0; 0,0,1],
    .change 1 !![-1,0,0; 0,1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 23. -/
def entry23 : Entry :=
  ⟨stage23, [],
   [.reject ⟨3, 3, ![1,2,1]⟩,
    .change 0 !![-1,0,-1; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,-1],
    .reject ⟨3, 3, ![1,2,1]⟩]⟩

/- Classification data for the ternary step of index 24. -/
def entry24 : Entry :=
  ⟨stage24, [!![4,-1,-2; -1,4,1; -2,1,6]],
   [.change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,1; 0,-1,0; 0,0,-1],
    .change 1 !![0,1,0; -1,0,1; 0,0,1],
    .change 1 !![0,1,0; -1,0,1; 0,0,-1],
    .change 1 !![0,1,0; -1,0,0; 0,0,1],
    .change 1 !![-1,0,1; 0,1,0; 0,0,-1],
    .change 1 !![-1,0,0; 0,1,0; 0,0,1]]⟩

/- Classification data for the ternary step of index 25. -/
def entry25 : Entry :=
  ⟨stage25, [],
   [.reject ⟨9, 3, ![1,8,7]⟩,
    .reject ⟨9, 3, ![1,8,7]⟩,
    .reject ⟨9, 3, ![1,8,7]⟩,
    .change 0 !![-1,0,-1; 0,-1,1; 0,0,1],
    .change 0 !![-1,0,-1; 0,-1,0; 0,0,1],
    .reject ⟨3, 3, ![1,2,1]⟩,
    .reject ⟨3, 3, ![1,2,1]⟩,
    .reject ⟨3, 3, ![1,2,1]⟩,
    .reject ⟨3, 3, ![1,2,1]⟩,
    .reject ⟨3, 3, ![1,2,1]⟩,
    .reject ⟨3, 3, ![1,2,1]⟩]⟩

/- Classification data for the ternary step of index 26. -/
def entry26 : Entry :=
  ⟨stage26, [!![2,0,1; 0,2,1; 1,1,18]],
   [.change 1 !![-1,0,-1; 0,-1,0; 0,0,1],
    .change 1 !![-1,0,-1; 0,-1,-1; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,1; 0,0,1],
    .change 0 !![-1,0,0; 0,-1,0; 0,0,1],
    .reject ⟨4, 2, ![2,1,0]⟩,
    .reject ⟨4, 2, ![2,1,0]⟩,
    .reject ⟨4, 2, ![2,1,0]⟩,
    .reject ⟨4, 2, ![2,1,0]⟩,
    .reject ⟨4, 2, ![2,1,0]⟩,
    .reject ⟨4, 2, ![2,1,0]⟩]⟩

/- Classification data for the ternary step of index 27. -/
def entry27 : Entry :=
  ⟨stage27, [!![2,0,-1; 0,2,-1; -1,-1,8]],
   [.change 1 !![-1,0,0; 0,-1,1; 0,0,1],
    .change 1 !![-1,0,0; 0,-1,0; 0,0,1],
    .reject ⟨4, 2, ![0,0,1]⟩,
    .reject ⟨4, 2, ![0,0,1]⟩,
    .reject ⟨4, 2, ![0,0,1]⟩,
    .reject ⟨4, 2, ![0,0,1]⟩,
    .change 0 !![-1,0,0; 0,0,-1; 0,1,0],
    .change 0 !![-1,0,0; 0,1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 28. -/
def entry28 : Entry :=
  ⟨stage28, [!![2,-1,0; -1,2,0; 0,0,14]],
   [.change 1 !![-1,0,0; 0,1,0; 0,0,-1],
    .reject ⟨3, 3, ![0,0,1]⟩,
    .reject ⟨3, 3, ![0,0,1]⟩,
    .change 0 !![-1,0,0; 0,1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 29. -/
def entry29 : Entry :=
  ⟨stage29, [],
   [.reject ⟨2, 2, ![1,0,1]⟩,
    .reject ⟨8, 2, ![1,2,1]⟩,
    .reject ⟨8, 2, ![1,2,1]⟩,
    .reject ⟨8, 2, ![1,2,1]⟩,
    .reject ⟨8, 2, ![1,2,1]⟩,
    .reject ⟨4, 2, ![1,2,1]⟩,
    .reject ⟨4, 2, ![1,2,1]⟩,
    .change 0 !![-1,0,0; 0,1,0; 0,0,-1],
    .change 0 !![-1,0,0; 0,1,0; 0,0,1]]⟩

/- Classification data for the ternary step of index 30. -/
def entry30 : Entry :=
  ⟨stage30, [!![2,1,1; 1,2,0; 1,0,12]],
   [.change 1 !![-1,-1,0; 0,1,-1; 0,0,-1],
    .change 1 !![-1,-1,0; 0,1,-1; 0,0,1],
    .change 1 !![-1,-1,-1; 0,1,0; 0,0,1],
    .change 1 !![-1,-1,0; 0,1,0; 0,0,-1],
    .change 0 !![-1,0,1; 0,1,-1; 0,0,-1],
    .change 0 !![-1,0,1; 0,1,-1; 0,0,1],
    .change 0 !![-1,0,0; 0,1,0; 0,0,1],
    .change 0 !![-1,0,1; 0,1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 31. -/
def entry31 : Entry :=
  ⟨stage31, [],
   [.reject ⟨4, 2, ![1,3,3]⟩,
    .reject ⟨4, 2, ![1,3,3]⟩,
    .change 0 !![-1,0,1; 0,0,-1; 0,1,-1],
    .change 0 !![-1,0,1; 0,-1,0; 0,1,-1],
    .change 0 !![-1,0,1; 0,1,-1; 0,0,-1],
    .change 0 !![-1,0,1; 0,1,-1; 0,-1,0],
    .change 0 !![-1,0,0; 0,0,1; 0,1,0],
    .change 0 !![-1,0,1; 0,0,-1; 0,1,0]]⟩

/- Classification data for the ternary step of index 32. -/
def entry32 : Entry :=
  ⟨stage32, [],
   [.change 0 !![-1,0,1; 0,1,-1; 0,0,-1],
    .change 0 !![-1,0,1; 0,1,-1; 0,0,1],
    .change 0 !![-1,0,0; 0,1,0; 0,0,1],
    .change 0 !![-1,0,1; 0,1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 33. -/
def entry33 : Entry :=
  ⟨stage33, [!![2,0,1; 0,2,0; 1,0,10]],
   [.change 1 !![0,-1,0; -1,0,-1; 0,0,-1],
    .change 1 !![0,-1,0; -1,0,-1; 0,0,1],
    .change 1 !![-1,0,-1; 0,-1,0; 0,0,1],
    .change 0 !![-1,0,0; 0,1,0; 0,0,1],
    .change 0 !![-1,0,1; 0,1,0; 0,0,-1]]⟩

/- Classification data for the ternary step of index 34. -/
def entry34 : Entry :=
  ⟨stage34, [],
   [.reject ⟨4, 2, ![1,1,3]⟩,
    .reject ⟨8, 2, ![1,5,3]⟩,
    .reject ⟨2, 2, ![1,1,1]⟩,
    .reject ⟨2, 2, ![1,1,1]⟩,
    .change 0 !![-1,0,-1; 0,0,1; 0,1,0],
    .change 0 !![-1,0,0; 0,0,-1; 0,1,0]]⟩

/- Classification rows in exactly the order of the ternary steps. -/
def entries : List Entry :=
  [entry0, entry1, entry2, entry3, entry4, entry5, entry6,
   entry7, entry8, entry9, entry10, entry11, entry12, entry13,
   entry14, entry15, entry16, entry17, entry18, entry19, entry20,
   entry21, entry22, entry23, entry24, entry25, entry26, entry27,
   entry28, entry29, entry30, entry31, entry32, entry33, entry34]

/- The classification covers all listed ternary steps. -/
theorem entries_stages : entries.map Entry.stage = stages := rfl

private theorem ok0 : entry0.check = true := by decide +kernel
private theorem ok1 : entry1.check = true := by decide +kernel
private theorem ok2 : entry2.check = true := by decide +kernel
private theorem ok3 : entry3.check = true := by decide +kernel
private theorem ok4 : entry4.check = true := by decide +kernel
private theorem ok5 : entry5.check = true := by decide +kernel
private theorem ok6 : entry6.check = true := by decide +kernel
private theorem ok7 : entry7.check = true := by decide +kernel
private theorem ok8 : entry8.check = true := by decide +kernel
private theorem ok9 : entry9.check = true := by decide +kernel
private theorem ok10 : entry10.check = true := by decide +kernel
private theorem ok11 : entry11.check = true := by decide +kernel
private theorem ok12 : entry12.check = true := by decide +kernel
private theorem ok13 : entry13.check = true := by decide +kernel
private theorem ok14 : entry14.check = true := by decide +kernel
private theorem ok15 : entry15.check = true := by decide +kernel
private theorem ok16 : entry16.check = true := by decide +kernel
private theorem ok17 : entry17.check = true := by decide +kernel
private theorem ok18 : entry18.check = true := by decide +kernel
private theorem ok19 : entry19.check = true := by decide +kernel
private theorem ok20 : entry20.check = true := by decide +kernel
private theorem ok21 : entry21.check = true := by decide +kernel
private theorem ok22 : entry22.check = true := by decide +kernel
private theorem ok23 : entry23.check = true := by decide +kernel
private theorem ok24 : entry24.check = true := by decide +kernel
private theorem ok25 : entry25.check = true := by decide +kernel
private theorem ok26 : entry26.check = true := by decide +kernel
private theorem ok27 : entry27.check = true := by decide +kernel
private theorem ok28 : entry28.check = true := by decide +kernel
private theorem ok29 : entry29.check = true := by decide +kernel
private theorem ok30 : entry30.check = true := by decide +kernel
private theorem ok31 : entry31.check = true := by decide +kernel
private theorem ok32 : entry32.check = true := by decide +kernel
private theorem ok33 : entry33.check = true := by decide +kernel
private theorem ok34 : entry34.check = true := by decide +kernel

/- Every entry specifies a verified classification. -/
theorem entries_checked {e : Entry} (he : e ∈ entries) : e.check = true := by
  have h : entries.all Entry.check = true := by
    simp only [entries, List.all_cons, List.all_nil, ok0, ok1, ok2, ok3, ok4, ok5, ok6,
      ok7, ok8, ok9, ok10, ok11, ok12, ok13,
      ok14, ok15, ok16, ok17, ok18, ok19, ok20,
      ok21, ok22, ok23, ok24, ok25, ok26, ok27,
      ok28, ok29, ok30, ok31, ok32, ok33, ok34, Bool.and_true]
  exact List.all_eq_true.mp h e he

end NumberTheory.QuadraticForms.Internal.Receiver
