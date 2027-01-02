/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalShear
public import MathlibExt.NumberTheory.QuadraticForms.Internal.PeriodicMask
import Mathlib.Tactic.Ring

/-!
# Local masks for the fourth coordinate

Local data are indexed first by the ternary stage and then by the three pairings with
the fourth generator. They are shared by all last diagonal entries with these pairings.
For a given last coordinate the accepted targets form a periodic set at each prime.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

local notation "Vec3" => Fin 3 → ℤ
local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ

/- A single linear change and the local table to which it refers. -/
structure Branch where
  /- The translated local residue table. -/
  table : LocalTable
  /- Translation, scale and reduced period. -/
  change : Shear

namespace Branch

/- A translated mask for all the targets in a given period. -/
def mask (B : Branch) (A : Extension) (w : ℤ) (width : ℕ) : ℕ :=
  let C := B.change
  let z := w / C.h
  if C.h ∣ w ∧ C.unit B.table z = true ∧ C.r ∣ width then
    Mask.shift B.table.mask C.r (-(C.cost A * z ^ 2)) width
  else 0

/- The bit obtained by reducing the target modulo a multiple of the local period gives
a local solution even for targets outside that range. -/
theorem mask_sound {B : Branch} [Fact B.table.p.Prime] {A : Extension}
    (hl : B.table.check A.T = true) (hs : A.T.IsSymm)
    (hc : B.change.check B.table A.T A.b = true) {w : ℤ} {width m : ℕ}
    (h : (B.mask A w width).testBit (m % width) = true) : A.solubleAt B.table.p m w := by
  let C := B.change
  let z := w / C.h
  have hr : 0 < C.r := by
    simp only [Shear.check, LocalTable.periodic, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1.2.1
  simp only [mask] at h
  split at h
  next hh =>
    obtain ⟨hd, hu, hm⟩ := hh
    have he : C.h * z = w := Int.mul_ediv_cancel' hd
    have ha := Mask.of_shift hr h
    have hres : ((m % width : ℕ) : ℤ) + -(C.cost A * z ^ 2) ≡
        (m : ℤ) - C.cost A * z ^ 2 [ZMOD (C.r : ℤ)] := by
      rw [sub_eq_add_neg]
      exact (Int.natCast_modEq_iff.mpr ((Nat.mod_modEq m width).of_dvd hm)).add_right _
    rw [show (((m % width : ℕ) : ℤ) + -(C.cost A * z ^ 2)) % C.r =
      ((m : ℤ) - C.cost A * z ^ 2) % C.r from hres] at ha
    have hh' : C.hit B.table A m z = true := by
      rw [Shear.hit, Bool.and_eq_true]
      exact ⟨hu, ha⟩
    have hsol := Shear.soluble hl hs hc hh'
    rwa [he] at hsol
  next => simp at h

/- Extract a translation from a compact record. -/
def decode (tables : List LocalTable) (n : ℕ) : Branch :=
  let i := n % 32
  let t := tables[i]?.getD ⟨0, 0, 0, 0, 0, 0⟩
  let x := ((n >>> 28) % 2048 : ℕ)
  let y := ((n >>> 39) % 2048 : ℕ)
  let z := ((n >>> 50) % 2048 : ℕ)
  ⟨t, ⟨(n >>> 5) % 64, ![(x : ℤ), (y : ℤ), (z : ℤ)], (n >>> 11) % 64,
    (n >>> 17) % 2048⟩⟩

/- A valid index and a checked translation suffice. -/
def check (tables : List LocalTable) (T : Gram3) (b : Vec3) (n : ℕ) : Bool :=
  let B := decode tables n
  decide (n % 32 < tables.length) && B.change.check B.table T b

/- Decoding at a valid index uses an actual member of the list. -/
theorem check_sound {tables : List LocalTable} {T : Gram3} {b : Vec3} {n : ℕ}
    (h : check tables T b n = true) :
    let B := decode tables n
    B.table ∈ tables ∧ B.change.check B.table T b = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.2⟩
  simp only [decode, List.getElem?_eq_getElem h.1, Option.getD_some]
  exact List.getElem_mem h.1

end Branch

/- All the local tables and shifts at a fixed vector of pairings. -/
structure Profile where
  /- Pairings with the fourth generator. -/
  b : Vec3
  /- Number of changes in this record. -/
  count : ℕ
  /- Sixty-one bits per change. -/
  data : ℕ

namespace Profile

/- Read all changes of local coordinates for this vector of pairings. -/
def changes (P : Profile) : List ℕ := (List.range P.count).map (fun i => P.data >>> (61*i))

/- Check the list of changes, independently of the last norm. -/
def check (P : Profile) (T : Gram3) (tables : List LocalTable) : Bool :=
  P.changes.all (Branch.check tables T P.b)

/- The mask of the targets for which a recorded change of coordinates certifies a local solution at
the given prime. An unset bit does not exclude one. -/
def atPrime (P : Profile) (tables : List LocalTable) (A : Extension) (w : ℤ) (width p : ℕ) : ℕ :=
  Mask.union (fun n =>
    let B := Branch.decode tables n
    if B.table.p = p then B.mask A w width else 0) P.changes

/- Every bit at a specified prime yields a local point at that prime. -/
theorem atPrime_sound {P : Profile} {tables : List LocalTable} {A : Extension}
    (h : P.check A.T tables = true) (hb : P.b = A.b) (hs : A.T.IsSymm)
    (hl : tables.all (fun L => L.check A.T) = true)
    {p : ℕ} [Fact p.Prime] {w : ℤ} {m width : ℕ}
    (hh : (P.atPrime tables A w width p).testBit (m % width) = true) : A.solubleAt p m w := by
  obtain ⟨n, hn, hbit⟩ := Mask.of_union hh
  obtain ⟨ht, hc⟩ := Branch.check_sound (List.all_eq_true.mp h n hn)
  rw [hb] at hc
  dsimp only at hbit
  split at hbit
  next he =>
    subst p
    exact Branch.mask_sound (List.all_eq_true.mp hl _ ht) hs hc hbit
  next => simp at hbit

end Profile

end NumberTheory.QuadraticForms.Internal
