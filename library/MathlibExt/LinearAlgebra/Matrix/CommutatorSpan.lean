/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The span of commutators in a full matrix algebra -/

namespace MathlibExt

open Matrix

/-- Over any commutative ring `R`, for `d > 0` the `R`-span of the additive commutators of
`d × d` matrices equals the kernel of the trace. The matrix-unit argument needs neither field
operations nor algebraic closure. -/
public theorem commutator_span_eq_trace_ker_of_commRing (R : Type*) [CommRing R]
    (d : ℕ) (hd : 0 < d) :
    Submodule.span R {C | ∃ X Y : Matrix (Fin d) (Fin d) R, C = X * Y - Y * X} =
      LinearMap.ker (traceLinearMap (Fin d) R R) := by
  let S := Submodule.span R {C | ∃ X Y : Matrix (Fin d) (Fin d) R, C = X * Y - Y * X}
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨X, Y, rfl⟩
    change trace (X * Y - Y * X) = 0
    rw [trace_sub, trace_mul_comm, sub_self]
  · let b : Fin d := ⟨0, hd⟩
    -- Subtract the trace at one fixed diagonal position. On a matrix unit this gives
    -- xEᵢⱼ off the diagonal and x(Eᵢᵢ - Eᵦᵦ) on it, both given by [xEᵢᵦ, Eᵦⱼ].
    have h (A : Matrix (Fin d) (Fin d) R) : A - single b b A.trace ∈ S := by
      induction A using Matrix.induction_on' with
      | h_zero => simp
      | h_add A B hA hB =>
        rw [trace_add, single_add, add_sub_add_comm]
        exact S.add_mem hA hB
      | h_std_basis i j x =>
        refine Submodule.subset_span ⟨single i b x, single b j 1, ?_⟩
        by_cases hij : i = j
        · subst j
          simp only [trace_single_eq_same, single_mul_single_same, mul_one, one_mul]
        · rw [trace_single_eq_of_ne _ _ _ hij, single_mul_single_same,
            single_mul_single_of_ne (h := Ne.symm hij), mul_one, single_zero]
    intro A hA
    change A.trace = 0 at hA
    simpa only [hA, single_zero, sub_zero] using h A

/-- For an algebraically closed field `K` and a positive integer `d`, the `K`-linear span of
all `XY - YX` in the full `d × d` matrix algebra is the subspace of trace-zero matrices.
Algebraic closure is part of this formulation but is unnecessary for the equality, as
`commutator_span_eq_trace_ker_of_commRing` shows. -/
public theorem commutator_span_eq_trace_ker {K : Type*} [Field K] [_hK : IsAlgClosed K]
    (d : ℕ) (hd : 0 < d) :
    Submodule.span K {C | ∃ X Y : Matrix (Fin d) (Fin d) K, C = X * Y - Y * X} =
      LinearMap.ker (traceLinearMap (Fin d) K K) :=
  commutator_span_eq_trace_ker_of_commRing K d hd

end MathlibExt
