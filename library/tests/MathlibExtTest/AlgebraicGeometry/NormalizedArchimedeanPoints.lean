/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NormalizedArchimedeanPoints

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry PlacewiseMetrizedLineModels HermitianModelRestrictions
open ArithmeticModelHermitianMetrics ValuedLineFibres
open WantedExt.AlgebraicGeometry.HermitianModels

variable {K : Type} [Field K] {A : AdelicField K} (X : Over (Spec (.of K)))
  (P : ∀ (v : A.places), IsArchimedean v → StandardArchimedeanPlace (A := A) v)

example : (archimedeanPoints X P).val.place = P := rfl

variable (v : A.places) (hv : IsArchimedean v)
  (p : ValuedLineFibres.Point (A.completion v) (placeScheme A X v))

example : Isometry ((archimedeanPoints X P).val.extension v hv p).embedding :=
  AddMonoidHomClass.isometry_of_norm _ ((archimedeanPoints X P).val.extension v hv p).isometry

example (a : A.completion v) :
    ((archimedeanPoints X P).val.extension v hv p).embedding
      (completionUnit _ _ p (BerkovichAnalytification.scalarMap _ _ p.schemePoint a)) =
        (P v hv).embedding a :=
  (archimedeanPoints X P).val.normalized v hv p a
