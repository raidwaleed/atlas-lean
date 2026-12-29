/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BrennanIntegrabilityDefs

import MathlibExt.Analysis.BrennanIntegrabilityConjectureHolds

/-!
# Bertilsson's range for Brennan's conjecture

This module defines
`MathlibExt.Analysis.BrennanIntegrabilityWanted.bertilssonHistoricalRange`, the statement that some
`p0 > 1711 / 500` has the property that every `p` with `4 / 3 < p < p0` satisfies
`MathlibExt.Analysis.BrennanIntegrabilityWanted.UniversalIntegrability p`, and proves it with
`p0 = 4`, from Brennan's conjecture
(`MathlibExt.Analysis.BrennanIntegrabilityWanted.conjecture_holds`). Bertilsson's own argument is
not formalized here.

## Main results

* `MathlibExt.Analysis.BrennanIntegrabilityWanted.bertilssonHistoricalRange_holds`: the statement
  `MathlibExt.Analysis.BrennanIntegrabilityWanted.bertilssonHistoricalRange` holds.

## References

* D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
  Institute of Technology (KTH), Stockholm, 1999, §7.3, p. 101. The thesis states the range
  `4 / 3 < q < 3.421`.
-/

@[expose] public section

namespace MathlibExt.Analysis.BrennanIntegrabilityWanted

/-- A range of universal integrability `4 / 3 < p < p0` for some `p0 > 1711 / 500`.

Bertilsson's thesis states the range `4 / 3 < q < 3.421` (§7.3, p. 101). -/
def bertilssonHistoricalRange : Prop :=
  ∃ p0 : ℝ, 1711 / 500 < p0 ∧
    ∀ p : ℝ, 4 / 3 < p → p < p0 → UniversalIntegrability p

/--
The statement that, for some `p0 > 1711 / 500`, every `p` with `4 / 3 < p < p0` satisfies
`UniversalIntegrability p` (`bertilssonHistoricalRange`).

Bertilsson's thesis states the range `4 / 3 < q < 3.421`.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §7.3, p. 101.

It follows from Brennan's conjecture, `conjecture_holds`.
-/
public theorem bertilssonHistoricalRange_holds : bertilssonHistoricalRange :=
  ⟨4, by norm_num, conjecture_holds⟩

end MathlibExt.Analysis.BrennanIntegrabilityWanted
