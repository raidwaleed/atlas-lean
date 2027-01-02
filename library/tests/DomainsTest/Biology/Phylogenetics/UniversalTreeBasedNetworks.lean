/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.UniversalTreeBasedNetworks

/-! # Universal network examples on two and three taxa -/

namespace WantedExt.Biology.UniversalTreeBasedNetworksWanted

open Domains.Biology.Phylogenetics.TreeOfBlobs

private theorem twoTaxa :
    Infinite {p : (Σ a b : ℕ, RootedBinaryNetwork (Fin 2) (Fin a) (Fin b)) //
      Universal 2 p.2.2} := infinite_universal_treeBasedNetworks 2 (by decide)

private theorem threeTaxa :
    Infinite {p : (Σ a b : ℕ, RootedBinaryNetwork (Fin 3) (Fin a) (Fin b)) //
      Universal 3 p.2.2} := infinite_universal_treeBasedNetworks 3 (by decide)

-- One branching layer, followed by the final three-rail permutation network; no padding.
private theorem threeTaxonNetwork : Universal 3 (organism (tower 1 3 1 (by decide))) :=
  universal_padded 3 (by decide) 0

end WantedExt.Biology.UniversalTreeBasedNetworksWanted
