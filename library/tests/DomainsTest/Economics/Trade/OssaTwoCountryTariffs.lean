/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Trade.OssaTwoCountryTariffs

/-!
# Tests of Ossa's two-country model of tariffs

The model's factory price and break-even output are the defining ones, a tariff `t` scales the
transport factor `θ` by `1 + t`, and tariffs raise no revenue.
-/

namespace DomainsTest.Economics.Trade.OssaTwoCountryTariffs

open WantedExt.Economics.OssaTwoCountryTariffsWanted

variable {L₁ L₂ σ μ f c θ tbar : ℝ}
    {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {hσ : 1 < σ} {hμ : μ ∈ Set.Ioo 0 1}
    {hf : 0 < f} {hc : 0 < c}
    {hθ : 1 < θ} {htbar : 0 < tbar}
    {hman₁ : (L₁ / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ}
    {hman₂ : (L₂ / (L₁ + L₂)) ^ (1 / (1 - σ)) ≤ θ}
    {hnonman : μ ≤ 1 - θ ^ (1 - σ)}

example :
    (ossaTwoCountryTariffsModel L₁ L₂ σ μ f c θ tbar hL₁ hL₂ hσ hμ hf hc hθ htbar hman₁ hman₂
      hnonman).1.factoryPrice = σ * c / (σ - 1) :=
  rfl

example :
    (ossaTwoCountryTariffsModel L₁ L₂ σ μ f c θ tbar hL₁ hL₂ hσ hμ hf hc hθ htbar hman₁ hman₂
      hnonman).1.breakevenOutput = f * (σ - 1) / c :=
  rfl

example (t : ℝ) :
    (ossaTwoCountryTariffsModel L₁ L₂ σ μ f c θ tbar hL₁ hL₂ hσ hμ hf hc hθ htbar hman₁ hman₂
      hnonman).1.tradeFactor t = θ * (1 + t) :=
  rfl

example (t₂₁ t₁₂ : ℝ) :
    (ossaTwoCountryTariffsModel L₁ L₂ σ μ f c θ tbar hL₁ hL₂ hσ hμ hf hc hθ htbar hman₁ hman₂
      hnonman).1.tariffRevenue t₂₁ t₁₂ = 0 :=
  rfl

end DomainsTest.Economics.Trade.OssaTwoCountryTariffs
