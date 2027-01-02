# Environmental factor-loading regression and prediction

(Hu, Rincent and Runcie,
*MegaLMM improves genomic predictions in new environments using environmental covariates*,
Genetics (2024), iyae171, https://doi.org/10.1093/genetics/iyae171, Materials and methods,
Equations 1–5).

Construct the hierarchical factor model and its posterior-sample genetic predictions for old
and new genotypes. `Model` records the factorization, the `k + t` independent univariate mixed
models, the Gaussian environmental regression conditional on scales and precisions, inverse-gamma
scale priors, gamma precision priors, and multiplicative-gamma shrinkage. `Gon` uses the new
covariate designs; `Gnn` uses the kriged factors `Kno * K⁻¹ * F`. Measured entries are selected by
`observations`; the law of `Gon` and `Gnn` given them is `posteriorPredictionLaw`.

`n`, `t`, `k` and `L` are positive, and `K` is positive definite. The genetic and noise variances
are positive: `gF r` and `eF r` for the factors, `gR j` and `eR j` for the residuals. The prior
parameters are positive too: `a` and `b` for the scales, `ν` for the precisions, `δshape r` and
`δrate r` for the increments.
Gamma arguments are shape and rate;
`δshape` and `δrate` specify the increment priors without asserting realized monotonic shrinkage.
The source instance is `δshape r = if r.val = 0 then α₁ else α₂` and
`δrate r = if r.val = 0 then β₁ else β₂`, with all four parameters positive.
The index map `group` specifies scale sharing: `s = L` and `group l r = l` gives the shared
`σ²_l` convention; distinct groups give `σ²_lk`.
