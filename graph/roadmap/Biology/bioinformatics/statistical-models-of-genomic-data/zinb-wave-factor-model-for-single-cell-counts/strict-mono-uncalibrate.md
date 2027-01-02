# Strict Mono uncalibrate

For `0 < a`, `uncalibrate a` is strictly increasing on all real scores.

The general criterion is `strictMono_of_deriv_pos` in `Mathlib.Analysis.Calculus.Deriv.MeanValue`:
if $f:\mathbb R\to\mathbb R$ is differentiable and $f'(x)>0$ for every $x$, then $f$ is strictly
increasing. It applies here because `uncalibrate a` has a positive derivative at every score
(`deriv_uncalibrate_pos`).
