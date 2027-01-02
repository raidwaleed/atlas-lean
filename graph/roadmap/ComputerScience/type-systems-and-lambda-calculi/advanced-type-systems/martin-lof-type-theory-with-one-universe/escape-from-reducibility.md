# Escape from reducibility in λΠUN

Fix a generic equality for λΠUN, with type and term comparisons both written $\cong$.
Let $\Gamma$ be a context, $A$ an expression and $\ell\in\{0,1\}$ a level.
Given a derivation $\mathcal T$ of $\Gamma\Vdash_\ell A$, the type $A$ is well formed: $\Gamma\vdash A$.

For any expressions $B,t,u$, the following implications hold. All three premises use the same derivation $\mathcal T$:

- $\Gamma\Vdash_\ell A=B$ implies $\Gamma\vdash A\cong B$.
- $\Gamma\Vdash_\ell t:A$ implies $\Gamma\vdash t:A$.
- $\Gamma\Vdash_\ell t=u:A$ implies $\Gamma\vdash t\cong u:A$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Generic equality for λΠUN](generic-equality.md)
- [Kripke reducibility for λΠUN](kripke-reducibility.md)

## Proof depends on

- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md): inclusion of type reduction in judgemental equality.

## Expansion

- State preservation of typing under expansion of the type: if $\Gamma\vdash A\longrightarrow^* C$ and $\Gamma\vdash t:C$, then $\Gamma\vdash t:A$.

## Sources

- A. Abel, J. Öhman and A. Vezzosi, *Decidability of Conversion for Type Theory in Type Theory*, *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §3.3, Lemma 3.2, p. 23:16.
