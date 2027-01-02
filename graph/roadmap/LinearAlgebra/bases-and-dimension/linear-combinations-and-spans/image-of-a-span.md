# The image of a span under a semilinear map

Let $R$ and $R_2$ be semirings, $\sigma:R\to R_2$ a surjective unital semiring homomorphism, $M$ an $R$-semimodule and $M_2$ an $R_2$-semimodule. Let $f:M\to M_2$ be $\sigma$-semilinear: it preserves zero and addition and satisfies $f(rx)=\sigma(r)f(x)$ for $r\in R$ and $x\in M$. For every subset $s\subseteq M$, including the empty set, the image under $f$ of the $R$-span of $s$ is the $R_2$-span of $f(s)$:

$$f\bigl(\operatorname{span}_R s\bigr)=\operatorname{span}_{R_2} f(s).$$

Taking $R_2=R$ and $\sigma$ the identity gives the statement for $R$-linear maps.

## Sources

- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Submodule.map_span`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Span/Basic.lean#L72 "Submodule.map_span").
