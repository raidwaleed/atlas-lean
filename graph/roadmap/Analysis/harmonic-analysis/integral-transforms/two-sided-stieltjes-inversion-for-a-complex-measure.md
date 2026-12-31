# Two-sided Stieltjes inversion for a complex measure

Let $\mu$ be a complex Borel measure of finite total variation on $\mathbb R$. For $z\notin\mathbb R$ put $F(z)=\int_{\mathbb R}(t-z)^{-1}\,d\mu(t)$. For each pair of finite real numbers $a<b$,

$$\lim_{y\downarrow0}\frac{1}{2\pi i}\int_a^b\bigl(F(x+iy)-F(x-iy)\bigr)\,dx=\mu((a,b))+\tfrac12\mu(\{a\})+\tfrac12\mu(\{b\}).$$

These interval limits determine $\mu$ uniquely. The operation on the left is a difference between the two half-plane values, not the imaginary part of the upper value. The endpoint terms carry the complex masses themselves, not their absolute values.

## Related topics

- [Stieltjes inversion formula](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md): for a positive measure and atom-free endpoints one may equivalently use the upper imaginary part.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4: the inversion and uniqueness statement for complex measures is posed as an exercise in Problem 3.29, printed p. 128, and is proved on this page. The positive-measure kernel computation is Theorem 3.23, (3.104), pp. 123–124. The next problem on p. 128 asks for a concrete complex transform; it is not a proof of the inversion formula.
