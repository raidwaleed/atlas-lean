# Chang's theorem on the large Fourier spectrum of a subset of a finite abelian group

Let $G$ be a finite abelian group, written additively, and let $A \subseteq G$ be a nonempty subset. A character of $G$ is a homomorphism from $G$ to the group of complex numbers of absolute value $1$; the characters form a group under multiplication. Let $0 < \delta \le 1$ and let

$$
\operatorname{Spec}_\delta(A) = \Bigl\{ \chi : \Bigl| \sum_{x \in A} \chi(x) \Bigr| \ge \delta |A| \Bigr\}
$$

be the set of the characters at which the Fourier transform of the indicator function of $A$ has absolute value at least $\delta |A|$. Then there is a set $\Lambda \subseteq \operatorname{Spec}_\delta(A)$ with

$$
|\Lambda| \le \frac{2}{\delta^2} \log \frac{|G|}{|A|}
$$

such that every $\chi \in \operatorname{Spec}_\delta(A)$ can be written as $\chi = \prod_{\lambda \in \Lambda} \lambda^{\epsilon_\lambda}$ with $\epsilon_\lambda \in \{-1, 0, 1\}$. Here $\log$ is the natural logarithm. The set $\Lambda$ may be empty; an empty product is the trivial character.

## Expansion

Call a set $\Lambda$ of characters dissociated if a product $\prod_{\lambda \in \Lambda} \lambda^{\epsilon_\lambda}$ with $\epsilon_\lambda \in \{-1, 0, 1\}$ is trivial only when all $\epsilon_\lambda$ are $0$. Take a dissociated subset $\Lambda$ of $\operatorname{Spec}_\delta(A)$ with the largest number of elements. A further element of the spectrum cannot be added to $\Lambda$, and this gives the representation of every element of the spectrum. For the bound, choose complex numbers $c_\lambda$ of absolute value $1$ such that $c_\lambda \sum_{x \in A} \lambda(x)$ is real and nonnegative, and let $f$ be the sum of the real parts of the functions $c_\lambda \lambda$. The average of $f$ over $A$ is at least $\delta |\Lambda|$. Because $\Lambda$ is dissociated, the average of $e^{tf}$ over $G$ is at most $e^{t^2 |\Lambda|/2}$ for every real $t$, as for a sum of independent random signs. Jensen's inequality on $A$ and the choice $t = \delta$ give the bound. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chang for the theorem on the set of large Fourier coefficients, compare the statement and the constant with it and give the place.

## Depends on

- [Discrete Fourier transform on a finite abelian group](../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-fun.md)

## Proof depends on

None.

## Sources

- M.-C. Chang, "A polynomial bound in Freiman's theorem", *Duke Mathematical Journal* 113 (2002), 399–419 (not read; unverified).
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006 (not read; unverified).
