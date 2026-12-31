# Plus and minus ground states of the RFIM in infinite volume

Let $d\ge1$, $J>0$ and $\epsilon>0$, and let $(h_x)_{x\in\mathbb Z^d}$ be i.i.d. real random variables whose common law has no atoms. For a finite nonempty set $\Lambda\subset\mathbb Z^d$ let $\sigma_\Lambda^+$ and $\sigma_\Lambda^-$ be the minimizers over $\{-1,+1\}^\Lambda$ of the [random-field Ising energy](random-field-ising-hamiltonian-and-gibbs-measure.md) $H_{\Lambda,J,\epsilon h}^{\eta}$ with $\eta\equiv+1$ and $\eta\equiv-1$. Order configurations coordinatewise. Almost surely the following hold together.

1. For every finite nonempty $\Lambda$ and every boundary configuration $\eta$, the minimizer of $H_{\Lambda,J,\epsilon h}^{\eta}$ is unique. In particular $\sigma_\Lambda^+$ and $\sigma_\Lambda^-$ are well defined.
2. If $\Lambda\subseteq\Lambda'$ are finite and nonempty, then $\sigma_\Lambda^-(x)\le\sigma_{\Lambda'}^-(x)\le\sigma_{\Lambda'}^+(x)\le\sigma_\Lambda^+(x)$ for every $x\in\Lambda$.
3. For every $x$ the limits $\sigma^+(x)=\lim_n\sigma_{\Lambda_n}^+(x)$ and $\sigma^-(x)=\lim_n\sigma_{\Lambda_n}^-(x)$ exist along every increasing sequence of finite sets $\Lambda_n$ with union $\mathbb Z^d$, and they do not depend on the sequence.
4. Both $\sigma^+$ and $\sigma^-$ are ground states: flipping the spins in a finite set never strictly lowers the energy. Every ground state $\sigma$ satisfies $\sigma^-\le\sigma\le\sigma^+$. So there is only one ground state exactly when $\sigma^+=\sigma^-$.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md): the finite-volume energy and infinite-volume ground states

## Proof depends on

None.

## Remarks

This is the zero-temperature counterpart of [the extremal plus and minus Gibbs states](rfim-fkg-monotonicity-and-plus-minus-states.md).

## Sources

These are standard facts. Imbrie is credited for the three-dimensional Gaussian case.

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §1, the paragraph after (1.2), p. 147 (not read; unverified), for uniqueness.
- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §2, (2.6)–(2.9), p. 154, and the opening of the proof of Lemma 2.2, p. 155 (not read; unverified), for the order in the volume.
- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §1, (1.6), pp. 145–147 (not read; unverified), for the plus limit along centered cubes.
- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, Proposition 7.2.1, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808) (not read; unverified), for the positive-temperature analogue.
- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, §2.2, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933) (not read; unverified), for the positive-temperature analogue.
