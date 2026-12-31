# Characteristic quartic of inertial dust modes

Use time in inverse orbital frequencies in a Keplerian shearing sheet, so $\Omega=1$. Let $\chi>1$, $w=\sqrt{3/(\chi^2-1)}$ and prescribe the gas velocity $(wy/\chi,-w\chi x)$ of a Goodman–Narayan–Goldreich vortex. A test particle experiences linear drag at constant rate $d>0$ with no feedback on the gas:

$$
\begin{aligned}
\ddot x-2\dot y&=3x-d(\dot x-wy/\chi),\\
\ddot y+2\dot x&=-d(\dot y+w\chi x).
\end{aligned}
$$

For a complex number $s$, there is a vector $(X,Y)\in\mathbb C^2$ with $(X,Y)\ne(0,0)$ such that the complex-valued functions $(x,y)=(X,Y)e^{st}$ solve this system for all real $t$ if and only if

$$
s^4+2ds^3+(1+d^2)s^2+d\big[2w(\chi+1/\chi)-3\big]s+d^2w^2=0.
$$

## Depends on

- [Force balance inside an elliptical vortex](elliptical-vortex.md)

## Proof depends on

- [Derivative of the exponential curve in a Banach algebra](../../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)
- [Zero determinant and nonzero solutions of a homogeneous system](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md)

## Expansion

The result is derived here; a published source stating it, or a Lean statement with a proof, remains to be found.

## Sources

The main result is derived here. The following credits are for definitions and conventions only.

- [W. Lyra and M.-K. Lin, *Steady state of dust distributions in disk vortices: Observational predictions and applications to transitional disks*, arXiv:1307.3770v2 (2013), §2, p. 3, (8), (10) (not read; unverified), vortex convention; $w=\Omega_V/\Omega$][lyraLin2013vorticesv2].
- [A. N. Youdin and J. Goodman, *Streaming instabilities in protoplanetary disks*, arXiv:astro-ph/0409263v1 (2004), §2, (3), (7), p. 5 (not read; unverified), drag convention; $d=1/\tau_s$][youdinGoodman2004streamingv1].
- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II.C, (17), (22), p. 4 (not read; unverified), Keplerian tidal and Coriolis terms][armitage2022diskv1].

[lyraLin2013vorticesv2]: https://arxiv.org/abs/1307.3770v2
[youdinGoodman2004streamingv1]: https://arxiv.org/abs/astro-ph/0409263v1
[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
