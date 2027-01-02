# Nondeterministic catalytic computation of a Boolean function

Let $M$ be a [valid catalytic machine with choices](valid-catalytic-machines-with-choices.md), with free space $s=s(n)$ and catalytic space $c=c(n)$, and let $f:\{0,1\}^*\to\{0,1\}$ be a Boolean function. The machine $M$ computes $f$ **nondeterministically** when, for every $n\ge0$, every input $x\in\{0,1\}^n$ and every initial catalytic content $\tau\in\{0,1\}^{c(n)}$,

$$
f(x)=1\quad\Longleftrightarrow\quad\text{some infinite sequence of choices }\omega_0,\omega_1,\omega_2,\dots\text{ in }\{0,1\}\text{ leads to acceptance.}
$$

A sequence of choices leads to acceptance when, for some $T\ge0$, the run of $M$ on $x$ from $\tau$ with $0^{s(n)}$ on the work tape and the choices $\omega_0\omega_1\cdots\omega_T$ on the choice tape has halted after $T$ steps with the single bit $1$ as its output. A run that halts with any other output, for instance the empty one, does not accept.

See [Co-nondeterministic catalytic computation of a Boolean function](co-nondeterministic-catalytic-computation.md) for the condition on rejection.

See [Nondeterministic, bounded-error, unbounded-error and zero-error catalytic space classes](catalytic-resource-classes.md) for the classes of languages defined in this way.

## Sources

- Michal Koucký, Ian Mertz, Edward Pyne and Sasha Sami, "Collapsing Catalytic Classes", FOCS (2025), arXiv:2504.08444, ECCC TR25-019.
- Harry Buhrman, Michal Koucký, Bruno Loff and Florian Speelman, "Catalytic Space: Non-determinism and Hierarchy", Theory of Computing Systems 62(1) (2018).
