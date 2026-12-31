# Long-run rate of the clock of a periodic population

Let $T_0>0$ and let $\nu : [0,\infty) \to (0,\infty)$ be continuous with
$\nu(t+T_0)=\nu(t)$ for every $t \ge 0$: the size of a population relative to
a fixed reference size, with period $T_0$. Write $A$ for its clock and
$\nu_H$ for its harmonic mean over a period:

$$A(t)=\int_0^t \frac{ds}{\nu(s)} \quad (t \ge 0), \qquad \nu_H=\frac{T_0}{A(T_0)}.$$

The clock is the [cumulative coalescence intensity](../../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/cum-rate.md)
of $\nu$, and the [time-changed neutral diffusion](../../diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/time-changed-neutral-diffusion-under-determinist.md)
of the population runs on it. The clock of the constant relative size $\nu_H$
is $t/\nu_H$.

The difference $D(t)=A(t)-t/\nu_H$ of the two clocks has period $T_0$, and its
absolute value is at most $T_0/\nu_H$, the advance of either clock in one
cycle: for every $t \ge 0$,

$$D(t+T_0)=D(t), \qquad |D(t)| \le \frac{T_0}{\nu_H}.$$

In particular $\lim_{t\to\infty}A(t)/t=1/\nu_H$.

## Depends on

- [Cumulative coalescence intensity](../../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/cum-rate.md)
- [Functions with a period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)

## Proof depends on

- [Clock of a periodic population after whole cycles](periodic-population-clock-after-whole-cycles.md)
- [Interval integrability from continuity on the closed segment](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/interval-integrability-from-continuity-on-the-segment.md)
- [Quotients by functions tending to infinity](../../../../Order/filters/filters-at-infinity-and-ordered-limits/quotients-by-functions-tending-to-infinity/quotients-by-functions-tending-to-infinity.md)
- [Strict comparison of interval integrals](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/strict-comparison-of-interval-integrals.md)
- [Subtracting interval integrals at four endpoints](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/subtracting-interval-integrals-at-four-endpoints.md)

## Sources

The period, the bound and the limit are derived here. Compare the
[sinusoidal example](harmonic-mean-size-of-a-sinusoidal-population.md).
The following credits are for the harmonic-mean convention only:

- S. Wright, *Size of population and breeding structure in relation to evolution*, Science 87 (1938), 430–431 (not read; unverified).
- A. Eriksson, B. Mehlig, M. Rafajlovic and S. Sagitov, *The total branch length of sample genealogies in populations of variable size*, Genetics 186 (2010), 601–611, <https://doi.org/10.1534/genetics.110.117135>, Equations 1, 4 and 37 (not read; unverified).
