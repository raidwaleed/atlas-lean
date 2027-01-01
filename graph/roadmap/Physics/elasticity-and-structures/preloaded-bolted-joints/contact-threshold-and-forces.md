# Contact threshold and forces in a preloaded bolted joint

Model the bolt and the clamped members as parallel linear springs of axial stiffness $k_b>0$ and $k_m>0$, with preload $F_i>0$. Apply an axial tensile load $P\ge 0$ at the outer faces, with no thermal load. All parameters are real. Let $x$ satisfy the balance $k_b x+k_m x=P$ of the [closed-joint trial](compatible-deformation-of-a-preloaded-joint.md) and write

$$
Q=F_i-k_m x,\qquad F_m=\max\{Q,0\},\qquad F_b=P+F_m,\qquad P_0=\frac{F_i(k_b+k_m)}{k_m}
$$

for the trial clamping force, the actual clamping force, the bolt tension and the separation threshold.

- The balance has exactly one solution, $x=P/(k_b+k_m)$, and it is nonnegative.
- $Q\ge 0$ if and only if $P\le P_0$, and $Q=0$ if and only if $P=P_0$.
- If $Q\ge 0$, then $F_m=F_i-k_m x$ and $F_b=F_i+k_b x$.
- If $Q<0$, then $F_m=0$ and $F_b=P$.
- For $P=0$ both $F_m$ and $F_b$ equal $F_i$.

In particular, let $C=k_b/(k_b+k_m)$ be the [bolt stiffness fraction](bolt-stiffness-fraction.md). Then $1-C=k_m/(k_b+k_m)$, so $P_0=F_i/(1-C)>0$, and for $0\le P\le P_0$

$$
F_b=F_i+CP,\qquad F_m=F_i-(1-C)P.
$$

So at $P=P_0$ the clamping force is zero and $F_b=P_0$, and for $P>P_0$ the joint is open, $F_m=0$ and $F_b=P$.

## Remarks

The sign test applies to $Q$, not to $F_m$, which is also zero throughout the open range.

## Sources

The positive threshold, the two-way contact test and the force formulas in all cases, including equality, are derived here from the model and the stated convention at zero trial compression.

- Jeffrey A. Chambers, [*Preloaded Joint Analysis Methodology for Space Flight Systems*](https://ntrs.nasa.gov/api/citations/19960012183/downloads/19960012183.pdf), NASA TM 106943 (1995), p. 9, Fig. 5(b), and pp. 10–11, (19), (29)–(30), for the free-face load model; pp. 18–19, Fig. 12 and the paragraph preceding (66), for exhaustion of preload and the bolt-only regime. In (67) the separation load denotes the unloading share, not the external load.
- John K. Ramsey, [*Mechanics of Preloaded Bolt Tensile Loading With Focus on Load Introduction Factor*](https://ntrs.nasa.gov/api/citations/20250005284/downloads/TM-20250005284_Corrected%20Copy_073026.pdf), NASA/TM-20250005284 (2025, corrected copy issued August 2026), p. 13, (23)–(25), for the bolt force convention; §4, p. 16, the paragraph before (41), for complete separation and the bolt carrying the external force; pp. 16–17, (41)–(42), for the external separation load with load introduction factor one and zero thermal load.
- J. E. Shigley and C. R. Mischke, [*Mechanical Engineering Design*](https://books.google.com/books?id=hlaLMgEACAAJ), 6th edition, McGraw-Hill, 2001, for bolted joints in tension (not read; unverified).
