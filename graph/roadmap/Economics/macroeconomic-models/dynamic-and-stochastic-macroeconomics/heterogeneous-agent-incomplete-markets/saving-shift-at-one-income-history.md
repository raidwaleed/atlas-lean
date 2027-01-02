# A shift of saving at one income history does not improve an optimal plan

Use the budget and the notation of the [income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md), but assume only the following. The state set $S$ is finite and not empty, the earnings are $y:S\to(0,\infty)$, the wage is $w>0$, the discount factor is $0<\beta<1$, the gross return is $R>0$, the borrowing floor is $\underline a\le0$, and the utility is any function $u:(0,\infty)\to\mathbb R$; the expectations below are defined, as there are finitely many histories at each date. In particular $u$ need not be smooth, monotone or concave, and strict feasibility at the floor is not assumed. Suppose that from the initial assets $a_0\ge\underline a$ and the state $s_0\in S$ the later states $s_1,s_2,\dots$ are independent with a common law $\pi$, where $\pi(s)>0$ for every $s\in S$.

A feasible plan gives for every $t\ge0$ and every income history $\eta=(s_1,\dots,s_t)$ next assets $a_{t+1}(\eta)\ge\underline a$ and consumption

$$
c_t(\eta)=R\,a_t+w\,y(s_t)-a_{t+1}(\eta)>0,
$$

where $a_t$ is the given number $a_0$ for $t=0$, and is taken at the history $(s_1,\dots,s_{t-1})$ for $t\ge1$. Call it integrable if $\mathbb E\sum_{t\ge0}\beta^t|u(c_t)|<\infty$. Suppose that there is an integrable feasible plan $(c,a)$ that maximizes $\mathbb E\sum_{t\ge0}\beta^tu(c_t)$ among the integrable feasible plans.

Fix $t\ge0$ and a history $\eta=(s_1,\dots,s_t)$, and write $(\eta,s)$ for the history that continues $\eta$ with the state $s$. Let $e\in\mathbb R$ satisfy

$$
a_{t+1}(\eta)+e\ge\underline a,\qquad c_t(\eta)-e>0,\qquad c_{t+1}(\eta,s)+Re>0\quad(s\in S).
$$

Then

$$
u\bigl(c_t(\eta)-e\bigr)+\beta\sum_{s\in S}\pi(s)\,u\bigl(c_{t+1}(\eta,s)+Re\bigr)\le u\bigl(c_t(\eta)\bigr)+\beta\sum_{s\in S}\pi(s)\,u\bigl(c_{t+1}(\eta,s)\bigr).
$$

If $a_{t+1}(\eta)>\underline a$, every $e$ close enough to $0$ is allowed; if $a_{t+1}(\eta)=\underline a$, every small enough $e\ge0$ is.

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md), for the budget and the notation only
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
