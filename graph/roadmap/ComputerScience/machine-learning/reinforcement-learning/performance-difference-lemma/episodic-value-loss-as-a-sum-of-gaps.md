# The value loss of a policy in an episodic MDP is the expected sum of its gaps

Consider an [episodic Markov decision process](../bandits-and-exploration/online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md) with finite state and action sets, horizon $H$ and stage-dependent transition kernels $P_h$. The reward at stage $h$ may be random, with values in $[0,1]$: in every run, conditionally on the history up to and including the action $a_h$, its expectation is $r_h(s_h,a_h)$ for a function $r_h$ with values in $[0,1]$. No independence between the reward and the next state is assumed. Let $v^\star_h$ and $q^\star_h$ be the optimal values, $q^\star_h=r_h+P_hv^\star_{h+1}$ and $v^\star_h(s)=\max_aq^\star_h(s,a)$ with $v^\star_{H+1}=0$, and put

$$
\Delta_h(s,a)=v^\star_h(s)-q^\star_h(s,a)\ \ge 0 .
$$

Let $\pi=(\pi_1,\dots,\pi_H)$ be a randomized policy that depends on the stage and the current state only, and let $v^\pi_h(s)$ be its expected total reward from the state $s$ at stage $h$ on. For the run of $\pi$ that starts at stage $h$ in $s$, with actions $a_j\sim\pi_j(\cdot\mid s_j)$ and states $s_{j+1}\sim P_j(\cdot\mid s_j,a_j)$,

$$
v^\star_h(s)-v^\pi_h(s)=\mathbb E\Bigl[\sum_{j=h}^H\Delta_j(s_j,a_j)\Bigr]\qquad(1\le h\le H+1).
$$

So the value loss of $\pi$ is the expected sum of the gaps of the actions that it plays.

## Depends on

- [Episodic Markov decision process with stage-dependent transitions](../bandits-and-exploration/online-regret-and-exploration/episodic-mdp-with-stage-dependent-transitions.md)

## Proof depends on

None.

## Expansion

Find a place in the literature on episodic MDPs for the statement, and cite it with an exact locator.

## Sources

- The statement and its proof are derived here.
