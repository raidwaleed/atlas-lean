# Channel runs from an empty channel are simulated by TSO executions

Let $(S,M,\delta)$ be a perfect channel system. Take the two processes of the update-fair construction: the first process of the [channel-control gadgets](tso-channel-control-gadgets.md) and a helper whose transitions include the [normal message-rotation path](tso-channel-rotation-path.md), with the shared variables $x_{\mathrm{wr}},x_{\mathrm{rd}},y$ and the values $\bot,0,1$ used there. The helper may have further transitions, such as violation transitions. Run them under the store-buffer semantics of the [x86-TSO abstract machine](../../weak-memory-models/the-x86-tso-abstract-machine.md): a write is appended to the writer's FIFO buffer, an update moves the oldest buffered write of one process to memory, a read of a variable returns the reader's newest buffered write to it if there is one and the memory value otherwise, and $\mathsf{mf}$ is enabled only when the executing process's buffer is empty.

For a word $w=m_1\cdots m_k\in M^*$, let $\mathrm{enc}(w)$ be the buffer content, oldest first,

$$
(x_{\mathrm{wr}},m_1)\,(y,1)\;(x_{\mathrm{wr}},m_2)\,(y,1)\;\cdots\;(x_{\mathrm{wr}},m_k)\,(y,1).
$$

Call a TSO configuration *aligned with* $(s,w)$ when the first process is at the copy of $s$ with buffer $\mathrm{enc}(w)$, the helper is idle with an empty buffer, and memory holds $x_{\mathrm{wr}}=x_{\mathrm{rd}}=\bot$ and $y=0$.

**Theorem.** If $(s_0,\varepsilon)$ reaches $(s,w)$ by a finite sequence of channel steps, then from the TSO configuration aligned with $(s_0,\varepsilon)$ some finite execution, made of instruction steps of the two processes and buffer updates, reaches the TSO configuration aligned with $(s,w)$. Each simulated receive uses exactly one pass of the helper through its normal rotation path.

This is one direction of the simulation, for an empty initial channel. It says nothing about executions that deviate from this schedule.

## Depends on

- [State reachability in a perfect channel system](perfect-channel-state-reachability.md)
- [Channel-control gadgets for the update-fair TSO construction](tso-channel-control-gadgets.md)
- [The normal message-rotation path in the TSO channel simulation](tso-channel-rotation-path.md)
- [The x86-TSO abstract machine](../../weak-memory-models/the-x86-tso-abstract-machine.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here. A good expansion compares the schedule with the simulation argument of Section 7 of the source below, with an exact locator.

## Sources

The statement and its proof are derived here; the proof is in the commit message.

- Stephan Spengler, "Reachability and Safety Games under TSO Semantics", GandALF 2024, EPTCS 409 (2024), doi:10.4204/EPTCS.409.14, arXiv:2411.00847v1, Section 7, for the construction simulated here (not read; unverified).
