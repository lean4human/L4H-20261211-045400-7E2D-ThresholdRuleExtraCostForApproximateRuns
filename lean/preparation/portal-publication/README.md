# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the threshold rule’s extra term for approximate runs necessary?

## Original statement

    Is the final additive term $\varepsilon K$ in the approximate-run bound necessary for the threshold rule? Do there exist parameters and a session satisfying the assumptions below, together with a comparator schedule $r$ for that session, such that
    
    $$
    C_{r^{\mathrm{thr}}}(S) > (1+\varepsilon)C_r(S) + (2P-1)K?
    $$
    
    Remark Eleven proves that adding $\varepsilon K$ to the right-hand side gives an upper bound on $C_{r^{\mathrm{thr}}}(S)$ for every comparator schedule. In the displayed question, allowing any comparator schedule is equivalent to using one of minimum cost, since $1+\varepsilon>0$.

## Source or original work

    Vasco Schiavo. A Sharp Additive Bound for the Threshold Rule in Repeated Rent-or-Buy. arXiv preprint, 2026. Section Five, subsection B, the fourth question in the final paragraph, on page fifteen. Remark Eleven on page nine, which states and proves the bound for approximate runs.

## Definitions and assumptions

    Let $K>0$ be the reset price, let $\varepsilon\ge 0$, and let $T$ be an integer with $T\ge 2$. The reference session $q=(q_t)_{t=1}^{T-1}$ has positive increments. A run is a maximal consecutive block of equal increments, and $P$ is the number of runs of $q$. The session $S=(a_t)_{t=1}^{T-1}$ has the same horizon $T$ and satisfies $q_t\le a_t\le (1+\varepsilon)q_t$ for every $1\le t<T$.
    
    A schedule $r=(r_t)_{t=1}^{T}$ has $r_t\in\{0,1\}$, with $r_t=1$ indicating a reset on call $t$. Its incoming history and total cost are
    
    $$
    h_1=0,\qquad h_{t+1}=(1-r_t)h_t+a_t\quad (1\le t<T),\qquad
    C_r(S)=\sum_{t=1}^{T}(r_tK+h_t).
    $$
    
    The threshold schedule $r^{\mathrm{thr}}$ uses its own incoming history $h_t$ and starts with accumulator $A_1=0$. At each call $t$, if $A_t+h_t\ge K$, it sets $r_t^{\mathrm{thr}}=1$ and $A_{t+1}=0$. Otherwise it sets $r_t^{\mathrm{thr}}=0$ and $A_{t+1}=A_t+h_t$.
