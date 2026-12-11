# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the threshold rule’s extra term for approximate runs necessary?

## Original statement

    Is the final additive term $\varepsilon K$ in the approximate-run bound necessary for the threshold rule? Do there exist parameters and a session satisfying the assumptions below, together with a comparator schedule $r$ for that session, such that
    
    $$
    C_{r^{\mathrm{thr}}}(S) > (1+\varepsilon)(C_r(S) + (2P-1)K)?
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

## Source attribution

Authors: Vasco Schiavo

Location: Section Five, subsection B, the fourth question in the final paragraph, on page fifteen. Remark Eleven on page nine, which states and proves the bound for approximate runs. Section Two, Definitions Two through Five on pages three and four.

Vasco Schiavo posed the question and proved the approximate-run bound containing the extra term in the first version of the cited preprint.

Previous manuscript commit: `9603b598cb6eb3cdc84456550df435e4383c290d`

## 中文题面

普通阈值规则在近似分段情形的界中，最后的加性项 $\varepsilon K$ 是否必要？是否存在满足下列假设的参数和会话，以及该会话上的一个对照调度 $r$，使得

$$
C_{r^{\mathrm{thr}}}(S) > (1+\varepsilon)(C_r(S) + (2P-1)K)?
$$

备注十一证明，右端加上 $\varepsilon K$ 后，对每个对照调度都得到 $C_{r^{\mathrm{thr}}}(S)$ 的上界。由于 $1+\varepsilon>0$，上述问句中允许任取对照调度，等价于选用成本最小的调度。

## Mathematical value

The question asks whether the approximate-run bound still holds without its final extra term when the same multiplicative allowance applies to the sum of the comparator cost and the exact-run additive bound.

## 中文价值说明

此问考察对照调度的成本与精确分段加性界之和经过同一乘性放宽后，近似分段情形的上界能否省去最后的额外加性项。
