# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schulte's type B Stirling identity for logistic coefficients

## Original statement

    Show that there is a unique series $L\in\mathbb Q[[x]]$ with $(1+\exp(-x))L=1$. For this series and each integer $n\ge 0$, put
    $$
    r_n=n![x^n](2L),\qquad a_n=\operatorname{num}\bigl(n![x^n]L\bigr),\qquad q_n=2^{v_2(n+1)}.
    $$
    Schulte's conjecture asks whether the following chain of equalities holds for every $n\ge 0$.
    $$
    \sum_{k=0}^{n}\frac{(-1)^k d_k\,T(n,k)}{k+1}=r_n=\frac{a_n}{q_n}.
    $$
    The fixed formalization also records the reduced pair of the doubled coefficient, namely $\operatorname{num}(r_n)=a_n$ and $\operatorname{den}(r_n)=q_n$. The finite-sum equality in the Lean target uses the canonical inclusion of $\mathbb Q$ into $\mathbb C$.

## Source or original work

    Werner Schulte, OEIS A198631, FORMULA field, conjecture dated February 16, 2024. The sequence name specifies the numerators of the undoubled exponential generating function coefficients.

## Definitions and assumptions

    Here $[x^n]$ extracts a formal power series coefficient, and $\operatorname{num}$ and $\operatorname{den}$ denote the signed numerator and positive denominator in lowest terms. The integer $v_2(n+1)$ is the exponent of the largest power of two dividing $n+1$. Let $d_0=1$ and $d_k=\prod_{j=1}^{k}(2j-1)$ for $k\ge 1$. The type B Stirling numbers of the second kind satisfy $T(0,0)=1$, $T(0,k)=0$ for $k>0$, and
    $$
    T(n+1,k)=T(n,k-1)+(2k+1)T(n,k)\qquad(n,k\ge 0),
    $$
    with $T(n,-1)=0$. Entries with $k>n$ vanish. The triangle is OEIS A039755, the odd double factorials are A001147, and the highest powers of two are A006519.
