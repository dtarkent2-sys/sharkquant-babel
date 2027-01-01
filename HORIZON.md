# What longer observation cannot recover

**BABEL research addendum · David Tarkenton · January 2027**

A scalar sensor can miss a state perturbation today and detect it tomorrow. Does a long enough record recover *all* the separation present in the initial state? With fresh positive definite noise at each step, full recovery is possible exactly when the first reading already carries the entire linear score. We give an explicit lower bound on the loss, independent of record length, and exhibit a family attaining it.

This extends [the December preprint](https://doi.org/10.5281/zenodo.25646921), §7. The preprint proves nonincrease for a shift $d=A\delta$. Here $d$ is arbitrary, even for singular $A$. The quantitative bound, equality test and sharp family below are contributions of this addendum relative to that preprint. We make no claim of priority.

## Model and notation

Consider $x_0=z_0$, $x_i=A x_{i-1}+z_i$ for $i\ge1$, and $y_i=c^\top x_i$ for $0\le i\le T$. The state dimension is finite, $A$ is any real square matrix, $c\ne0$, and the innovations are uncorrelated across times with common covariance $Q\succ0$. No stability, normality or observability assumption is needed.

Let $R_j$ have row $c^\top A^{i-j}$ at time $i\ge j$ and zero rows before $j$. Write

$$
S_T=\sum_{j=0}^T R_j Q R_j^\top,\qquad
m_T=R_0 d,\qquad E_Q(u)=u^\top Q^{-1}u.
$$

Here $m_T$ is the output shift when the first innovation moves by $d$. Write $L_T(d)=E_Q(d)-E_{S_T}(m_T)$ for the loss. For jointly Gaussian innovations with unchanged covariance, each energy is twice the corresponding relative entropy between the shifted and unshifted laws. Lean proves the matrix statements. The Gaussian interpretation is optional.

## H1. The output covariance is positive definite

For a nonzero vector of output weights $w$, take the last index $j$ with $w_j\ne0$. Then $R_j^\top w=w_j c\ne0$. Its contribution to $w^\top S_T w$ is strictly positive and all others are nonnegative. This also covers $T=0$.

## H2. Minimum cost of a specified path

For every output vector $y$, the minimum is attained and satisfies

$$
E_{S_T}(y)=\min_{\sum_j R_j u_j=y}\sum_{j=0}^T E_Q(u_j).
$$

Indeed, set $w=S_T^{-1}y$. The choices $u_j^*=Q R_j^\top w$ produce $y$ and cost $E_{S_T}(y)$. For any other feasible shifts, expanding $\sum_j E_Q(u_j-u_j^*)$ gives their excess cost. In particular the shifts $(d,0,\ldots,0)$ show $L_T(d)\ge0$.

## H3. Uniform lower bound on the loss

For **every** nonzero $v$ satisfying $c^\top v=0$ and **every** $T\ge0$,

$$
L_T(d)\ \ge\
\frac{(v^\top Q^{-1}d)^2}{E_Q(v)+E_Q(Av)}.
$$

To see why only one transition matters, replace the first shift by $d-tv$ and the second by $tAv$. The first reading is unchanged because $c^\top v=0$. At time one the two changes cancel in the state itself, so all subsequent readings agree. When $T=0$ simply omit the second shift. By H2 the observed energy is at most

$$
E_Q(d)-2t v^\top Q^{-1}d+t^2\big(E_Q(v)+E_Q(Av)\big).
$$

The coefficient of $t^2$ is strictly positive. Minimizing gives H3. A single direction with nonzero numerator certifies a fixed gap for every finite record, however long.

## H4. Exact criterion for full recovery

For each $T\ge0$,

$$
L_T(d)=0\quad\Longleftrightarrow\quad
Q^{-1}d=a c\quad\text{for some real }a.
$$

By H3 a zero loss forces $Q^{-1}d$ to annihilate the kernel of $c^\top$, hence to lie in the span of $c$. Conversely every feasible sequence producing $m_T$ has $c^\top u_0=c^\top d$. When $Q^{-1}d=a c$, the cross term in $E_Q(u_0)=E_Q(d)+E_Q(u_0-d)$ vanishes. H2 then forces equality.

## H5. A family attaining the bound

Take $Q=I$, orthonormal $c,v$, $d=v$, and any real gain $b$. Suppose $Av=bc$ and $A^\top c=bv$. For every $T\ge1$,

$$
E_{S_T}(m_T)=\frac{b^2}{1+b^2},\qquad L_T(v)=\frac{1}{1+b^2}.
$$

H3 gives the upper bound on retained energy. At time one, every feasible sequence must satisfy $b v^\top u_0+c^\top u_1=b$. Cauchy–Schwarz forces the first two shifts alone to cost at least $b^2/(1+b^2)$. This proves equality and shows the coefficient in H3 cannot be increased uniformly.

For example, in two dimensions take $c=e_1$, $v=e_2$ and $A$ with rows $(0,b)$ and $(s,0)$ for arbitrary $s$. For $b\ne0$ the noiseless first two readings identify the state. With fresh noise and $b=1$ the full path retains exactly half the initial energy, independently of $s$ and of how many readings follow. At $T=0$ the retained energy in this family is zero.

## Formal correspondence

[Challenge](Challenge.lean) · [Proofs](src/Lemmas/Horizon.lean) · [Verification](VERIFICATION.md)

| Result | Lean declaration in BabelHorizon |
| --- | --- |
| H1 | pathCov_posDef |
| H2 | path_minimum |
| H3 | hidden_direction_bound |
| H4 | lossless_iff |
| H5 | sharp_channel |

The H5 declaration indexes the last observation by $T+1$ to cover precisely positive horizons. The numerical example and the relative entropy interpretation illustrate the statements. Neither is a separate comparator target.
