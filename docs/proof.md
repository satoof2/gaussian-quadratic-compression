# Proof draft

This draft explains the mathematical argument. The [Lean verification guide](../lean/README.md) links each section to the corresponding formal results and documents alternative proofs.

## 1. Model and distances

Write $\mu=\sum_{j=1}^n\delta_{b_j}$ with $n\ge1$ and $b_j\in[1,\kappa]$. For any finite positive atomic measure $\rho=\sum_i m_i\delta_{a_i}$ of mass $n$ on this interval, take independent $U_i\sim\Gamma(m_i/2,\text{scale }2)$ and define

$$
R_\rho=\sum_i U_i,\qquad Q_\rho=\sum_i a_iU_i,\qquad D_\rho=Q_\rho/R_\rho .
$$

For $\mu$ this is the joint law of the squared norm and a positive definite quadratic form of a standard normal vector. Repeated eigenvalues count with multiplicity. For $\nu$ we allow arbitrary positive real masses. Use the **same** $\nu$ for all thresholds and directions. Write $d_K$ for the supremum of the absolute difference of univariate CDFs. Suppress subscripts for $\mu$ and use tildes for $\nu$. Define

$$
d_{\rm rect}=\sup_{x,y}|\Pr(R\le x,Q\le y)-\Pr(\tilde R\le x,\tilde Q\le y)|,\qquad
d_{\rm proj}=\sup_{a,b\in\mathbb R} d_K(aR+bQ,a\tilde R+b\tilde Q).
$$

Then

$$
d_K(Q,\tilde Q)\le d_{\rm rect}\le d_K(D,\tilde D)\le d_{\rm proj}.
$$

The first inequality follows by letting $x\to\infty$. In the joint density put $U_i=r v_i$ with $\sum v_i=1$. The Jacobian for $l$ atoms is $r^{l-1}$, giving independent $R\sim\chi^2_n$ and Dirichlet proportions. Thus $D$ is independent of $R$, including the constant one-atom case. Integrate the ratio CDF at $y/r$ over the common radial law on $(0,x]$. For the last inequality use $D\le z\iff Q-zR\le0$ almost surely.

## 2. Uniform moment bound

**Claim A.** If the moments of $\mu,\nu$ agree in degrees $0,\ldots,2q-2$ for an integer $q\ge 2$, then

$$
d_{\rm proj}\le \min\{1,3\exp(-q\log(5/4)/8)\}.
$$

The input unit masses matter. There is no lower bound on individual output masses. No endpoint interpolation is assumed.

### Reduction to inversion

The bound is trivial for $q<16$. Constant spectra are exact by the second moment. Otherwise, for every real $z$, both $Y=Q-zR$ and its approximation have at least one nonzero continuous summand and are atomless. Every projection is either a scaling of such a $Y$ or purely radial. Negative scalings preserve the distance by continuity.

Let $L(t)=-\frac12\sum_i m_i\log(1-2it(a_i-z))$ with the principal logarithm taken **termwise**. The gamma integral gives $\phi(t)=\exp L(t)$. For any threshold the CDF error is at most

$$
\pi^{-1}\int_0^\infty |\phi(t)-\tilde\phi(t)|\,dt/t .
$$

Indeed, damp the sine inversion integrand by $\exp(-\epsilon t)$. Fubini applies by the finite first absolute moment near zero and exponential damping at infinity. The integral of the damped sine divided by $t$ is $\arctan((Y-h)/\epsilon)$ at threshold $h$. Take expectations, subtract, and pass to the limit by bounded convergence on the probability side. The estimates below bound the integral uniformly in the damping parameter.

### A frequency scale and a polynomial

Put $\lambda=\log(5/4)$, $A=q\lambda/2$. Choose $T>0$ by

$$
\sum_i\log(1+x_i^2)=A,\qquad x_i=2T(b_i-z).
$$

The left side increases continuously from zero to infinity. Push both measures through this affine map, writing the results as $\mu_T,\nu_T$. Their moments still match. There are $\ell<q/2$ indices with $|x_i|>1/2$ because each contributes more than $\lambda$. Put $r=q-1-\ell\ge(q-1)/2$ and

$$
P(x)=x^r\prod_{|x_i|>1/2}\frac{x-x_i}{\sqrt{1+x_i^2}}.
$$

The degree is $q-1$. Thus $M=\int P^2 d\mu_T=\int P^2 d\nu_T$. At the remaining input points each squared factor is at most $1+x^2\le5/4$ by Cauchy–Schwarz. Use $x^{2r}\le4^{1-r}x^2$ and $x^2\le(5/4)\log(1+x^2)$ there. Hence

$$
M\le4^{1-r}(5/4)^{\ell+1}A\le B=20 A(5/16)^{q/2}.
$$

### Low frequencies

For $0<s\le1$, put $w=1/(is)$. Each normalized factor at $w$ has modulus at least one, so $|P(w)|^2\ge s^{-2r}$. The function

$$
\frac{1-P(x)^2/P(w)^2}{1-isx}
$$

is a polynomial of degree at most $2q-3$ by cancellation at $w$. Integrate against the signed difference of the scaled measures. Positivity bounds the remaining resolvent difference by $2Ms^{2r}$. For $\Delta(s)=L(sT)-\tilde L(sT)$, differentiating the logs gives half the resolvent difference for $s\Delta'(s)$ because the masses agree. Consequently

$$
|s\Delta'(s)|\le Ms^{2r},\qquad |\Delta(s)|\le Ms^{2r}/(2r).
$$

The exponential is 1-Lipschitz along the segment between the two logs in the closed left half-plane. Integration against $ds/s$ gives at most $M/(4r^2)$ on this range.

### High frequencies

For either scaled measure the negative log-amplitude has increasing derivative with respect to $\log s$,

$$
H_\rho(s)=\tfrac12\int\frac{s^2x^2}{1+s^2x^2}d\rho_T(x).
$$

For the input use $u_i=x_i^2/(1+x_i^2)$ and $\sum u_i\ge1-\prod(1-u_i)$, obtaining $H_\mu(1)\ge(1-e^{-A})/2$. The derivative estimate transfers this slope to $H_\nu(1)\ge H_\mu(1)-M$. At $q=16$, $B<0.0033$ and $B e^{A/4}<0.006$ using $\lambda<0.224$. Both bounds persist since the larger successive ratio is at most $(17/16)\sqrt{5/16}(5/4)^{1/8}<1$. Hence both slopes exceed $2/5$.

The amplitudes for $s\ge1$ are bounded by their values at 1 times $s^{-2/5}$. Their initial values are at most $e^{-A/4}$ and $e^{-A/4+B/(2r)}$. The high-frequency integral is at most

$$
\tfrac52 e^{-A/4}(1+e^{B/(2r)}).
$$

Add the low-frequency bound and divide by $\pi$. Since $r\ge8$, the coefficient of $e^{-A/4}$ is at most $(0.006/256+(5/2)(1+e^{0.0033/16}))/\pi<3$. This proves Claim A uniformly in $z$.

## 3. Existence of a small rule

Keep the input if it has at most $k$ distinct atoms, aggregating ties. Otherwise take the monic orthogonal polynomial of degree $k$ for the input counting measure. The moment Gram matrix is positive definite by root counting. The polynomial has $k$ simple roots inside the extreme support points, since otherwise multiplying by the polynomial of its interior sign changes contradicts orthogonality. Integrate the Lagrange cardinal polynomials at the roots to get weights. Division by the orthogonal polynomial proves exactness through degree $2k-1$. Applying exactness to each squared cardinal polynomial proves positivity. This gives Claim A with $q=k$ for $k\ge 2$. For $k=1$ the stated error bound follows from the fact that a CDF distance is at most one.

## 4. Lower bound against every admissible approximation

**Claim B.** Fix $\kappa>1$ and integer $k\ge1$. Set $n=k+1$, $B_0=1+3\kappa/2$, $H=\kappa/(1+\kappa)-1/2$, $u_i=1/2+iH/k$ for $0\le i\le k$ and $b_i=u_i/(1-u_i)$. For every admissible $\nu$ with at most $k$ atoms,

$$
d=d_K(Q,\tilde Q)\ge \frac{(H/(8e))^{2k}}{24k B_0^{n/2}}.
$$

On $|s-1|\le1/2$, let $A(s)=E e^{-sQ/2}=\prod_i(1+s b_i)^{-1/2}$. CDF integration by parts gives $|A-\tilde A|\le d|s|/\Re s\le3d$ and $|A|\ge B_0^{-n/2}$. If $\eta=3dB_0^{n/2}>1/2$ the result already follows. Otherwise the analytic logarithm of $\tilde A/A$ continued from the real center has modulus at most $2\eta$ by the log series.

With $s=1+w$, factor $1+s b=(1+b)(1+wu)$. Write $\Delta_j$ for the difference of the two mass-weighted power sums after transforming the nodes by $b\mapsto b/(1+b)$. The coefficient of degree $j\ge1$ in the log difference has modulus $|\Delta_j|/(2j)$. Cauchy's estimate gives $|\Delta_j|\le12j\,2^j d B_0^{n/2}$ and $\Delta_0=0$.

Pad the transformed approximation nodes $v_l$ to $k$ by repetition. The monic $P(u)=\prod_l(u-v_l)$ vanishes at every approximate node. The absolute coefficient sum of $P^2$ is at most $4^k$. Applying the moment bounds gives

$$
\sum_i P(u_i)^2\le24k\,16^k d B_0^{n/2}.
$$

The forward difference of order $k$ equals $k!(H/k)^k$. Its coefficients have absolute sum $2^k$, hence $\max_i|P(u_i)|\ge(H/(2e))^k$. Combining the last two inequalities proves Claim B.

## 5. Worst-case order

Let $K_\varepsilon(\kappa)$ be the least positive budget sufficient for **every** input of **every** finite dimension, allowing an input-specific approximation. For either distance, sections 2–3 give $O(\log(1/\varepsilon))$ with absolute constants. Section 4 and the distance chain give a lower bound of $\exp(-C_\kappa k)$ on worst-case error, for some finite $C_\kappa>0$. Taking $k=\lfloor\log(1/\varepsilon)/(2C_\kappa)\rfloor$ proves the matching lower order for small $\varepsilon$. At $\kappa=1$ a single atom is exact. For a fixed dimension, $n$ atoms always suffice.
