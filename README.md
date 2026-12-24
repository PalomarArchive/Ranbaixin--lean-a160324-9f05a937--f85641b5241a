# An exact slice criterion for square, pentagonal and hexagonal sums

Let $N=6n+1$ and $D=40885=5\cdot13\cdot17\cdot37$. For all nonnegative integers $n,t,u,v$ satisfying

$$N=D(u^2+v^2)+2t^2,$$

there are integers $x,y,z$ with $y,z>0$ such that

$$
n=x^2+\frac{y(3y-1)}2+z(2z-1),
\qquad 3y+2z+2x-1=2t.
$$

More precisely, fix $N=Dm+2t^2$ with $t,m\ge0$. The following are equivalent.

1. $m$ is a sum of two squares.
2. The two displayed equations in $x,y,z$ have an integral solution.
3. They have an integral solution with $y,z>0$.

The sign of $x$ matters in the second equation. Replacing $x$ by $|x|$ in the first equation gives a triple counted by [OEIS A160324](https://oeis.org/A160324). This criterion has no size threshold. Each admissible $t$ prescribes the first coordinate of an integral point on the sphere of squared radius $12n+2$.

The full question asks for a nonnegative representation for every $n$. Jaime Nistal's [preprint, Theorem 1 and Sections 2–3](https://aixiv.online/html/2612.05540v1) reports eventual representation with nonnegative indices. In that theorem take $m=4$ and $h=1$. We have $\gcd(h,m-2)=1$, and neither endpoint $4,6$ is $2$ modulo $32$. The preprint thus covers all sufficiently large indices, including the large members of our families. It supplies no numerical starting point here. Our focus is the all-size criterion, the prescribed slice and the binary forms excluded in Section 3. We make no priority claim for the existence of infinitely many represented squarefree values.

## 1. Orienting a planar representation

Set $r=u+v$, $s=|u-v|$ and $e=2t$. Then $r\ge s\ge0$ and

$$D(r^2+s^2)+e^2=12n+2.$$

The key lemma, [orient](Solution.lean#L164), works for all integers $r\ge s\ge0$ and even $e$ satisfying the displayed norm congruence modulo $12$. It gives integers $B,C$ with

$$
B^2+C^2=D(r^2+s^2),\quad 0\le C\le2B,\quad
B-2e\equiv1\pmod6,\quad C-5e\equiv5\pmod{12}.
$$

A certificate uses integral matrices $M$ with $M^\mathsf{T} M=D I_2$. Write $(B,C)^\mathsf{T}=M(r,s)^\mathsf{T}$. The two congruences depend only on the three residues of $r,s,e$ modulo $12$. Each row of the [table](Solution.lean#L88) contains two matrices $M_0,M_1$ and two integers $0<j<k$. For each admissible residue triple, at least one row gives the required congruences with both matrices. For every row the sector inequalities hold for $M_0$ on the rays $(1,0),(k,j)$ and for $M_1$ on $(k,j),(1,1)$. These are the two finite checks [cut_valid and residue_cover](Solution.lean#L109).

If $ks\le jr$, use $M_0$ and the identity

$$j(r,s)=(jr-ks)(1,0)+s(k,j).$$

If $ks>jr$, use $M_1$ and

$$(k-j)(r,s)=(r-s)(k,j)+(ks-jr)(1,1).$$

Both decompositions have nonnegative coefficients on the right. The sector inequalities follow by linearity. The Gram identities give the exact norm. Lean checks the 18 rows and the residue condition by kernel reduction. All subsequent steps use the resulting lemmas.

## 2. Recovering the polygonal indices

Write $B=2e+1+6q$ and $C=5e+5+12l$ for integers $q,l$. Set

$$x=-e-1-q-2l,\qquad y=e+1+2l,\qquad z=q-l.$$

These choices give

$$
6x=e-B-C,\quad 6y-1=e+C,\quad 3(4z-1)=e+2B-C.
$$

Since $e\ge0$ and $0\le C\le2B$, both $y$ and $z$ are positive. The slice equation follows by substitution. The norm identity becomes

$$
24x^2+(6y-1)^2+3(4z-1)^2
=2(e^2+B^2+C^2)=24n+4.
$$

This proves [slice](Solution.lean#L275). The [conversion to the finite count](Solution.lean#L214) uses $|x|$ and the elementary bounds $y^2\le y(3y-1)/2$ and $z^2\le z(2z-1)$. It yields [positive](Solution.lean#L284) for the exact count in the [formal problem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/160324.lean#L30-L70).

Equivalently, to apply the input criterion one may look for $t,m\ge0$ with $N=Dm+2t^2$ and with every prime $3$ modulo $4$ dividing $m$ to an even exponent. The [valuation version](Solution.lean#L289) uses Mathlib's two-square theorem.

**Converse on a fixed slice.** Suppose $N=Dm+2t^2$ with $t,m\ge0$. Any integer solution of the two equations at the start, even with unrestricted $y,z$, gives

$$Dm=(t-3x)^2+(4z+x-t-1)^2.$$

Indeed $6y-1=4t+1-4z-4x$, and substitution in the completed squares gives the identity. Since the prime factors of $D$ are all $1$ modulo $4$, each prime $3$ modulo $4$ has the same valuation in $m$ as in $Dm$ when $m>0$. The two-square theorem therefore gives $m=u^2+v^2$, also immediate for $m=0$. Thus on these slices, existence of an integral solution is equivalent to the input test. The forward construction then supplies one with $y,z>0$. The proof of [project](Solution.lean#L421) works with any nonnegative remainder in place of $Dm$. See [slice_iff](Solution.lean#L457) and [signed_slice_iff](Solution.lean#L468) for the two equivalences. The formal statements use the completed-square identity, equivalent over the integers to the first equation in $x,y,z$.

For example, $n=1\,005\,601$ has $N=6\,033\,607=D+2\cdot1731^2$. With $u=1,v=0$ one choice is $(B,C)=(277,71)$. The construction gives $(x,y,z)=(519,589,329)$.

## 3. Squarefree arguments and excluded binary forms

The [unbounded family](Solution.lean#L334) takes $N=Dp$, with $p>37$ a prime congruent to $1$ modulo $12$. The two-square theorem applies to $p$ and $t=0$ works. The proof includes an elementary [source of such primes](Solution.lean#L297). For $b\ge3$, let $w=2b!$ and take any prime $p$ dividing $w^4-w^2+1$. Then $p>b$, $w^6\equiv-1\pmod p$ and $-w^2$ has order three modulo $p$. Thus $p\equiv1\pmod{12}$.

A separate criterion by [@para1lel, PR 333256, fromBinary](https://github.com/para1lel/open-math-agents/blob/2f1030066655ef5335b2d2ea7bb9946b737cd28a/reductions/OeisA160324.conjecture1.R3.H1.R1.lean#L360-L366) needs $7\mid N-6Z^2$ for some integer $Z$. The following variant excludes every such $Z$. For any sufficiently large prime $p\equiv1\pmod{12}$, put

$$
q=\begin{cases}
61 & p\bmod7\in\{1,2,4\},\\
1 & p\bmod7\in\{3,5,6\}.
\end{cases}
\qquad N=Dqp.
$$

Here $61=5^2+6^2$ and $61\equiv1\pmod{12}$. Thus $qp$ is a sum of two squares, $N$ is squarefree for $p>61$, and $n=(N-1)/6$ is integral. Since $D\equiv5$ and $61D\equiv4\pmod7$, this choice puts $N$ in $\{1,2,4\}$ modulo seven. $6Z^2$ ranges over $\{0,3,5,6\}$. See [avoid_seven](Solution.lean#L357) and [separate_tail](Solution.lean#L381). The latter supplies such examples above every bound, including the million-index cutoff.

At $p=157$ we have $q=1$, $157=6^2+11^2$ and $n=1\,069\,824$. The signed choice $(-844,437,189)$ gives the slice $2t=0$. The nonnegative representation uses $844$ in the square.

### Comparison with other constructive criteria

[iLvoznyi's preprint, version 1.0.0](https://doi.org/10.5281/zenodo.24763614) presents an argument for the full conjecture under GRH. Its unconditional results include the ternary form $Q_{2916}$, the binary constructions $K(p_0)$ and an analysis of a sieve obstruction on rational slices (T05). We take a representation of the input ternary form as a hypothesis and make no assertion that a sieve will produce it.

The five specific choices $p_0\in\{1,7,13,19,91\}$ in that paper's $K(p_0)$ construction require $N=p_0 a^2+6b^2$. **None of these five choices can give the family from separate_tail.** For $p_0=7,91$ this follows modulo seven. For $p_0=1,13,19$ respectively, $-6p_0$ is $11,7,5$ modulo $17$, all nonsquares. Since $17\mid N$, reducing $p_0^2a^2\equiv-6p_0 b^2$ modulo $17$ forces $17\mid a,b$. This contradicts squarefreeness. The [modular exclusion](Solution.lean#L507) and [unbounded family](Solution.lean#L521) concern just the five listed parameters. The Lean proof checks the three anisotropic forms over the field of 17 elements by [finite reduction](Solution.lean#L479). This exclusion makes no assertion for other parameters or other tests in the cited work.

The preprint's form $Q_{2916}=28u^2-8uv+70v^2+2187z^2$ has symmetric matrix determinant $2\cdot1458^2$. Our input form has determinant $2\cdot40885^2$. Neither number $1458,40885$ divides the other, so an integral linear substitution cannot transform either form identically into the other. The represented sets overlap. For example $Q_{2916}(-472,1,9)=6\,418\,945$, the value above.

[@vovakirdan's PR 273244](https://github.com/lefttosolve2/open-math-agents/pull/273244) adapts the level-27 cap criterion from that preprint. It projects to $4N-u^2=27g^2d$ with $-2$ a square modulo $d$. The cap condition and remaining moment estimates concern this different projection.

## 4. Scope and prior work

- [Zhi-Wei Sun, On universal sums of polygonal numbers, Theorem 1.7(i)](https://arxiv.org/pdf/0905.0635v22#page=5) allows signed polygonal indices. His Conjecture 1.3(ii) also asks about the range of the representation count.
- [Square divisors and nonnegative representations](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000003&version=1) covers every $N$ with a nontrivial square divisor. [Short prime paths](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000002&version=1) concerns reachability on a fixed sphere. The present proof produces an explicit point on one prescribed slice.
- The definitions come from The Formal Conjectures Authors. Portions of the proof of the conversion are adapted from Left to Solve, copyright 2026 Guillaume Baud and contributors. The final conversion follows @perturbedmuffin via [@vubui's PR 195310](https://github.com/lefttosolve2/open-math-agents/pull/195310) and [Ranbaixin's PR 247552](https://github.com/lefttosolve2/open-math-agents/pull/247552). The source preserves Apache-2.0 notices. Under the direction of Ranbaixin, OpenAI Codex developed the planar certificate, proof and Lean draft. A separate Codex check suggested the fixed-slice converse and supplied the overlapping example for $Q_{2916}$.

The squarefree branch in PR 247552 quantifies over every $n>10^6$ with squarefree $6n+1$. The criterion here leaves all inputs for which no suitable $t,m$ exist. For instance $N\equiv1,4\pmod5$ cannot occur in $N=Dm+2t^2$. No conclusion about the absence of polygonal representations follows from failure of this test.

## 5. Local comparison

The determinant comparison with $Q_{2916}$ and the numerical examples are informal. The [comparison challenge](Challenge.lean) states twelve theorems in the namespace `PlanarTransfer`. The [solution](Solution.lean) imports only Mathlib modules. The two files share the definitions of the original count. [comparator.json](comparator.json) lists the targets. The project uses Lean 4.35.0 with Mathlib pinned in [lake-manifest.json](lake-manifest.json).
