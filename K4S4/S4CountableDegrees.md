# Finite and countably infinite Kripke degrees in NExt S4

**Status.** Informal proofs in ZFC. Fix a normal extension $L$ of $\mathsf{S4}$
over countably infinitely many variables. Put
$C=\operatorname{Log}(\operatorname{Fr}(L))$, where $\operatorname{Fr}$
uses all Kripke frames in $\mathsf{Type}$. The degree $\deg(L)$ counts
normal extensions of $\mathsf{S4}$ with the same frames as $L$, called
companions here. Each companion lies below $C$, and $C$ itself is a
companion. Write $B+X$ for the least normal logic containing $B$ and the
axioms $X$, and $B+\psi$ for the case of one axiom.

## Finite degrees from maximal sublogics omitting a formula

For each $\theta\in C$, take the logics $M$ in $[\mathsf{S4},C]$ maximal
subject to omitting $\theta$. Equivalently, require

$$
\theta\notin M,\qquad
\theta\in M+\psi\quad\text{for every }\psi\in C\setminus M.
$$

Keep $M$ if every rooted reflexive transitive frame refuting $L$ also refutes
some theorem of $M$. Write $P_C$ for the resulting poset, ordered by inclusion.
Count each $M$ once even if it is maximal for several formulas. The rooted
test suffices because validity passes to generated subframes and a refutation
at a point persists in the subframe it generates. Since $M\subseteq C$, every
$L$-frame already validates $M$. [Generated subframes](../BlokDichotomy/Modal/Kripke/Generated.lean)

**Theorem.** For every positive integer $n$, $L$ has degree $n$ if and only
if $P_C$ is finite and has exactly $n$ antichains, including the empty one.
The companion corresponding to an antichain is its intersection, with the
empty intersection taken to be $C$.

| Degree | Necessary and sufficient shape of $P_C$ |
| --- | --- |
| $1$ | Empty |
| $2$ | One element |
| $3$ | Two comparable elements |
| $4$ | Two incomparable elements or a three-element chain |

*Proof.* If $H$ is a companion, so is every logic in $[H,C]$. For each
$\theta\in C\setminus H$, extend $H$ maximally inside $C$ while omitting
$\theta$. Zorn's lemma applies because the union of a nonempty chain of
normal logics is a normal logic. The resulting $M$ still belongs to $[H,C]$
and hence passes the rooted test. It follows that

$$
H=\bigcap\{M\in P_C\mid H\subseteq M\}.
\tag{1}
$$

Conversely, every **finite** intersection of members of $P_C$ is a companion.
Indeed, on a rooted reflexive transitive frame, validity of $A\cap B$ is
equivalent to validity of $A$ or of $B$. If both fail, choose a refuted
theorem from each, rename their variables apart, and take the disjunction of
their boxes. Both logics prove it, and the two valuations together refute it
at the root. Thus two companions and their intersection agree on rooted
frames. Testing at every point-generated subframe gives agreement on all
frames. [Intersection lemma](Kripke/Degree.lean)

To see which finite intersections coincide, each $M\in P_C$ is meet-prime
in $[\mathsf{S4},C]$. Indeed, if $A,B$ both fail to be contained in $M$,
then $M\vee A$ and $M\vee B$ both contain its omitted formula $\theta$.
Distributivity gives $\theta\in M\vee(A\cap B)$, so $A\cap B$ also fails
to be contained in $M$. To verify distributivity, $\chi\in M\vee A$ means
that $\mathsf{S4}\vdash(\mu\land a)\to\chi$ for some $\mu\in M$ and
$a\in A$. Such consequences form a normal logic containing both factors,
since the factors already admit conjunction, substitution and necessitation.
Given a second implication from $\nu\land b$ with $\nu\in M$ and $b\in B$,
the same $\chi$ follows from $(\mu\land\nu)\land(a\lor b)$, where
$a\lor b\in A\cap B$.

Thus for a finite $D\subseteq P_C$ and $M\in P_C$,

$$
\bigcap D\subseteq M
\quad\Longleftrightarrow\quad
(\exists N\in D)\ N\subseteq M.
\tag{2}
$$

The empty case uses $M\subsetneq C$. For a finite antichain $D$, its elements are
exactly the minimal members of $P_C$ above $\bigcap D$, by (2). Distinct
finite antichains therefore give distinct companions. When $P_C$ is finite,
(1) gives every companion in this way by taking the minimal elements of the
family on the right. When $P_C$ is infinite, its singletons already give
infinitely many distinct companions. $\square$

For $\mathsf{S4}$ itself, completeness gives $C=\mathsf{S4}$ and hence
$P_C=\varnothing$. If $P_C$ is a chain of $n-1$ elements, the degree is $n$.
An antichain of $k$ elements inside $P_C$ gives the lower bound $2^k$
by taking its subsets.

Degree two occurs precisely when there is a **least** normal
$\mathsf{S4}$ extension $B$ whose frames are all
$L$-frames, and $C$ covers $B$ (so $B\subsetneq C$ with no logic strictly
between). Indeed, for any finite degree the companions form the interval
$[B,C]$ with $B=\bigcap P_C$. If $\operatorname{Fr}(D)\subseteq\operatorname{Fr}(L)$,
the rooted intersection lemma makes $D\cap C$ a
companion, so $B\subseteq D\cap C\subseteq D$. Conversely, if such a least
$B$ exists, it lies below $C$ and has the same frames, and every companion
lies in $[B,C]$. A cover then gives exactly the two endpoints.

## Countably infinite degree

Enumerate $C$ as $f_0,f_1,\ldots$. Take any set of axioms $\Gamma\subseteq L$,
possibly infinite, such that every rooted reflexive transitive frame
validating $\Gamma$ validates $L$. Put
$B=\mathsf{S4}+\Gamma$. Form a binary tree $T_B$ of finite membership
decisions. A bit string $s$ belongs to $T_B$ exactly when

$$
 B+\{f_i\mid i<|s|,\ s(i)=1\}
\quad\text{omits every }f_j\text{ with }j<|s|,\ s(j)=0.
$$

There is also a finite-degree test using only these trees. For every $m\ge1$,
$\deg(L)\ge m$ if and only if some $T_B$ has at least $m$ nodes at one level.
Each node is realized by adding its positive decisions to $B$. In the other
direction, take $m$ distinct companions and intersect all of them with $L$
to obtain a common lower bound $B$ with the required frames. Take $\Gamma=B$.
A long enough finite prefix of the enumeration separates all $m$ logics.
Thus exact degree $n$ means that the largest level size across all these
trees is $n$. For an infinite degree the level sizes are unbounded.

**Theorem.** The degree of $L$ is $\aleph_0$ if and only if $P_C$ is
infinite and there is a countable ordinal $\alpha$ with the following
property. For every such $\Gamma$, the nodes of $T_B$ admit ranks below
$\alpha$ which never increase from parent to child, and at most one child
of each node has the same rank as its parent.

*Proof.* The branches of $T_B$ correspond bijectively to $[B,C]$. A logic
in the interval gives its membership decisions. Conversely, add all formulas
marked $1$ on a branch to $B$. A derivation of any formula marked $0$ would
use finitely many additions and would already violate a finite prefix. The
enumeration covers $C$, so these decisions determine the resulting logic.

A ranked tree as above has at most countably many branches. On a branch the
rank drops only finitely many times. After its last drop (or from the root if
there is none), the branch is determined by the unique continuation at
constant rank. There are only countably many possible starting nodes.

Conversely, suppose $T_B$ has countably many branches or finitely many. Start
with the whole tree. At each successor stage retain just those nodes having
two incomparable extensions in the preceding tree. At a limit take the
intersection. These trees are prefix closed. Since there are countably many
nodes, the process stabilizes at a countable stage. Any node in a nonempty
stable tree could be split recursively into two incomparable extensions,
giving $2^{\aleph_0}$ branches of $T_B$. Thus the stable tree is empty.
Assign rank $\xi$ to a node removed between stages $\xi$ and $\xi+1$.
Prefix closure makes the ranks nonincreasing. Two children of rank $\xi$
would keep their parent through stage $\xi+1$, so a parent of rank $\xi$
has at most one child of that rank.

If the degree is $\aleph_0$, every $B$ above is itself a companion. Hence
there are only countably many distinct $B$, each with a countable tree and
at most countably many branches. A single countable ordinal bounds all
their ranks, and the finite-degree theorem gives infinitude of $P_C$.
Conversely, the ranks make each $[B,C]$ countable. The continuum criterion
proves that an uncountable companion class contains an uncountable interval
of exactly this form, with $B\subseteq L$. Hence the whole class is at most
countable. The infinitely many elements of $P_C$ give the lower bound.
$\square$ [Continuum interval criterion](S4ContinuumCriterion.md)

For example, if $P_C$ is a chain of order type $\omega$, every nonempty
subfamily in (1) has a least element. Its intersection is that element, so
the companions are exactly $P_C\cup\{C\}$ and the degree is $\aleph_0$.
Whether any $\mathsf{S4}$ extension has finite degree greater than one or
degree $\aleph_0$ remains open here.

## A degree-one test on finite frames

**Proposition.** If every finite rooted frame validating $L$ has width at
most two, then $L$ has degree one in $\operatorname{NExt}\mathsf{S4}$.
Width at most two means that no point sees three pairwise incomparable
points.

*Proof.* Kracht's splitting description of $\mathsf{S4}.I_2$, the logic of
width at most two, gives a finite family of rooted $\mathsf{S4}$-frames of
width greater than two. $\mathsf{S4}.I_2$ is the least normal extension of
$\mathsf{S4}$ excluding them all. By hypothesis $L$ excludes them, and every
companion $H$ excludes them as well. Hence each $H$ contains $I_2$. Fine's
finite-width theorem now makes each $H$ Kripke complete, so
$H=\operatorname{Log}(\operatorname{Fr}(H))=C$. $\square$
[Kracht, width-two splitting](https://wwwhomes.uni-bielefeld.de/mkracht/html/split-fmp.pdf#page=16) · [Fine, §6](https://doi.org/10.2307/2272340)

Consequently, for every cardinal $1\le\kappa\le\aleph_0$ there is an
$\mathsf{S4}$ extension with **finite-frame degree** $\kappa$ and
**all-frame degree** $1$. Take the greatest modal companion of the
intermediate logic constructed for $\kappa$ by Bezhanishvili, Bezhanishvili
and Moraschini. Their modal transfer gives finite-frame degree $\kappa$ in
$\operatorname{NExt}\mathsf{S4}$. Their intermediate logic extends the
Kuznetsov–Gerčiu logic, whose finite rooted frames have width at most two,
and their Proposition 7.7 identifies these finite-frame semantics under the
transfer. Thus the width-two proposition applies to every logic in this
finite-frame class. Any two distinct members can be distinguished by an
infinite Kripke frame.
[Bezhanishvili, Bezhanishvili and Moraschini, Theorems 5.1 and 5.16, Proposition 7.7 and the proof of Theorem 7.3](https://arxiv.org/html/2307.07209v2)
