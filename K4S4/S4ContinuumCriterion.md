# A criterion for continuum degree in NExt S4

**Status.** This is an informal proof in ZFC. The repository has Lean proofs of
the rooted-frame and indexed-construction lemmas used below.

Fix a normal extension $L$ of $\mathsf{S4}$ over countably infinitely many
variables. Write $\operatorname{Fr}(L)$ for all its validating Kripke frames in
$\mathsf{Type}$ and $C=\operatorname{Log}(\operatorname{Fr}(L))$ for their
logic. A *companion* here is an extension of $\mathsf{S4}$ with exactly these
frames. Write $B+P$ for the least normal logic containing $B$ and the formulas
in $P$.

**Theorem.** $L$ has degree $2^{\aleph_0}$ in $\operatorname{NExt}\mathsf{S4}$
if and only if there are axioms $\Gamma\subseteq L$ and a formula
$\psi_s\in C$ at every node $s$ of the full binary tree $2^{<\omega}$
satisfying both conditions below.

1. Every reflexive transitive Kripke frame validating $\Gamma$ validates $L$.
2. Along each finite path, adding the formulas marked $1$ to
   $\mathsf{S4}+\Gamma$ leaves every formula marked $0$ underivable.

More precisely, the bit $s(i)$ records the choice at the prefix
$s{\upharpoonright}i$. Put
$$
P_s=\{\psi_{s{\upharpoonright}i}\mid i<|s|,\ s(i)=1\},\qquad
N_s=\{\psi_{s{\upharpoonright}i}\mid i<|s|,\ s(i)=0\}.
$$
Condition 2 is $((\mathsf{S4}+\Gamma)+P_s)\cap N_s=\varnothing$ for every
finite $s$. The next formula may depend on all preceding choices. Only
finitely many tree labels enter each derivability test. $\Gamma$ may be infinite.

Equivalently, there is a companion $B\subseteq L$ for which the interval
$[B,C]$ is uncountable. The converse proof finds such an interval as soon as
$L$ has uncountably many companions. Thus **every uncountable degree in this
lattice is the continuum**, without the continuum hypothesis. The argument
leaves open whether any finite degree greater than one occurs, or whether
$\aleph_0$ occurs. [CZ98, Problem 10.5](https://academic.oup.com/book/52910/chapter-abstract/421942864)

## What the tree proves inside an interval

Every companion $H$ is contained in $C$. Every logic in $[H,C]$ is also a
companion, since $\operatorname{Fr}(C)=\operatorname{Fr}(H)=\operatorname{Fr}(L)$
and validity reverses inclusion of logics. With $B=\mathsf{S4}+\Gamma$,
condition 1 and $\Gamma\subseteq L$ put $B$ in this situation.

For any $B\subseteq C$ in the lattice, a tree as in condition 2 with labels
in $C$ gives continuum many logics in $[B,C]$. For each infinite branch $b$ take
$$
H_b=B+\{\psi_{b{\upharpoonright}i}\mid b(i)=1\}.
$$
If $b(j)=0$, a proof of $\psi_{b{\upharpoonright}j}$ in $H_b$ would use only
finitely many added axioms. A prefix longer than $j$ and all their indices would
then violate condition 2. Thus two branches give distinct logics at their
first differing bit. The countability of the formula language gives the
matching upper bound.

Conversely, an uncountable interval $[B,C]$ supplies such a tree. In any
uncountable collection of distinct logics, some formula belongs to uncountably
many members and is omitted by uncountably many. Otherwise, discarding the
countable side for each of the countably many formulas would leave at most
one logic. Split the interval recursively in this way, keeping both uncountable
parts at each node. Each chosen formula belongs to $C$. At every finite path
there is a member of $[B,C]$ containing $P_s$ and omitting $N_s$. It contains
$B+P_s$, proving condition 2. This also gives a direct proof of the interval
cardinality bound in this setting. [Aguilera, Bezhanishvili and Takahashi, Lemma 3.2](https://doi.org/10.1017/S1755020326101269)

## Finding one interval in an uncountable class of companions

Give the set of logics the topology of agreement on finitely many formulas.
Its basic neighborhoods specify membership or omission for finitely many
formulas, so it has a countable base.

**Lemma.** The intersection of any nonempty compact family $K$ of companions
is a companion.

*Proof.* Write $D=\bigcap K$. Every $L$-frame validates $D$. Suppose a rooted
reflexive transitive frame $F$ refutes $L$. For every $H\in K$, some theorem
of $H$ fails on $F$. Thus the open sets $\{H\in K\mid\varphi\in H\}$ for
formulas $\varphi$ refuted on $F$ cover $K$. Finitely many suffice, say
$\varphi_1,\ldots,\varphi_m$. Each $H\in K$ contains at least one of them.

Rename the variables of these formulas into disjoint sets, writing
$\varphi_i'$ for the results. The formula $\bigvee_{i=1}^m\Box\varphi_i'$
belongs to every $H\in K$, by substitution, necessitation and propositional
reasoning. On $F$ the refuting valuations combine into one valuation, and the
root sees every refutation point. So this formula of $D$ fails at the root.
For an arbitrary frame validating $D$, the $\mathsf{S4}$ axioms give
reflexivity and transitivity. Each point-generated subframe validates $D$
and hence validates $L$ by the rooted argument. It follows that the whole
frame validates $L$. $\square$
[Rooted intersection lemma](../BlokDichotomy/Modal/Kripke/Degree.lean) · [Validity on generated subframes](../BlokDichotomy/Modal/Kripke/Generated.lean)

Now let $\mathcal E$ be the uncountable set of companions of $L$. Suppose,
for a contradiction, that $[A,C]$ is countable for every $A\in\mathcal E$.
Choose $T\in\mathcal E$ such that every basic neighborhood of $T$ meets
$\mathcal E$ in uncountably many points. Such a $T$ exists because the union
of all basic neighborhoods meeting $\mathcal E$ countably covers only
countably many members of $\mathcal E$.

Enumerate the formulas as $f_0,f_1,\ldots$. Starting with
$A_{\varnothing}=T$, construct a companion $A_s\subseteq T$ at each node
which contains $P_s$ and omits $N_s$. At node $s$, choose a companion $D_s$
that agrees with $T$ on $f_0,\ldots,f_{|s|-1}$, contains $P_s$, and omits
some $\psi_s\in A_s$. Indeed, agreement on that finite list and inclusion of
$P_s$ describe a neighborhood of $T$. Of its uncountably many companions,
at most countably many contain $A_s$, since those lie in $[A_s,C]$. Set
$$
A_{s1}=A_s,\qquad A_{s0}=A_s\cap D_s .
$$
The lemma for a two-element family makes both children companions. They keep
the earlier choices and differ on $\psi_s\in C$.

The family $K=\{T\}\cup\{D_s\mid s\in2^{<\omega}\}$ is compact. Every
neighborhood of $T$ contains all $D_s$ beyond a finite tree level, leaving
only finitely many exceptions. By the lemma, $B=\bigcap K$ is a companion.
Every $A_s$ is a finite intersection of members of $K$, so $B\subseteq A_s$.
Consequently $B+P_s\subseteq A_s$ omits $N_s$ for every finite $s$. The tree
therefore gives continuum many logics in $[B,C]$, contradicting the assumption.

We have obtained a companion $H$ with $[H,C]$ uncountable. Intersecting $H$
with $L$ gives a companion $B_0\subseteq L$ by the lemma. The interval
$[B_0,C]$ still contains $[H,C]$. Its tree and $\Gamma=B_0$ meet both
conditions of the theorem. $\square$

## Two ways to apply the result

**A sufficient condition from the indexed construction.** Write $M$ for its
base logic, $C_M=\operatorname{Log}(\operatorname{Fr}(M))$, and $\chi_n$ for
its coding formulas. Suppose every $M$-frame validates $L$ and infinitely
many $\chi_n$ are valid on every $L$-frame. Then $L$ has continuum degree.

Indeed, the first assumption says $L\subseteq C_M$. Take $B=L\cap M$.
Since $M$ and $C_M$ have the same frames, preservation of frame equivalence
under binary intersection makes $B$ a companion of $L\cap C_M=L$.
From the second assumption choose distinct $n_k$
with $\chi_{n_k}\in C$. Label every node at level $k$ by $\chi_{n_k}$.
For each omitted label $\chi_n$, the indexed logic $M+\{\chi_j\mid j\ne n\}$
contains $B$ and all the positive labels on that path, yet omits $\chi_n$ by
the construction's membership lemma. This proves condition 2 with $\Gamma=B$.
[Indexed construction](Construction.md) · [Intersection theorem](Kripke/Degree.lean)

In particular, the **single-axiom extension** $\mathsf{S4}+\neg\phi_r$ has
continuum degree. Here $\phi_r$ is the construction's root formula. Every
$M$-frame validates $\neg\phi_r$, and each
$\chi_n=(\phi_r\to\neg\Diamond\phi_{e_n})$ follows propositionally from
$\neg\phi_r$. This places the extension below $C_M$ and supplies every label.
[Root formula and coding formulas](Construction/Basic.lean) · [Validity of the root negation](Construction/Kripke.lean)

**A necessary condition on finite chains.** If $L$ has continuum degree, every
nonempty finite reflexive linear order validates $L$. Equivalently,
$L\subseteq\mathsf{Grz.3}$, the logic of these chains. [CZ98, §12.4, Theorem 12.23](https://academic.oup.com/book/52910/chapter-abstract/421942874)

To see this, suppose the $n$-point chain refutes $L$. Any preorder with a strict chain
$x_0<\cdots<x_{n-1}$ maps onto the $n$-point chain by a bounded morphism.
Send $w$ to the least $i$ with $wRx_i$, using $n-1$ if there is none.
Transitivity makes the map monotone, and each $x_i$ maps to $i$. For the back
condition at $w$, use $w$ itself for its own image and $x_j$ for every larger
target $j$. Validity passes to the image. Thus every $L$-frame has fewer than
$n$ clusters in each strict chain. The complete logic $C$ has this same finite
depth bound and so has degree one in $\operatorname{NExt}\mathsf{K4}$ by the
finite-depth theorem. Restricting to $\mathsf{S4}$ companions gives degree one
for $C$ and hence for $L$. The converse fails already at $\mathsf{S4}$, which
all finite reflexive chains validate and whose completeness gives it degree
one in its own extension lattice. [Finite-depth theorem, after Definition 4.24](https://arxiv.org/html/2511.19747v2#S4) · [S4 completeness](../BlokDichotomy/Modal/Kripke/Correspondence.lean)
