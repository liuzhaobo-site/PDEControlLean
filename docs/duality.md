# From an observation inequality to a bounded control operator

## The abstract statement

Let $E$ be a real vector space, $H$ a real inner product space, and $U$ a real Hilbert space. Let $A:E\to H$ and $B:E\to U$ be linear. No norm on $E$ is needed. Fix $C\ge 0$.

[`observability_iff_control`](../API.md#observability_iff_control) proves the equivalence of the following two assertions.

1. Every test vector $\varphi\in E$ satisfies

$$
\|A\varphi\|_H \le C\|B\varphi\|_U.
$$

2. For every datum $z\in H$, there exists a single $g\in U$ with $\|g\|_U\le C\|z\|_H$ such that **all** test vectors satisfy

$$
\langle g,B\varphi\rangle_U=-\langle z,A\varphi\rangle_H.
$$

One control works for all tests simultaneously. Allowing a different control per test with the same uniform bound gives an equivalent existence criterion here. Take $z=A\varphi$ and apply Cauchy–Schwarz to recover observability (the zero case is immediate), then apply the forward implication to obtain a common control. The minus sign corresponds to cancelling a free terminal state. The statement also covers $C=0$.

## Why this works

The inequality implies $\ker B\subseteq\ker A$. Thus $D(B\varphi)=A\varphi$ is well defined on the algebraic range of $B$ and has norm at most $C$. See [range factorization](../PDEControl/Duality/RangeFactor.lean).

For fixed $z$, the functional $u\mapsto-\langle z,Du\rangle$ on that range has norm at most $C\|z\|$. [Hahn–Banach extension](../API.md#exists_extended_control_functional) preserves the bound. Riesz representation in $U$ gives $g$. There is no closed range hypothesis.

For the converse, fix $\varphi$ and take $z=A\varphi$. Cauchy–Schwarz gives $\|A\varphi\|^2\le C\|A\varphi\|\|B\varphi\|$. Treat $A\varphi=0$ separately. [This direction](../API.md#control_implies_observability) does not require completeness of $U$.

## One operator for every datum

[`linear_observation`](../API.md#linear_observation) supplies a bounded real linear map $L:H\to U$ with $\|L\|\le C$. It satisfies the same pairing for $g=Lz$ and takes values in $\overline{\operatorname{ran}B}$. The proof projects individually chosen controls onto this closed subspace. Two admissible controls differ by a vector perpendicular to the observation range, so the projected vector is independent of the initial choice.

For a scalar functional $F$ with $|F(x)|\le C\|Tx\|$, use [`test_dual`](../API.md#test_dual). The representing vector belongs to the closure of the range of $T$. The pairing for this result has a **positive** sign.

## Applying the result to null controllability

Suppose an evolution on a real Hilbert space $X$ has terminal state $S_T z+K_T g$, with bounded maps $S_T:X\to X$ and $K_T:U\to X$. Set $A=S_T^*$ and $B=K_T^*$, with $E=H=X$. The control pairing says that $S_T z+K_T g$ pairs to zero with every terminal test vector. This gives a null control with the same cost bound.

For boundary inputs, first justify boundedness of the terminal map on the chosen control space or prove an appropriate transposition identity on a separating test space. The abstract result alone does not establish admissibility, boundary traces, PDE well-posedness, a Carleman estimate or a complex Hilbert space theorem. The [terminal operator module](../PDEControl/Duality/Terminal.lean) formalizes the bounded-operator step. See the [Lean examples](../checks/Example.lean) for applications.

## Three different control questions

Let $H,X,U$ be real Hilbert spaces. Fix bounded linear operators $S:H\to X$ and $K:U\to X$. The initial and terminal spaces may differ. Let $C\ge0$.

- [Approximate reachability](../API.md#approximate_iff_observation_injective) means $\overline{\operatorname{ran}K}=X$. This holds exactly when $K^*$ is injective. It gives no uniform cost bound.
- [Exact reachability with cost C](../API.md#exact_control_iff_observability) asks for $Ku=x$ with $\|u\|\le C\|x\|$ for every $x$. This is equivalent to $\|\varphi\|\le C\|K^*\varphi\|$.
- [Null controllability with cost C](../API.md#null_control_iff_observability) only asks to cancel $Sz$. Its dual inequality is $\|S^*\varphi\|\le C\|K^*\varphi\|$. For example, $S=0$ admits the zero control even if $K=0$.

## Minimum-norm control

[`linear_null_control`](../API.md#linear_null_control) gives a bounded operator $L$ with $Sz+KLz=0$ and $Lz\in\overline{\operatorname{ran}K^*}$. For any other null control $v$, the difference $v-Lz$ belongs to $\ker K$. The two components are orthogonal, so [`control_pythagoras`](../API.md#control_pythagoras) gives

$$
\|v\|^2=\|Lz\|^2+\|v-Lz\|^2.
$$

Thus equality of the two control norms forces $v=Lz$. [`unique_minimal_null_control`](../API.md#unique_minimal_null_control) packages the existence, norm bound and uniqueness for every initial datum in a single theorem. It does not assert uniqueness among controls with larger norm.
