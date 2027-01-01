# Interval Sobolev spaces and weak evolution

Import `PDEControl` or use the minimal module in the [index](../theorem-index.jsonl). The spatial results below concern real functions on a bounded interval of length $L>0$.

## Distributional derivatives and representatives

[HasIntervalWeakDeriv](../API.md#pdecontrolkdvhasintervalweakderiv) tests against all smooth compactly supported functions inside $(0,L)$. The [H¹ graph](../API.md#intervalh1) requires both $u$ and $v$ to be square integrable and imposes no boundary conditions. The [primitive characterization](../API.md#pdecontrolkdvweakderiv_iff_primitive) identifies $u$ almost everywhere with

$$z(x)=c+\int_0^x v(t)\,dt.$$

[interval_representative](../API.md#interval_representative) supplies absolute continuity and the derivative almost everywhere. [interval_trace_unique](../API.md#interval_trace_unique) gives equality on the whole closed interval for any two continuous representatives of the same class. Evaluate traces on these representatives. Arbitrary point values of an L² class have no such interpretation.

For three successive weak derivatives in L², [h3_representatives](../API.md#pdecontrolkdvh3_representatives) gives simultaneous absolutely continuous representatives for the function and its first two derivatives, with integral identities at every point.

## Trace and compactness

Write $m(w)=\int_0^L |w|^2$. For a continuous representative $u$ with weak derivative $v$, [interval_increment](../API.md#interval_increment) and [interval_trace](../API.md#interval_trace) give

$$|u(b)-u(a)|^2\le |b-a|m(v),\qquad
|u(x)|^2\le 2\big(m(u)/L+L m(v)\big).$$

The second estimate holds at either endpoint. The first follows by applying Cauchy–Schwarz to the primitive. For the second choose a minimizer of $|u|^2$ and compare the minimum with the mean.

[interval_family_member](../API.md#interval_family_member) puts every class with both masses at most $M$ into the family of continuous representatives. For $M\ge0$, [interval_compact](../API.md#interval_compact) proves compactness of its closure in the uniform norm by Arzelà–Ascoli. The theorem is stated for a set of bounded continuous maps, without constructing a separate normed Sobolev quotient.

The [abstract operator result](../API.md#pdecontrolnscutoffcompact_embedding_opnorm_zero) assumes relative compactness of the image of the closed unit ball. For two eventually uniformly bounded operator families converging strongly to zero on a dense set, composition with this embedding gives operator norm decay. This separate argument works in real normed spaces.

## Evolution in the continuous dual

Let $V$ be a real normed space, $T>0$, $y\in C([0,T];V^*)$ and $d\in L^2(0,T;V^*)$. [weak_evolution_iff](../API.md#weak_evolution_iff) identifies the scalar distributional equations for all $v\in V$ with the dual identity

$$y(t)=y(0)+\int_0^t d(s)\,ds,\qquad 0\le t\le T.$$

[weak_evolution_unique](../API.md#weak_evolution_unique) requires equal initial states and equal prescribed derivatives. A nonlinear right hand side would need its own uniqueness argument. [rod_weak_evolution](../API.md#rod_weak_evolution) applies the result to the heat equation with $V$ represented by the zero-trace derivative graph. Its dual forcing pairs as $\langle f,v\rangle-\langle u_x,v_x\rangle$. See the [heat guide](moments.md).
