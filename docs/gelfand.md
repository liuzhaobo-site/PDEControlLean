# Energy evolutions and compactness

The local results below use the namespace `PDEControl.Duality`. Import `PDEControl.Duality.LionsMagenes` for traces in time and `PDEControl.Duality.AubinLions` for compactness. Both reuse the same distributional test condition. Importing `PDEControl` supplies both modules.

## Which assumptions are needed?

Let $V$ be a real normed space, $H$ a real inner product space and $J:V\to H$ a bounded linear injection with dense range. [GelfandTriple](../API.md#gelfandtriple) records these data. The [pivot](../API.md#pivot) map $P:H\to V^*$ satisfies $(Ph)(v)=\langle h,Jv\rangle_H$. It is injective and has norm $\|J\|$. Completeness is requested by the results that use it. No identification of $V$ with its dual is required. This definition assumes neither reflexivity of $V$ nor norm density of $P(H)$ in $V^*$. For example, the inclusion $\ell^1\to\ell^2$ has dense range, but its pivot image in $\ell^\infty$ is contained in the proper closed subspace $c_0$.

On $(0,T)$, [EnergyEvolution](../API.md#energyevolution) takes $u\in L^2(0,T;V)$ and $d\in L^2(0,T;V^*)$. For each $v\in V$ and each real smooth compactly supported test $\varphi$, it asks for

$$
\int_0^T \varphi'(t)\langle Ju(t),Jv\rangle_H\,dt
=-\int_0^T\varphi(t)d(t)(v)\,dt.
$$

[dual_tests_iff](../API.md#dual_tests_iff) proves the equivalence between these scalar tests on dual data and the vector distributional derivative. [energy_vector_tests](../API.md#energy_vector_tests) applies it to $PJu$. This is the connection between the interval test functions of the KdV library and the TauCeti proofs.

## Lions–Magenes

For complete $V,H$, [lions_magenes](../API.md#lions_magenes) produces $w\in C([0,T];H)$ agreeing with $Ju$ almost everywhere. For every $s,t\in[0,T]$,

$$
\|w(t)\|_H^2-\|w(s)\|_H^2=2\int_s^t d(r)(u(r))\,dr.
$$

The same representative gives [WeakEvolution](../API.md#weakevolution) for $Pw$. When $T>0$, [pivot_primitive](../API.md#pivot_primitive) gives the Bochner integral formula and [pivot_representative_unique](../API.md#pivot_representative_unique) proves uniqueness on the closed interval. Changing a representative outside the interval has no effect. The endpoints are values in $H$, with no asserted membership in $V$.

For two trajectories, [lions_magenes_pair](../API.md#lions_magenes_pair) integrates the sum of the two cross pairings. Use [lions_magenes_bound](../API.md#lions_magenes_bound) for a uniform bound from mean square energy and absolute dual work.

## Aubin–Lions

Assume $J$ is compact and $H$ is complete. For a sequence of energy evolutions with uniform bounds on $\|u_n\|_{L^2(V)}$ and $\|d_n\|_{L^2(V^*)}$, [aubin_lions_L2](../API.md#aubin_lions_l2) gives a strictly increasing subsequence and strong convergence of the projected trajectories in the Bochner space $L^2(0,T;H)$. [aubin_lions](../API.md#aubin_lions) gives the equivalent function-level limit measured by `eLpNorm`. These conclusions give no strong convergence of the gradients or convergence of the full sequence.

The upstream [general proof](../TauCeti/Analysis/Sobolev/AubinLions/Basic.lean) also treats $1\le p\le\infty$ and $1<r\le\infty$ with its own vector derivative hypotheses. The PDEControlLean interface uses $p=r=2$.

## Stokes example

Use [stokes_triple](../API.md#stokes_triple) and [stokes_triple_compact](../API.md#stokes_triple_compact) for the regular domains in the [Stokes guide](stokes.md). The existing energy inclusion supplies density, injectivity and compactness. [stokes_lions_magenes](../API.md#stokes_lions_magenes) gives the continuous solenoidal state and work identity. [stokes_aubin_lions](../API.md#stokes_aubin_lions) gives strong subsequential convergence. The [finite spectral estimates](estimates.md) remain available for explicit observations. Neither application assumes a solution exists without the stated energy and time derivative hypotheses.

## External spatial results

Use the offline reference catalog for work on general open sets and bounded Lipschitz domains.

```sh
python3 search.py --external "Sobolev gradient" --json
python3 search.py --external "zero trace" --json
python3 search.py --external "Rellich compact embedding" --json
```

[The reference records](../external-sobolev.json) include each declaration name, source line, revision, file digest and scope. W1p represents real functions and their weak gradients. The intrinsic boundary trace results require a bounded Lipschitz domain in the specified finite-dimensional setting and finite exponent. The boundary measure is Hausdorff measure in codimension one. The kernel identifies the zero boundary subspace. For subcritical compactness check the strict dimension inequality in the source.

These spatial modules are external. Use an independent checkout of the pinned upstream revision for them. The local package already supplies a subset of modules under `TauCeti`. Combining that subset with another version on the same Lean search path risks duplicate modules. See [source attribution](../NOTICE.md).
