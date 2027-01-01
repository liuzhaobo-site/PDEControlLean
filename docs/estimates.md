# Finite observations, interval regularity and stability

## Stokes observations

Import `PDEControl.Duality.StokesEhrling`. Let $J:V\to H$ be the compact inclusion of the [Stokes energy space](stokes.md) for a regular domain, and let $e_i$ be any of its Stokes spectral bases in $H$. Given $\varepsilon>0$, [stokes_ehrling](../API.md#pdecontroldualitystokes_ehrling) gives a finite set $F$ of index and natural weight pairs such that for all $v\in V$,

$$
\|Jv\|^2\le\varepsilon\|v\|_V^2+
\sum_{(i,n)\in F}n|\langle e_i,Jv\rangle|^2.
$$

The basis separates states by uniqueness of coefficients. Compactness of the image of the unit ball after closure gives the finite selection. [stokes_ehrling_L2](../API.md#pdecontroldualitystokes_ehrling_l2) uses that selection for all Bochner L² trajectories over a given measure. Neither a rate for the number of coefficients nor local observability follows from this estimate.

For other compact maps and separating continuous linear tests use [d3_ehrling_finite](../API.md#noslipdd3_ehrling_finite) or [d3_ehrling_L2](../API.md#noslipdd3_ehrling_l2). The [compact_rows](../API.md#pdecontroldualitycompact_rows) theorem gives common compact sets for $TJu$ and $J^*Nu+N^*Ju$ when $J$ is compact, $T,N$ vary in compact operator families and $\|u\|\le1$.

## Interval data and boundary conditions

Import `PDEControl.Duality.EnergySlices`. The input type is `PDEControl.KdV.IntervalL2`. [norm_zeroExtend](../API.md#pdecontroldualitynorm_zeroextend) preserves the L² norm when extending to a longer interval. For a weak derivative of a zero extension in several dimensions use [extend_derivative](../API.md#noslippushextend_derivative), which requires Dirichlet data.

On a positive length interval [weakDeriv_iff_residual](../API.md#pdecontroldualityweakderiv_iff_residual) identifies the weak derivative graph with the kernel of a bounded linear map. The mean correction in the reconstruction allows arbitrary traces. [dirichletSlice_iff](../API.md#pdecontroldualitydirichletslice_iff) additionally enforces a zero primitive at the right endpoint with integration starting at zero.

[energy_slice_h1](../API.md#pdecontroldualityenergy_slice_h1) gives `IntervalH1` for almost every time. To pass to every time, [energy_time_slice](../API.md#pdecontroldualityenergy_time_slice) requires compatible initial gradient data and a time derivative represented by another energy pair at every time, with derivatives taken within the closed interval. The reconstructed gradient agrees with the original L² gradient almost everywhere.

Import `PDEControl.Duality.ComplexJets` for [complexH3_iff_components](../API.md#pdecontroldualitycomplexh3_iff_components). Real test functions determine the complex distributional derivative. [complexSobolevGraph_iff_components](../API.md#pdecontroldualitycomplexsobolevgraph_iff_components) treats $f=v'+v'''$ with $v(0)=v(L)=v'(L)=0$. This is an equivalence of Sobolev graphs. Identifying an independently constructed generator with that graph requires a separate theorem.

## Trajectory comparison

Import `PDEControl.Duality.TrajectoryComparison`. For absolutely continuous trajectories satisfying their equations almost everywhere, [trial_gronwall](../API.md#pdecontroldualitytrial_gronwall) bounds the distance at any $t\in[a,b]$ by

$$
e^{K(b-a)}\left(\|u(a)-v(a)\|+\int_a^b\|f(s,v(s))-g(s,v(s))\|\,ds\right).
$$

Only the first vector field needs the uniform spatial Lipschitz bound almost everywhere. The mismatch along the second trajectory must be integrable. The theorem assumes both trajectories exist.

See the [source inventory](../extraction-sources.json) and [attribution notes](../NOTICE.md) for the exact scope of the adaptations.

## Singular Gronwall

`import PDEControl.Estimates.SingularGronwall` · `MeasureTheory` · 16 theorems

For a nonnegative, bounded, interval-integrable function satisfying
$$
f(t)\le C\int_0^t\frac{f(s)}{\sqrt{t-s}}\,ds
$$
throughout the interval, use [the vanishing theorem](../API.md#eq_zero_of_le_mul_integral_div_sqrt) with $C\ge0$. For Picard iterates starting at zero with nonnegative, time-monotone profiles and the stated recursive inequality, use [the uniform bound](../API.md#exists_uniform_bound_of_singular_picard_ineq). Check the precise kernel exponent before reuse.

## Parametric contraction

`import PDEControl.Estimates.ParametricContraction` · `FixedPoint` · 43 theorems

[Uniform local existence and uniqueness](../API.md#parametriccontraction_existsunique_fixedpoint) uses common positive constants across the family of complete normed spaces. Supply both the quadratic growth estimate and the difference estimate on the prescribed ball and parameter interval. Uniqueness is local. [Lipschitz dependence](../API.md#parametricfixedpt_lip) requires a separate parameter estimate.

## Gaussian moments

`import PDEControl.Estimates.GaussianMoment` · `Real` · 35 theorems

For $a>0$, $t\ge0$ and a natural number $p$, [polynomial absorption](../API.md#pow_mul_exp_neg_mul_le) gives
$$
t^p e^{-at}\le \left(\frac{p}{ae}\right)^p.
$$
Use [Gaussian tail convergence](../API.md#tendsto_gaussiantailmoment_attop) for the corresponding large-cutoff limit.

## Periodic mollifiers

`import PDEControl.Estimates.PeriodicMollifier` · `UnitAddTorus` · 39 theorems

[Uniform approximation](../API.md#tendsto_realperiodicmollify_uniform) assumes a continuous real function of period one. [Derivative commutation](../API.md#realperiodicmollify_deriv) has additional hypotheses. General domains and vector-valued boundary traces require separate arguments.
