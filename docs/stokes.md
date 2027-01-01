# From the Stokes form to a controlled evolution

Import `PDEControl.Duality.StokesEvolution` for the entire argument. Use `PDEControl.Domain.A.StokesBasis` for the abstract compact operator result alone. The [domain guide](domains.md) defines the state and gradient spaces. The [source manifest](../domain-sources.json) records the adapted NS modules.

## Which theorem should I use?

| Task | Declaration |
|---|---|
| Diagonalize a compact injective self-adjoint operator on a real Hilbert space | [eigenfamily](../API.md#noslipmodeseigenfamily) |
| Obtain positive reciprocal rates with finite sublevels | [compact_positive_basis](../API.md#noslipanalysisacompact_positive_basis) |
| Obtain the Stokes inverse and eigenbasis together | [coercive_compact_inverse](../API.md#noslipanalysisacoercive_compact_inverse) |
| Test membership in the energy space by Fourier coefficients | [energy_series](../API.md#noslipformspectrumenergy_series) |
| Reconstruct an L² trajectory on a common full measure set | [assemble](../API.md#noslipseriesassemble) |
| Apply the abstract generator framework | [stokes_shifts](../API.md#stokes_shifts) and [stokes_heat_eq](../API.md#stokes_heat_eq) |
| Identify the operator graph by a right derivative | [stokes_generator](../API.md#stokes_generator) |
| Transfer forced trajectories or apply full-state controls | [stokes_duhamel](../API.md#stokes_duhamel) and [stokes_distributed_null](../API.md#stokes_distributed_null) |

## The variational operator

Let $D$ be an open bounded connected region in positive Euclidean dimension with the smooth local defining functions required by `NoSlip.NS.Regular`. Write $H$ for the real solenoidal state space with zero weak normal trace and $V$ for the zero-boundary energy space realized by gradients. The injection $J:V\to H$ is compact with dense range. Completeness of $V$ gives a solution operator $J^*$. The [inverse](../API.md#noslipforminverse) is $G=JJ^*$.

The graph `Stokes u f` expresses the variational relation
$\langle \nabla u,\nabla v\rangle=\langle f,v\rangle$ for every admissible Dirichlet test velocity. [stokes_iff](../API.md#noslipformstokes_iff) proves that it holds exactly when $Gf=u$. The graph describes the positive operator $A$ in velocity variables. No pressure reconstruction or identification with a classical second-order domain is needed.

## Spectrum and square root

The abstract positive spectral theorem assumes compactness, symmetry, nonnegativity and injectivity. It gives a countable basis with $Ge_i=\lambda_i^{-1}e_i$, $\lambda_i>0$ and finitely many indices below each fixed rate bound. The index type may be finite. The [Stokes existence theorem](../API.md#noslipformspectrum_exists) supplies the spectrum from domain regularity.

For an arbitrary such spectrum, `Root u g` requires the coefficients of $g$ to be $\sqrt{\lambda_i}\langle e_i,u\rangle$. [energy_graph](../API.md#noslipformspectrumenergy_graph) proves the form-domain identity in both directions. In particular,

$$u\in J(V)\quad\Longleftrightarrow\quad
\sum_i\lambda_i|\langle e_i,u\rangle|^2<\infty.$$

The sum equals the squared gradient norm and $\|A^{1/2}u\|^2$. The proof uses the normalized basis of the energy space. No bounded square root on all of $H$ is assumed.

## Connecting the two evolutions

For $t\ge0$ the [heat multiplier](../API.md#noslipformspectrumheat_coeff) is $e^{-t\lambda_i}$. For viscosity $\nu>0$ use the spectral parameter $\nu t$. The identity extension at negative parameters is only a convention. [Joint continuity](../API.md#noslipformspectrumheat_joint) includes the initial time.

The range of $G$ contains every basis vector. Its density supplies the remaining hypothesis of `shifts_exist`. For any resulting shift family with inverse $G$, let $U(t)$ be its Yosida limit. The proof of `stokes_heat_eq` differentiates $\langle e_i,U(t)Gx\rangle$, multiplies by $e^{t\lambda_i}$ and uses the inverse eigenvalue identity. Equality of all coefficients yields $U(t)x=S(t)x$. Thus [the spectral flow is independent of the chosen eigenbasis](../API.md#stokes_heat_unique). Its generator is $-A$.

For an interval-integrable source the [Bochner framework](../PDEControl/Duality/Bochner.lean) gives the mild solution
$$y(t)=S(t)x+\int_0^t S(t-r)f(r)\,dr.$$
The formula conversion itself uses pointwise equality of integrands. Integrability is needed when applying the analytic solution estimates. For $T>0$ the identity actuator admits $f(r)=-S(r)x/T$, which drives $y(T)$ to zero with $\|f(r)\|\le\|x\|/T$. This result allows forcing throughout the solenoidal state space. It makes no assertion about localized or boundary actuators or the nonlinear Navier–Stokes system.
