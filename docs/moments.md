# The moment method for internally controlled heat flow

Use `import PDEControl.Duality.HeatEigenfunctions` for the application and `import PDEControl.Duality.MomentMethod` for abstract synthesis alone. The namespace for the new results is `PDEControl.Duality`. The state and the sine basis live in `Papers.arxiv_2008_02094`.

## Theorem and interpretation

[interior_heat_null](../API.md#interior_heat_null) treats the Dirichlet heat equation on $(0,\pi)$ with diffusivity one. Given $T>0$, a nonempty open $\omega\subseteq(0,\pi)$ and any real $x\in L^2(0,\pi)$, it constructs an input $f$ such that

$$
 f\in L^2(0,T;L^2(0,\pi)),\qquad
 y(t)=S(t)x+\int_0^t S(t-s)f(s)\,ds,\qquad
 y(0)=x,\quad y(T)=0.
$$

The trajectory is continuous in the state norm on the closed time interval. For every t the constructed spatial L² class vanishes almost everywhere outside the control region. Time integration uses the restriction of Lebesgue measure to $(0,T]$. Changing endpoints of the time integral has no effect on the L² input. The [example](../checks/Example.lean) uses the middle third of the rod.

The construction first gives a mild solution. The result requires neither a finite cutoff nor an observability assumption. There is no claim of a classical solution for rough data, a minimum-cost controller, a sharp small-time estimate, or an arbitrary-domain theorem.

## Weak solutions and control cost

Fix $T\ge 0$, $H=L^2(0,\pi;\mathbb R)$, $x\in H$ and $f\in L^2(0,T;H)$. The definition [RodGradient](../API.md#rodgradient) requires
$\langle g,\phi\rangle+\langle y,\phi'\rangle=0$ for every continuously differentiable function on the real line. Testing across both endpoints imposes homogeneous Dirichlet traces through the weak derivative of the zero extension. The graph `rodSpace` represents $H_0^1$ with the maximum of the two component norms.

[RodWeak](../API.md#rodweak) requires Bochner integrability of $f$ on $(0,T]$, continuity in $H$, the initial value $x$, a square integrable spatial derivative $g$ in this graph almost everywhere, and the following identity for every $v\in H_0^1$ and every $t\in[0,T]$.

$$
\langle v,y(t)-x\rangle
=\left\langle v,\int_0^t f(s)\,ds\right\rangle
-\left\langle v',\int_0^t g(s)\,ds\right\rangle .
$$

[heat_weak_iff](../API.md#heat_weak_iff) proves equivalence with the mild trajectory on the closed interval. Starting from the mild formula, `rod_dissipation` and `rod_energy` yield finite integrated gradient energy. Closedness gives a weak gradient almost everywhere. The test expansion `rod_test_sum` converges in both components, so `rod_density` extends the balance to all tests. Conversely, testing with individual sine functions yields scalar integral equations. Variation of constants and completeness recover the trajectory. No Fourier conditions appear in the weak definition.

[rod_time_derivative](../API.md#rod_time_derivative) gives a single $L^2(0,T;H^{-1})$ function $D=f+\partial_x g$. For each fixed test the pairing is absolutely continuous with derivative $D(t)(v)$ almost everywhere. This formulation allows the exceptional set to depend on the test.

For $T>0$ and nonempty open $\omega\subset(0,\pi)$, [interior_heat_weak_cost](../API.md#interior_heat_weak_cost) supplies a control supported in $\omega$ up to spatial null sets, with $\|f\|_{L^2(0,T;H)}\le C(T,\omega)\|x\|_H$. The same control gives a weak solution and every corresponding weak solution ends at zero. The [moment estimate](../API.md#vector_moments_cost) uses the sum of the time dual norms divided by a positive lower bound on the restricted mode norms. This yields a finite constant without estimating its growth as time decreases.

## Proof and reusable interfaces

1. **Spatial spectrum.** The [adapted sine basis](../PDEControl/Vendor/Heat.lean) is complete in real L². For $k=n+1$, [dirichlet_eigenfunction](../API.md#dirichlet_eigenfunction) gives the representative $e_n(z)=\sqrt{2/\pi}\sin(kz)$ with zero endpoint values and $e_n''=-k^2e_n$. [SineHeat](../PDEControl/Duality/SineHeat.lean) proves series convergence, the semigroup law, contraction and joint continuity. Its extension to negative times is the identity and is used only in continuity arguments.
2. **Time functions.** [HeatMoments](../PDEControl/Duality/HeatMoments.lean) applies the [PaperLib biorthogonal theorem](../PDEControl/Vendor/HeatExponentialBiorthogonal.lean) with $p=\pi^2$, $a=T/(2p)$ and $\varepsilon=a/2$. The complex profiles $w_n$ on $[0,a]$ pair with growing exponentials $\exp(pk^2s)$. The real profiles
   $$q_n(t)=p^{-1}\exp(-k^2T/2)\,\mathrm{Re}\, w_n((t-T/2)/p)$$
   vanish before $T/2$ and pair with $\exp((m+1)^2t)$ to give the Kronecker delta. The remaining decay $\exp(-k^2T/4)$ gives summable L² norms. Both the time shift and the Jacobian matter.
3. **Spatial observation.** For a subinterval $(a,b)$ of the actuator, [interval_visibility](../API.md#interval_visibility) bounds $\|v_n\|$ away from zero for $v_n=\mathbf1_{(a,b)}e_n$. At $k\ge 2/(b-a)$ the unnormalized sine has squared integral at least $(b-a)/4$. For the finitely many other frequencies, nonvanishing suffices. This is a bound on individual modes. It does not assert a uniform lower bound for arbitrary finite linear combinations.
4. **Synthesis.** [moment_synthesis](../API.md#moment_synthesis) sums an absolutely summable series of scaled dual vectors in any real Hilbert space and bounds the norm. [vector_moments](../API.md#vector_moments) uses $q_n(t)v_n/\|v_n\|^2$ to solve countably many vector moment equations with bounded right-hand sides. In the application those values are $-\langle e_n,x\rangle$.
5. **Endpoint.** [heat_null_iff_moments](../API.md#heat_null_iff_moments) computes each sine coefficient of the Bochner integral. The resulting moment identities kill all coefficients simultaneously. Completeness then gives equality in L². The open-set result uses an interior interval, so no regularity of the rest of the actuator boundary is required.

## Related work and citation

For a different approach see Qi Lü and Yu Wang, [From Continuous to Fully Discrete Carleman Estimates](https://arxiv.org/abs/2610.02983v2), Corollary 7.9, and [Yu Wang's Lean development](https://github.com/MrGodfrey/LeanTransferDiscreteCarleman/tree/617dbd4cc8a13b9a5026644b51088d721b9bddf6). That argument obtains continuous null-control limits from refined discretizations. The present method uses real moments on an interval. Run `python3 search.py --external "Yu Wang" --json` for external declarations and source links. These references are separate from the local proof dependencies.

See [attribution](../NOTICE.md) and the [dependency manifest](../moment-sources.json) for the Google and TauCeti contributions.
