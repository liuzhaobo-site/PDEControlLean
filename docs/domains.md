# Multidimensional Sobolev and energy spaces

Use `import PDEControl` or the minimal imports in the [catalog](../theorem-index.jsonl). The NoSlip modules retain their original declaration names. The [manifest](../domain-sources.json) identifies every adapted source. All statements concern real spaces.

## Choosing a result

| Question | Entry point | Scope |
|---|---|---|
| Does a weak gradient survive strong limits? | [WeakJacobian.limit](../API.md#noslipnsweakjacobianlimit) | Fixed test class |
| Is the gradient unique? | [Sobolev.unique](../API.md#noslipnssobolevunique) | Open set |
| Does the field have zero weak normal trace and zero divergence? | [weak_normal_iff](../API.md#noslipnsweak_normal_iff) | Ambient gradient tests |
| Is the zero extension in the derivative graph? | [green_trace_kernel](../API.md#green_trace_kernel) | Ambient Green pairings |
| Are the cylinder face values square integrable? | [cylinder_trace](../API.md#cylinder_trace) | Continuous Sobolev representatives on vertical lines |
| Can smooth solenoidal fields approximate the velocity and its gradient together? | [dirichlet_density](../API.md#noslipanalysisddirichlet_density) | Regular domain and Dirichlet state |
| Does gradient energy control the state? | [poincare](../API.md#noslipformpoincare) | Regular domain, positive dimension, solenoidal Dirichlet state |
| Is the energy embedding compact? | [compact_inclusion](../API.md#noslipformcompact_inclusion) | Same regularity and state space |

## Derivatives and boundary data

For $D\subset\mathbb R^d$, `Field D` is vector-valued L² with Lebesgue measure restricted to $D$. A candidate gradient `q` has one such column per coordinate. [Sobolev](../API.md#noslipnssobolev) requires

$$\int_D (\partial_i\phi)u=-\int_D \phi q_i$$

for every smooth scalar test compactly supported inside $D$. [Dirichlet](../API.md#noslipnsdirichlet) allows ambient compact tests crossing the boundary. It encodes the derivative of the zero extension. The two graphs are closed. Their definitions do not require incompressibility.

[greenTrace](../API.md#greentrace) pairs the sum of the two integrals with a constant vector. For each fixed test this functional is bounded in the graph norm. It vanishes on interior tests for every Sobolev field. Its joint kernel over ambient tests gives the Dirichlet condition. This is a weak boundary criterion. No surface measure representation or general Lipschitz trace operator is asserted. The solenoidal space only requires that the zero extension have distributional divergence zero, a weaker boundary requirement than vanishing of the full velocity.

## Traces on cylinders

For a sigma-finite base $(X,\mu)$ and $L>0$, assume $u,v\in L^2(X\times(0,L))$ and that almost every vertical section of $u$ is a continuous representative with weak derivative $v$. For every fixed $t\in[0,L]$ with measurable slice (up to null sets),

$$\int_X |u(x,t)|^2\,d\mu\le 2\big(\|u\|_2^2/L+L\|v\|_2^2\big).$$

Take $X$ to be a region in $\mathbb R^{d-1}$ for flat faces. [cylinder_trace_unique](../API.md#cylinder_trace_unique) identifies both faces and every intermediate slice simultaneously outside a common null set in the base. These results use the [interval estimate](sobolev.md) and Fubini. The section hypotheses are explicit.

## Poincaré and Rellich

[Regular](../API.md#noslipnsregular) requires a bounded connected open set with smooth local defining functions whose gradients are nonzero at boundary points. For $d>0$, the NS proof yields one $K>0$ for all solenoidal Dirichlet states:

$$\|u\|_2^2\le K^2\sum_i\|q_i\|_2^2.$$

The proof first translates a smooth test beyond the diameter. An inward deformation and smoothing then approximate a state and its gradient simultaneously. [Energy](../API.md#noslipformenergy) represents a velocity by its gradient. The inclusion into the solenoidal state space is continuous, injective, dense and compact. Its compactness proof uses translation bounds, averaging and finite covers. These results do not assert compactness on arbitrary irregular domains.

For smooth fields with support in a bounded set, [domain_sobolev](../API.md#domain_sobolev) specializes Mathlib's inequality in dimension $d$ for $1\le p<d$ with the exponent condition in the Lean type. It does not assume the solenoidal constraint. The smooth support hypothesis remains explicit.
