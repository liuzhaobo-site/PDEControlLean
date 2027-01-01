# Mathematical questions and Lean theorems

Use the links for exact hypotheses. A search match suggests a theorem to inspect. The heat results below concern the Dirichlet rod on (0, π) at positive time. They do not assert the corresponding multidimensional result. The cost bound is uniform in the initial datum for fixed time and region.

以下各行给出检索入口，点击定理名核对完整假设。热方程指正时间、区间 (0, π) 上的齐次 Dirichlet 问题。控制代价常数允许依赖时间和控制区域。

| Question | 数学问题 | Lean | Related search terms |
|---|---|---|---|
| How does observability give a control for each datum? | 如何由可观测性构造单个控制？ | [observability_implies_control](../API.md#observability_implies_control) | construct control observation inequality |
| When are observability and bounded control equivalent? | 可观测性与有界控制何时等价？ | [observability_iff_control](../API.md#observability_iff_control) | HUM duality |
| How does observability characterize null controllability? | 零能控性与可观测性有什么关系？ | [null_control_iff_observability](../API.md#null_control_iff_observability) | null control equivalence HUM observation inequality |
| How can we select controls by a bounded linear operator? | 如何用有界线性算子选取控制？ | [linear_observation](../API.md#linear_observation) | bounded linear control selection continuous observation construct operator |
| How can we select a linear null control? | 如何线性选取零控制？ | [linear_null_control](../API.md#linear_null_control) | bounded linear null control selection |
| Can we drive the heat equation to zero with an internal control? | 一维热方程能否内部局部零能控？ | [interior_heat_null](../API.md#interior_heat_null) | heat equation internal local null controllability open subset rod one dimensional Dirichlet |
| Can we control the heat equation from an interior interval? | 如何从内部子区间控制热方程？ | [interval_heat_null](../API.md#interval_heat_null) | interval heat null control |
| What is the cost bound for weak heat solutions? | 热方程弱解的内部零能控代价如何估计？ | [interior_heat_weak_cost](../API.md#interior_heat_weak_cost) | internal local heat equation null control cost estimate weak solution |
| When do weak and mild heat solutions coincide? | 热方程弱解与温和解是否等价？ | [heat_weak_iff](../API.md#heat_weak_iff) | heat equation spectral weak mild solution equivalence |
| Which moments characterize a zero terminal heat state? | 热方程终态为零对应哪些矩量条件？ | [heat_null_iff_moments](../API.md#heat_null_iff_moments) | moment method heat null control |
| How do we solve vector moment equations? | 如何求解向量矩量方程？ | [vector_moments](../API.md#vector_moments) | vector moment method |
| How does Lions–Magenes give continuity in the pivot space? | 如何得到枢轴空间中的连续代表元？ | [lions_magenes](../API.md#lions_magenes) | Lions Magenes lemma Gelfand triple continuous representative |
| What is the Lions–Magenes energy identity? | 如何证明能量恒等式？ | [lions_magenes_energy](../API.md#lions_magenes_energy) | Lions Magenes energy identity |
| How does integration by parts work for energy solutions? | 能量解怎样分部积分？ | [lions_magenes_pair](../API.md#lions_magenes_pair) | Lions Magenes integration by parts energy solution |
| When does Aubin–Lions give compactness? | 如何应用奥宾–利翁斯紧性引理？ | [aubin_lions](../API.md#aubin_lions) | Aubin Lions compactness lemma compact embedding |
| How do we obtain strong convergence in Bochner L²? | 如何得到 L² 强收敛子列？ | [aubin_lions_L2](../API.md#aubin_lions_l2) | Aubin Lions compactness L2 strong convergence subsequence |
| How does Aubin–Lions apply to Stokes? | 斯托克斯方程如何应用紧性引理？ | [stokes_aubin_lions](../API.md#stokes_aubin_lions) | Stokes Aubin Lions compactness |
| How does the spectral Stokes semigroup agree with the abstract evolution? | 斯托克斯半群与抽象演化是否一致？ | [stokes_heat_eq](../API.md#stokes_heat_eq) | Stokes semigroup |
| What is the Stokes Duhamel formula? | 斯托克斯方程的杜哈梅尔公式是什么？ | [stokes_duhamel](../API.md#stokes_duhamel) | Stokes equation formula variation of constants |
| How can we bound both endpoint traces on an interval? | 区间端点的迹不等式是什么？ | [interval_trace](../API.md#interval_trace) | Sobolev interval trace theorem inequality |
| Which spatial Carleman estimate applies to the factored operator? | 分解算子的空间卡勒曼估计是什么？ | [spatial_carleman](../API.md#spatial_carleman) | spatial Carleman estimate |
| Is the time Carleman constant uniform over finite heat truncations? | 热方程有限谱截断的时间卡勒曼估计是否一致？ | [heat_carleman_sum](../API.md#heat_carleman_sum) | time heat Carleman estimate |
| How do we compare two absolutely continuous trajectories? | 如何估计两条绝对连续轨道的误差？ | [trial_gronwall](../API.md#pdecontroldualitytrial_gronwall) | Gronwall stability trajectory comparison |
| What scalar integral estimate does Gronwall give? | 标量积分不等式如何用格朗沃尔估计？ | [spatial_gronwall](../API.md#pdecontroldualityspatial_gronwall) | scalar integral Gronwall inequality |
| When is matrix surjectivity open? | 矩阵满射性的开性如何证明？ | [isOpen_surjective_mulVec](../API.md#pdecontroldualityisopen_surjective_mulvec) | full row rank stability |
| What is the switching cost of a smooth time cutoff? | 光滑时间截断的切换代价是多少？ | [timeCutoff_cost](../API.md#pdecontroldualitytimecutoff_cost) | smooth time cutoff switching cost |
| When does a weighted bound imply a zero terminal trace? | 加权估计何时保证终端消失？ | [terminal_zero_of_weighted_memLp](../API.md#pdecontroldualityterminal_zero_of_weighted_memlp) | weighted terminal trace endpoint |
| When do BV samples converge in L1? | 有界变差函数的采样何时在 L1 收敛？ | [bv_samples_L1](../API.md#pdecontroldualitybv_samples_l1) | BV sampling |
| Does midpoint reconstruction converge for BV data? | 有界变差函数的中点重构是否收敛？ | [bv_midpoint_L1](../API.md#pdecontroldualitybv_midpoint_l1) | BV midpoint sampling reconstruction |
| Which past events characterize a conditional expectation? | 如何用过去事件刻画条件期望？ | [conditional_mean_iff_events](../API.md#pdecontroldualityconditional_mean_iff_events) | conditional expectation past events |
| How does a past gain scale the conditional second moment? | 过去增益如何改变条件二阶矩？ | [independent_gain_second](../API.md#pdecontroldualityindependent_gain_second) | independent noise conditional second moment |
| How does Hilbert space conditional polarization recover a cross moment? | 如何用希尔伯特空间条件极化恢复条件交叉矩？ | [conditional_polarization](../API.md#pdecontroldualityconditional_polarization) | real Hilbert conditional polarization cross moment |
| When does conditional Pythagoras hold? | 条件正交与勾股恒等式何时等价？ | [conditional_pythagoras_iff](../API.md#pdecontroldualityconditional_pythagoras_iff) | conditional orthogonality Pythagoras |
| Does a centered innovation preserve energy additivity? | 条件均值为零的增量是否保证能量可加？ | [innovation_energy](../API.md#pdecontroldualityinnovation_energy) | conditional energy centered innovation |
| What is the one step conditional energy of a random update with independent noise? | 独立噪声驱动的随机更新满足什么条件能量公式？ | [independent_update_energy](../API.md#pdecontroldualityindependent_update_energy) | independent noise random update conditional energy |
| How does the weak Dirichlet Laplacian relate to the second weak derivative? | 弱拉普拉斯算子与二阶弱导数是什么关系？ | [weak_laplacian_iff_second_derivative](../API.md#pdecontroldualityweak_laplacian_iff_second_derivative) | weak Laplace operator interval equivalence |
| Are smooth controls dense in L2? | 光滑控制在 L2 中稠密吗？ | [smooth_controls_dense](../API.md#pdecontroldualitysmooth_controls_dense) | smooth control density compact support |
| Do smooth controls preserve the reachable closure? | 光滑控制是否保持可达集闭包？ | [smooth_reachable_closure](../API.md#pdecontroldualitysmooth_reachable_closure) | smooth controls reachable set closure |
| How does a weight change a weak transport solution? | 输运方程弱解乘权后如何变化？ | [transport_weight](../API.md#pdecontroldualitytransport_weight) | weak transport equation weight product rule |
| When does a characteristic define a weak transport solution? | 特征线如何给出输运方程弱解？ | [characteristic_transport](../API.md#pdecontroldualitycharacteristic_transport) | occupation measure transport equation |
| How does a classical flux balance imply weak transport? | 守恒型通量如何给出输运方程弱解？ | [transport_of_flux](../API.md#pdecontroldualitytransport_of_flux) | conservative transport equation flux weak solution |
| How does conditional polarization work on a probability space? | 概率空间上如何进行条件极化？ | [probability_polarization](../API.md#pdecontroldualityprobability_polarization) | probability conditional polarization |
| When is iterated weak transport equivalent to spacetime balance? | 局部可积输运弱解的逐次积分与时空积分何时等价？ | [transport_density_iff](../API.md#pdecontroldualitytransport_density_iff) | locally integrable transport equation Fubini |
