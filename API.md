# Lean API

Generated from Lean output. Lean may hide implicit arguments. Conditional moment predicates show their information fields.

[Mathematical guide](docs/duality.md) · [Checked examples](checks/Example.lean)

## mul_parametricContractionParamBound_le

When $C_0 > 0$, $C_0 \cdot a_1(C_0, a_0, b_0) \le \frac{1}{4}$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L161) · theorem

```lean
@FixedPoint.mul_parametricContractionParamBound_le : ∀ {C₀ a₀ b₀ : ℝ},
  0 < C₀ → C₀ * FixedPoint.parametricContractionParamBound C₀ a₀ b₀ ≤ 1 / 4
```

## mul_parametricContractionParamBound_le_half_radius

When $C_0 > 0$, $C_0 \cdot a_1(C_0, a_0, b_0) \le r_1(C_0, b_0) / 2$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L152) · theorem

```lean
@FixedPoint.mul_parametricContractionParamBound_le_half_radius : ∀ {C₀ a₀ b₀ : ℝ},
  0 < C₀ → C₀ * FixedPoint.parametricContractionParamBound C₀ a₀ b₀ ≤ FixedPoint.parametricContractionRadius C₀ b₀ / 2
```

## mul_parametricContractionRadius_le

When $C_0 > 0$, $C_0 \cdot r_1(C_0, b_0) \le \frac{1}{4}$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L103) · theorem

```lean
@FixedPoint.mul_parametricContractionRadius_le : ∀ {C₀ b₀ : ℝ},
  0 < C₀ → C₀ * FixedPoint.parametricContractionRadius C₀ b₀ ≤ 1 / 4
```

## parametricContractionParamBound

Explicit uniform parameter bound $a_1(C_0, a_0, b_0) = \min(a_0, \min(r_1(C_0, b_0) / (2 C_0), 1 / (4 C_0)))$ guaranteeing $|a| \le a_0$, $C_0 |a| \le r_1 / 2$, and $C_0 |a| \le 1 / 4$ whenever $|a| \le a_1$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L113) · def

```lean
@FixedPoint.parametricContractionParamBound : ℝ → ℝ → ℝ → ℝ
```

## parametricContractionParamBound_def

Defining formula unfolding `parametricContractionParamBound`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L117) · theorem

```lean
@FixedPoint.parametricContractionParamBound_def : ∀ (C₀ a₀ b₀ : ℝ),
  FixedPoint.parametricContractionParamBound C₀ a₀ b₀ =
    Min.min a₀ (Min.min (FixedPoint.parametricContractionRadius C₀ b₀ / (2 * C₀)) (1 / (4 * C₀)))
```

## parametricContractionParamBound_le

Upper bound `parametricContractionParamBound C₀ a₀ b₀ ≤ a₀`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L136) · theorem

```lean
@FixedPoint.parametricContractionParamBound_le : ∀ (C₀ a₀ b₀ : ℝ),
  FixedPoint.parametricContractionParamBound C₀ a₀ b₀ ≤ a₀
```

## parametricContractionParamBound_le_inv

Upper bound `parametricContractionParamBound C₀ a₀ b₀ ≤ 1 / (4 * C₀)`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L147) · theorem

```lean
@FixedPoint.parametricContractionParamBound_le_inv : ∀ (C₀ a₀ b₀ : ℝ),
  FixedPoint.parametricContractionParamBound C₀ a₀ b₀ ≤ 1 / (4 * C₀)
```

## parametricContractionParamBound_le_radius_div

Upper bound `parametricContractionParamBound C₀ a₀ b₀ ≤ r₁ / (2 * C₀)`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L141) · theorem

```lean
@FixedPoint.parametricContractionParamBound_le_radius_div : ∀ (C₀ a₀ b₀ : ℝ),
  FixedPoint.parametricContractionParamBound C₀ a₀ b₀ ≤ FixedPoint.parametricContractionRadius C₀ b₀ / (2 * C₀)
```

## parametricContractionParamBound_pos

Strict positivity of `parametricContractionParamBound` when $C_0, a_0, b_0 > 0$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L128) · theorem

```lean
@FixedPoint.parametricContractionParamBound_pos : ∀ {C₀ a₀ b₀ : ℝ},
  0 < C₀ → 0 < a₀ → 0 < b₀ → 0 < FixedPoint.parametricContractionParamBound C₀ a₀ b₀
```

## parametricContractionParamBound_zero_left

Evaluating `parametricContractionParamBound` at $C_0 = 0$ simplifies to $\min(a_0, 0)$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L123) · theorem

```lean
@FixedPoint.parametricContractionParamBound_zero_left : ∀ (a₀ b₀ : ℝ),
  FixedPoint.parametricContractionParamBound 0 a₀ b₀ = Min.min a₀ 0
```

## parametricContractionRadius

Explicit uniform closed-ball radius $r_1(C_0, b_0) = \min(b_0, 1 / (4 C_0))$ ensuring both $r_1 \le b_0$ and quadratic self-mapping / contraction control on $\overline{B}(0, r_1)$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L67) · def

```lean
@FixedPoint.parametricContractionRadius : ℝ → ℝ → ℝ
```

## parametricContractionRadius_def

Defining formula unfolding `parametricContractionRadius`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L71) · theorem

```lean
@FixedPoint.parametricContractionRadius_def : ∀ (C₀ b₀ : ℝ),
  FixedPoint.parametricContractionRadius C₀ b₀ = Min.min b₀ (1 / (4 * C₀))
```

## parametricContractionRadius_le

Upper bound `parametricContractionRadius C₀ b₀ ≤ b₀`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L93) · theorem

```lean
@FixedPoint.parametricContractionRadius_le : ∀ (C₀ b₀ : ℝ), FixedPoint.parametricContractionRadius C₀ b₀ ≤ b₀
```

## parametricContractionRadius_le_inv

Upper bound `parametricContractionRadius C₀ b₀ ≤ 1 / (4 * C₀)`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L98) · theorem

```lean
@FixedPoint.parametricContractionRadius_le_inv : ∀ (C₀ b₀ : ℝ),
  FixedPoint.parametricContractionRadius C₀ b₀ ≤ 1 / (4 * C₀)
```

## parametricContractionRadius_pos

Strict positivity of `parametricContractionRadius` when $C_0 > 0$ and $b_0 > 0$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L88) · theorem

```lean
@FixedPoint.parametricContractionRadius_pos : ∀ {C₀ b₀ : ℝ},
  0 < C₀ → 0 < b₀ → 0 < FixedPoint.parametricContractionRadius C₀ b₀
```

## parametricContractionRadius_zero_left

Evaluating `parametricContractionRadius` at $C_0 = 0$ simplifies to $\min(b_0, 0)$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L76) · theorem

```lean
@FixedPoint.parametricContractionRadius_zero_left : ∀ (b₀ : ℝ),
  FixedPoint.parametricContractionRadius 0 b₀ = Min.min b₀ 0
```

## parametricContractionRadius_zero_right

Evaluating `parametricContractionRadius` at $b_0 = 0$ simplifies to $\min(0, 1 / (4 C_0))$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L83) · theorem

```lean
@FixedPoint.parametricContractionRadius_zero_right : ∀ (C₀ : ℝ),
  FixedPoint.parametricContractionRadius C₀ 0 = Min.min 0 (1 / (4 * C₀))
```

## parametricContraction_contractingWith

For $|a| \le a_1$, the restriction of $F_i(\cdot, a)$ to $\overline{B}(0, r_1)$ is `ContractingWith (3 / 4 : ℝ≥0)`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L280) · theorem

```lean
@FixedPoint.parametricContraction_contractingWith : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
  (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)),
  (∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
    ∀ (i : ι) {a : ℝ} (ha : |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀),
      ContractingWith (3 / 4)
        (Set.MapsTo.restrict (fun x => F i x a) (Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀))
          (Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀))
          (FixedPoint.parametricContraction_mapsTo_closedBall hC₀ hb₀ hMap i ha))
```

## parametricContraction_contractingWith_of_mapsTo

Given any proof `hMaps` of closed-ball invariance, the restriction of $F_i(\cdot, a)$ to $\overline{B}(0, r_1)$ is `ContractingWith (3 / 4 : ℝ≥0)` for $|a| \le a_1$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L259) · theorem

```lean
@FixedPoint.parametricContraction_contractingWith_of_mapsTo : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    (∀ (i : ι) (x x' : X i) (a : ℝ),
        ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
      ∀ (i : ι) {a : ℝ},
        |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
          ∀
            (hMaps :
              Set.MapsTo (fun x => F i x a) (Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀))
                (Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀))),
            ContractingWith (3 / 4)
              (Set.MapsTo.restrict (fun x => F i x a)
                (Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀))
                (Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀)) hMaps)
```

## parametricContraction_existsUnique_fixedPoint

General parametric contraction fixed-point theorem for families of complete normed additive commutative groups (including real and complex Banach spaces).

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L391) · theorem

```lean
@FixedPoint.parametricContraction_existsUnique_fixedPoint : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] [∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i}
  {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    0 < a₀ →
      0 < b₀ →
        (∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
          (∀ (i : ι) (x x' : X i) (a : ℝ),
              ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
            ∃ a₁ > 0, ∃ r₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧ ∀ (i : ι) (a : ℝ), |a| ≤ a₁ → ∃! x, ‖x‖ ≤ r₁ ∧ F i x a = x
```

## parametricContraction_existsUnique_fixedPoint_at

Explicit-threshold existence and uniqueness: for each $i$ and each $|a| \le a_1$, $F_i(\cdot, a)$ has a unique fixed point in $\overline{B}(0, r_1)$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L366) · theorem

```lean
@FixedPoint.parametricContraction_existsUnique_fixedPoint_at : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] [∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i}
  {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    0 < b₀ →
      (∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
        (∀ (i : ι) (x x' : X i) (a : ℝ),
            ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
          ∀ (i : ι) {a : ℝ},
            |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
              ∃! x, ‖x‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ ∧ F i x a = x
```

## parametricContraction_existsUnique_fixedPoint_const

Non-family specialization of `parametricContraction_existsUnique_fixedPoint` for a single complete normed additive commutative group $E$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L474) · theorem

```lean
@FixedPoint.parametricContraction_existsUnique_fixedPoint_const : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [CompleteSpace E] {F : E → ℝ → E} {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    0 < a₀ →
      0 < b₀ →
        (∀ (x : E) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
          (∀ (x x' : E) (a : ℝ),
              ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F x a - F x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
            ∃ a₁ > 0, ∃ r₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧ ∀ (a : ℝ), |a| ≤ a₁ → ∃! x, ‖x‖ ≤ r₁ ∧ F x a = x
```

## parametricContraction_existsUnique_fixedPoint_const_lip

Non-family specialization of `parametricContraction_existsUnique_fixedPoint_lip` for a single complete normed additive commutative group $E$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L489) · theorem

```lean
@FixedPoint.parametricContraction_existsUnique_fixedPoint_const_lip : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [CompleteSpace E] {F : E → ℝ → E} {C₀ a₀ b₀ L₀ : ℝ},
  0 < C₀ →
    0 < a₀ →
      0 < b₀ →
        0 < L₀ →
          (∀ (x : E) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
            (∀ (x x' : E) (a : ℝ),
                ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F x a - F x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
              (∀ (x : E) (a a' : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ → ‖F x a - F x a'‖ ≤ L₀ * |a - a'|) →
                ∃ a₁ > 0,
                  ∃ r₁ > 0,
                    ∃ L₁ > 0,
                      a₁ ≤ a₀ ∧
                        r₁ ≤ b₀ ∧
                          (∀ (a : ℝ), |a| ≤ a₁ → ∃! x, ‖x‖ ≤ r₁ ∧ F x a = x) ∧
                            (∀ (a : ℝ) (x : E), |a| ≤ a₁ → ‖x‖ ≤ r₁ → F x a = x → ‖x‖ ≤ 4 * C₀ * |a|) ∧
                              ∀ (a a' : ℝ) (x x' : E),
                                |a| ≤ a₁ →
                                  |a'| ≤ a₁ → ‖x‖ ≤ r₁ → F x a = x → ‖x'‖ ≤ r₁ → F x' a' = x' → ‖x - x'‖ ≤ L₁ * |a - a'|
```

## parametricContraction_existsUnique_fixedPoint_lip

General parametric contraction fixed-point theorem with uniform parameter-Lipschitz dependence and linear amplitude bound $\|x\| \le 4 C_0 |a|$ uniformly across Banach-space families.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L406) · theorem

```lean
@FixedPoint.parametricContraction_existsUnique_fixedPoint_lip : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] [∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i}
  {C₀ a₀ b₀ L₀ : ℝ},
  0 < C₀ →
    0 < a₀ →
      0 < b₀ →
        0 < L₀ →
          (∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
            (∀ (i : ι) (x x' : X i) (a : ℝ),
                ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
              (∀ (i : ι) (x : X i) (a a' : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ → ‖F i x a - F i x a'‖ ≤ L₀ * |a - a'|) →
                ∃ a₁ > 0,
                  ∃ r₁ > 0,
                    ∃ L₁ > 0,
                      a₁ ≤ a₀ ∧
                        r₁ ≤ b₀ ∧
                          (∀ (i : ι) (a : ℝ), |a| ≤ a₁ → ∃! x, ‖x‖ ≤ r₁ ∧ F i x a = x) ∧
                            (∀ (i : ι) (a : ℝ) (x : X i), |a| ≤ a₁ → ‖x‖ ≤ r₁ → F i x a = x → ‖x‖ ≤ 4 * C₀ * |a|) ∧
                              ∀ (i : ι) (a a' : ℝ) (x x' : X i),
                                |a| ≤ a₁ →
                                  |a'| ≤ a₁ →
                                    ‖x‖ ≤ r₁ → F i x a = x → ‖x'‖ ≤ r₁ → F i x' a' = x' → ‖x - x'‖ ≤ L₁ * |a - a'|
```

## parametricContraction_existsUnique_fixedPoint_on

Subset-indexed specialization of `parametricContraction_existsUnique_fixedPoint` for families defined over $i \in s \subseteq \iota$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L431) · theorem

```lean
@FixedPoint.parametricContraction_existsUnique_fixedPoint_on : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] [∀ (i : ι), CompleteSpace (X i)] {s : Set ι} {F : (i : ι) → X i → ℝ → X i}
  {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    0 < a₀ →
      0 < b₀ →
        (∀ i ∈ s, ∀ (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
          (∀ i ∈ s,
              ∀ (x x' : X i) (a : ℝ),
                ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
            ∃ a₁ > 0, ∃ r₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧ ∀ i ∈ s, ∀ (a : ℝ), |a| ≤ a₁ → ∃! x, ‖x‖ ≤ r₁ ∧ F i x a = x
```

## parametricContraction_existsUnique_fixedPoint_on_lip

Subset-indexed specialization of `parametricContraction_existsUnique_fixedPoint_lip` for families defined over $i \in s \subseteq \iota$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L447) · theorem

```lean
@FixedPoint.parametricContraction_existsUnique_fixedPoint_on_lip : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] [∀ (i : ι), CompleteSpace (X i)] {s : Set ι} {F : (i : ι) → X i → ℝ → X i}
  {C₀ a₀ b₀ L₀ : ℝ},
  0 < C₀ →
    0 < a₀ →
      0 < b₀ →
        0 < L₀ →
          (∀ i ∈ s, ∀ (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
            (∀ i ∈ s,
                ∀ (x x' : X i) (a : ℝ),
                  ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
              (∀ i ∈ s,
                  ∀ (x : X i) (a a' : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ → ‖F i x a - F i x a'‖ ≤ L₀ * |a - a'|) →
                ∃ a₁ > 0,
                  ∃ r₁ > 0,
                    ∃ L₁ > 0,
                      a₁ ≤ a₀ ∧
                        r₁ ≤ b₀ ∧
                          (∀ i ∈ s, ∀ (a : ℝ), |a| ≤ a₁ → ∃! x, ‖x‖ ≤ r₁ ∧ F i x a = x) ∧
                            (∀ i ∈ s, ∀ (a : ℝ) (x : X i), |a| ≤ a₁ → ‖x‖ ≤ r₁ → F i x a = x → ‖x‖ ≤ 4 * C₀ * |a|) ∧
                              ∀ i ∈ s,
                                ∀ (a a' : ℝ) (x x' : X i),
                                  |a| ≤ a₁ →
                                    |a'| ≤ a₁ →
                                      ‖x‖ ≤ r₁ → F i x a = x → ‖x'‖ ≤ r₁ → F i x' a' = x' → ‖x - x'‖ ≤ L₁ * |a - a'|
```

## parametricContraction_lipschitzOnWith

On $\overline{B}(0, r_1)$, the map $x \mapsto F_i(x, a)$ is `LipschitzOnWith (3 / 4 : ℝ≥0)` whenever $|a| \le a_1$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L245) · theorem

```lean
@FixedPoint.parametricContraction_lipschitzOnWith : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    (∀ (i : ι) (x x' : X i) (a : ℝ),
        ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
      ∀ (i : ι) {a : ℝ},
        |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
          LipschitzOnWith (3 / 4) (fun x => F i x a)
            (Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀))
```

## parametricContraction_mapsTo_closedBall

Closed-ball invariance: for $|a| \le a_1$, $F_i(\cdot, a)$ maps $\overline{B}(0, r_1)$ into itself.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L204) · theorem

```lean
@FixedPoint.parametricContraction_mapsTo_closedBall : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    0 < b₀ →
      (∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
        ∀ (i : ι) {a : ℝ},
          |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
            Set.MapsTo (fun x => F i x a) (Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀))
              (Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀))
```

## parametricContraction_norm_apply_le

Quantitative closed-ball norm bound: for $|a| \le a_1$ and $\|x\| \le r_1$, $\|F_i(x, a)\| \le \frac{3}{4} r_1$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L177) · theorem

```lean
@FixedPoint.parametricContraction_norm_apply_le : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    (∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
      ∀ (i : ι) {a : ℝ},
        |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
          ∀ {x : X i},
            ‖x‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ →
              ‖F i x a‖ ≤ 3 / 4 * FixedPoint.parametricContractionRadius C₀ b₀
```

## parametricContraction_norm_fixedPt_le

Linear amplitude bound for any fixed point $x \in \overline{B}(0, r_1)$ of $F_i(\cdot, a)$ when $|a| \le a_1$: $\|x\| \le 4 C_0 |a|$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L320) · theorem

```lean
@FixedPoint.parametricContraction_norm_fixedPt_le : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    (∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
      ∀ {i : ι} {a : ℝ},
        |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
          ∀ {x : X i}, ‖x‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ → F i x a = x → ‖x‖ ≤ 4 * C₀ * |a|
```

## parametricContraction_norm_fixedPt_le_four_thirds

Sharp linear amplitude bound for any fixed point $x \in \overline{B}(0, r_1)$ of $F_i(\cdot, a)$ when $|a| \le a_1$: $\|x\| \le \frac{4}{3} C_0 |a|$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L296) · theorem

```lean
@FixedPoint.parametricContraction_norm_fixedPt_le_four_thirds : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    (∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
      ∀ {i : ι} {a : ℝ},
        |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
          ∀ {x : X i}, ‖x‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ → F i x a = x → ‖x‖ ≤ 4 / 3 * C₀ * |a|
```

## parametricContraction_norm_sub_fixedPt_le

Uniform parameter-Lipschitz bound between any two fixed points of $F_i(\cdot, a)$ and $F_i(\cdot, a')$ in $\overline{B}(0, r_1)$ when $|a|, |a'| \le a_1$: $\|x - x'\| \le 4 L_0 |a - a'|$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L333) · theorem

```lean
@FixedPoint.parametricContraction_norm_sub_fixedPt_le : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ L₀ : ℝ},
  0 < C₀ →
    (∀ (i : ι) (x x' : X i) (a : ℝ),
        ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
      (∀ (i : ι) (x : X i) (a a' : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ → ‖F i x a - F i x a'‖ ≤ L₀ * |a - a'|) →
        ∀ {i : ι} {a a' : ℝ},
          |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
            |a'| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
              ∀ {x x' : X i},
                ‖x‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ →
                  F i x a = x →
                    ‖x'‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ → F i x' a' = x' → ‖x - x'‖ ≤ 4 * L₀ * |a - a'|
```

## parametricContraction_norm_sub_le

Pairwise contraction estimate on $\overline{B}(0, r_1)$: for $|a| \le a_1$ and $\|x\|, \|x'\| \le r_1$, $\|F_i(x, a) - F_i(x', a)\| \le \frac{3}{4} \|x - x'\|$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L218) · theorem

```lean
@FixedPoint.parametricContraction_norm_sub_le : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ},
  0 < C₀ →
    (∀ (i : ι) (x x' : X i) (a : ℝ),
        ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
      ∀ (i : ι) {a : ℝ},
        |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ →
          ∀ {x x' : X i},
            ‖x‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ →
              ‖x'‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ → ‖F i x a - F i x' a‖ ≤ 3 / 4 * ‖x - x'‖
```

## parametricFixedPt

Canonical noncomputable selector returning the unique fixed point of $F_i(\cdot, a)$ in $\overline{B}(0, r_1(C_0, b_0))$ for each $i : \iota$ and $|a| \le a_1(C_0, a_0, b_0)$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L520) · def

```lean
@FixedPoint.parametricFixedPt : {ι : Type u_1} →
  {X : ι → Type u_2} →
    [inst : (i : ι) → NormedAddCommGroup (X i)] →
      [∀ (i : ι), CompleteSpace (X i)] →
        {F : (i : ι) → X i → ℝ → X i} →
          {C₀ a₀ b₀ : ℝ} →
            0 < C₀ →
              0 < b₀ →
                (∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2)) →
                  (∀ (i : ι) (x x' : X i) (a : ℝ),
                      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) →
                    (i : ι) → (a : ℝ) → |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀ → X i
```

## parametricFixedPt_def

Definitional equality unfolding `parametricFixedPt`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L530) · theorem

```lean
@FixedPoint.parametricFixedPt_def : ∀ {ι : Type u_1} {X : ι → Type u_2} [inst : (i : ι) → NormedAddCommGroup (X i)]
  [inst_1 : ∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
  (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
  (hLip :
    ∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
  (i : ι) (a : ℝ) (ha : |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀),
  FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha =
    Classical.choose
      (ExistsUnique.exists (FixedPoint.parametricContraction_existsUnique_fixedPoint_at hC₀ hb₀ hMap hLip i ha))
```

## parametricFixedPt_isFixedPt

Fixed-point equation $F_i(x_i^a, a) = x_i^a$ for `parametricFixedPt`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L577) · theorem

```lean
@FixedPoint.parametricFixedPt_isFixedPt : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] [inst_1 : ∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i}
  {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
  (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
  (hLip :
    ∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
  (i : ι) (a : ℝ) (ha : |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀),
  F i (FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha) a = FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha
```

## parametricFixedPt_lip

Parameter-Lipschitz stability of `parametricFixedPt` with explicit constant $4 L_0$: $\|x_i^a - x_i^{a'}\| \le 4 L_0 |a - a'|$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L613) · theorem

```lean
@FixedPoint.parametricFixedPt_lip : ∀ {ι : Type u_1} {X : ι → Type u_2} [inst : (i : ι) → NormedAddCommGroup (X i)]
  [inst_1 : ∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ L₀ : ℝ} (hC₀ : 0 < C₀)
  (hb₀ : 0 < b₀) (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
  (hLip :
    ∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖),
  (∀ (i : ι) (x : X i) (a a' : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ → ‖F i x a - F i x a'‖ ≤ L₀ * |a - a'|) →
    ∀ (i : ι) {a a' : ℝ} (ha : |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀)
      (ha' : |a'| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀),
      ‖FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha -
            FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a' ha'‖ ≤
        4 * L₀ * |a - a'|
```

## parametricFixedPt_mem_closedBall

Closed-ball membership for `parametricFixedPt`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L565) · theorem

```lean
@FixedPoint.parametricFixedPt_mem_closedBall : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] [inst_1 : ∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i}
  {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
  (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
  (hLip :
    ∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
  (i : ι) (a : ℝ) (ha : |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀),
  FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha ∈
    Metric.closedBall 0 (FixedPoint.parametricContractionRadius C₀ b₀)
```

## parametricFixedPt_norm_le

Norm bound $\|x_i^a\| \le r_1(C_0, b_0)$ for `parametricFixedPt`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L555) · theorem

```lean
@FixedPoint.parametricFixedPt_norm_le : ∀ {ι : Type u_1} {X : ι → Type u_2} [inst : (i : ι) → NormedAddCommGroup (X i)]
  [inst_1 : ∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
  (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
  (hLip :
    ∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
  (i : ι) (a : ℝ) (ha : |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀),
  ‖FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀
```

## parametricFixedPt_norm_le_mul_abs

Linear amplitude bound $\|x_i^a\| \le 4 C_0 |a|$ for `parametricFixedPt`.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L600) · theorem

```lean
@FixedPoint.parametricFixedPt_norm_le_mul_abs : ∀ {ι : Type u_1} {X : ι → Type u_2}
  [inst : (i : ι) → NormedAddCommGroup (X i)] [inst_1 : ∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i}
  {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
  (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
  (hLip :
    ∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
  (i : ι) (a : ℝ) (ha : |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀),
  ‖FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha‖ ≤ 4 * C₀ * |a|
```

## parametricFixedPt_spec

`parametricFixedPt` lies in $\overline{B}(0, r_1)$ and solves $F_i(x, a) = x$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L542) · theorem

```lean
@FixedPoint.parametricFixedPt_spec : ∀ {ι : Type u_1} {X : ι → Type u_2} [inst : (i : ι) → NormedAddCommGroup (X i)]
  [inst_1 : ∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
  (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
  (hLip :
    ∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
  (i : ι) (a : ℝ) (ha : |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀),
  ‖FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ ∧
    F i (FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha) a =
      FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha
```

## parametricFixedPt_unique

Uniqueness characterization of `parametricFixedPt` in $\overline{B}(0, r_1)$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L588) · theorem

```lean
@FixedPoint.parametricFixedPt_unique : ∀ {ι : Type u_1} {X : ι → Type u_2} [inst : (i : ι) → NormedAddCommGroup (X i)]
  [inst_1 : ∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
  (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
  (hLip :
    ∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
  {i : ι} {a : ℝ} (ha : |a| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀) {x : X i},
  ‖x‖ ≤ FixedPoint.parametricContractionRadius C₀ b₀ →
    F i x a = x → x = FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i a ha
```

## parametricFixedPt_zero

At parameter $a = 0$, `parametricFixedPt` vanishes identically: $x_i^0 = 0$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L633) · theorem

```lean
@FixedPoint.parametricFixedPt_zero : ∀ {ι : Type u_1} {X : ι → Type u_2} [inst : (i : ι) → NormedAddCommGroup (X i)]
  [inst_1 : ∀ (i : ι), CompleteSpace (X i)] {F : (i : ι) → X i → ℝ → X i} {C₀ a₀ b₀ : ℝ} (hC₀ : 0 < C₀) (hb₀ : 0 < b₀)
  (hMap : ∀ (i : ι) (x : X i) (a : ℝ), ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
  (hLip :
    ∀ (i : ι) (x x' : X i) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ → ‖F i x a - F i x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
  (i : ι) (ha0 : |0| ≤ FixedPoint.parametricContractionParamBound C₀ a₀ b₀),
  FixedPoint.parametricFixedPt hC₀ hb₀ hMap hLip i 0 ha0 = 0
```

## realQuadMap_existsUnique_fixedPoint

Positive concrete witness on $\mathbb{R}$: the quadratic map $F(x, a) = a + x^2$ satisfies all hypotheses with $C_0 = a_0 = b_0 = L_0 = 1$, giving thresholds $r_1 = \frac{1}{4}$ and $a_1 = \frac{1}{8}$, unique fixed points on $[-1/4, 1/4]$ for $|a| \le \frac{1}{8}$ with $|x| \le 4 |a|$ and $|x - x'| \le 4 |a - a'|$, and exact value $x = \frac{1}{8}$ at $a = \frac{7}{64}$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L653) · theorem

```lean
@FixedPoint.realQuadMap_existsUnique_fixedPoint : have F := fun x x_1 a => a + x_1 ^ 2;
FixedPoint.parametricContractionRadius 1 1 = 1 / 4 ∧
  FixedPoint.parametricContractionParamBound 1 1 1 = 1 / 8 ∧
    ∃ (hMap : ∀ (i : Unit) (x a : ℝ), ‖x‖ ≤ 1 → |a| ≤ 1 → ‖F i x a‖ ≤ 1 * (|a| + ‖x‖ ^ 2)) (hLip :
      ∀ (i : Unit) (x x' a : ℝ),
        ‖x‖ ≤ 1 → ‖x'‖ ≤ 1 → |a| ≤ 1 → ‖F i x a - F i x' a‖ ≤ 1 * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖),
      (∀ (i : Unit) (x a a' : ℝ), ‖x‖ ≤ 1 → |a| ≤ 1 → |a'| ≤ 1 → ‖F i x a - F i x a'‖ ≤ 1 * |a - a'|) ∧
        (∀ (a : ℝ), |a| ≤ 1 / 8 → ∃! x, |x| ≤ 1 / 4 ∧ a + x ^ 2 = x) ∧
          (∀ (a : ℝ) (ha : |a| ≤ FixedPoint.parametricContractionParamBound 1 1 1),
              |FixedPoint.parametricFixedPt zero_lt_one zero_lt_one hMap hLip () a ha| ≤ 4 * |a|) ∧
            (∀ (a a' : ℝ) (ha : |a| ≤ FixedPoint.parametricContractionParamBound 1 1 1)
                (ha' : |a'| ≤ FixedPoint.parametricContractionParamBound 1 1 1),
                |FixedPoint.parametricFixedPt zero_lt_one zero_lt_one hMap hLip () a ha -
                      FixedPoint.parametricFixedPt zero_lt_one zero_lt_one hMap hLip () a' ha'| ≤
                  4 * |a - a'|) ∧
              (∀ (ha0 : |0| ≤ FixedPoint.parametricContractionParamBound 1 1 1),
                  FixedPoint.parametricFixedPt zero_lt_one zero_lt_one hMap hLip () 0 ha0 = 0) ∧
                ∀ (ha7 : |7 / 64| ≤ FixedPoint.parametricContractionParamBound 1 1 1),
                  FixedPoint.parametricFixedPt zero_lt_one zero_lt_one hMap hLip () (7 / 64) ha7 = 1 / 8
```

## realQuadMap_exists_two_fixedPoints_at_zero

Sharpness witness for the ball restriction in uniqueness: for $F(x, a) = a + x^2$ with $C_0 = a_0 = b_0 = 1$ at parameter $a = 0$, both $x = 0$ and $x = 1$ are fixed points in $\overline{B}(0, b_0) = [-1, 1]$ with $0 \ne 1$ and $|1| > r_1 = \frac{1}{4}$, so uniqueness fails on the full ambient ball $\overline{B}(0, b_0)$.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L734) · theorem

```lean
@FixedPoint.realQuadMap_exists_two_fixedPoints_at_zero : ∃ x y,
  x ∈ Metric.closedBall 0 1 ∧
    y ∈ Metric.closedBall 0 1 ∧ 0 + x ^ 2 = x ∧ 0 + y ^ 2 = y ∧ x ≠ y ∧ FixedPoint.parametricContractionRadius 1 1 < |y|
```

## realQuadMap_not_exists_fixedPoint_of_gt_quarter

Sharpness witness for parameter smallness: the same quadratic map $F(x, a) = a + x^2$ satisfies all assumptions with $C_0 = a_0 = b_0 = 1$, yet whenever $a > \frac{1}{4}$ (including $a = \frac{1}{2} \le a_0$), the equation $a + x^2 = x$ has no real fixed point at all.

[PDEControl.Estimates.ParametricContraction](PDEControl/Estimates/ParametricContraction.lean#L724) · theorem

```lean
@FixedPoint.realQuadMap_not_exists_fixedPoint_of_gt_quarter : ∀ {a : ℝ}, 1 / 4 < a → ¬∃ x, a + x ^ 2 = x
```

## dalang_iterated_gronwall

**Dalang's iterated Gronwall lemma** (0-indexed form). If interval-integrable functions `ϕ : ℕ → ℝ → ℝ` on `[0, T]` satisfy `ϕ 0 t ≤ M` and the integral recurrence `ϕ (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, ϕ n s` for all `t ∈ [0, T]` with `0 ≤ C`, then `ϕ n t ≤ M * (C * t) ^ n / n!` for all `n : ℕ` and `t ∈ [0, T]`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L66) · theorem

```lean
@MeasureTheory.dalang_iterated_gronwall : ∀ {T C M : ℝ},
  0 ≤ C →
    ∀ {ϕ : ℕ → ℝ → ℝ},
      (∀ (n : ℕ), IntervalIntegrable (ϕ n) MeasureTheory.MeasureSpace.volume 0 T) →
        (∀ t ∈ Set.Icc 0 T, ϕ 0 t ≤ M) →
          (∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, ϕ (n + 1) t ≤ C * ∫ (s : ℝ) in 0..t, ϕ n s) →
            ∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, ϕ n t ≤ M * (C * t) ^ n / ↑n.factorial
```

## dalang_iterated_gronwall_one

**Dalang's iterated Gronwall lemma** (1-indexed form). If interval-integrable functions `ϕ : ℕ → ℝ → ℝ` on `[0, T]` satisfy `ϕ 1 t ≤ M` and `ϕ (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, ϕ n s` for all `n ≥ 1` and `t ∈ [0, T]` with `0 ≤ C`, then `ϕ n t ≤ M * (C * t) ^ (n - 1) / (n - 1)!` for all `n ≥ 1` and `t ∈ [0, T]`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L119) · theorem

```lean
@MeasureTheory.dalang_iterated_gronwall_one : ∀ {T C M : ℝ},
  0 ≤ C →
    ∀ {ϕ : ℕ → ℝ → ℝ},
      (∀ n ≥ 1, IntervalIntegrable (ϕ n) MeasureTheory.MeasureSpace.volume 0 T) →
        (∀ t ∈ Set.Icc 0 T, ϕ 1 t ≤ M) →
          (∀ n ≥ 1, ∀ t ∈ Set.Icc 0 T, ϕ (n + 1) t ≤ C * ∫ (s : ℝ) in 0..t, ϕ n s) →
            ∀ n ≥ 1, ∀ t ∈ Set.Icc 0 T, ϕ n t ≤ M * (C * t) ^ (n - 1) / ↑(n - 1).factorial
```

## eq_zero_of_le_mul_integral_div_sqrt

**Uniqueness for singular $(t - s)^{-1/2}$ Volterra–Gronwall inequalities**: if a nonnegative, bounded, interval-integrable function `f : ℝ → ℝ` on `[0, T]` satisfies `f t ≤ C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)` for all `t ∈ [0, T]` with `0 ≤ C`, then `f t = 0` for all `t ∈ [0, T]`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L554) · theorem

```lean
@MeasureTheory.eq_zero_of_le_mul_integral_div_sqrt : ∀ {T C M : ℝ},
  0 ≤ C →
    ∀ {f : ℝ → ℝ},
      (∀ t ∈ Set.Icc 0 T, 0 ≤ f t) →
        IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T →
          (∀ t ∈ Set.Icc 0 T, f t ≤ M) →
            (∀ t ∈ Set.Icc 0 T, f t ≤ C * ∫ (s : ℝ) in 0..t, f s / √(t - s)) → ∀ t ∈ Set.Icc 0 T, f t = 0
```

## eq_zero_of_le_mul_integral_div_sqrt_of_monotone

Monotone specialization of `eq_zero_of_le_mul_integral_div_sqrt`: a nonnegative monotone function `f : ℝ → ℝ` on `[0, T]` satisfying `f t ≤ C * ∫ s in (0 : ℝ)..t, f s / Real.sqrt (t - s)` for all `t ∈ [0, T]` with `0 ≤ C` vanishes identically on `[0, T]`, without separate integrability or boundedness hypotheses.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L582) · theorem

```lean
@MeasureTheory.eq_zero_of_le_mul_integral_div_sqrt_of_monotone : ∀ {T C : ℝ},
  0 ≤ C →
    ∀ {f : ℝ → ℝ},
      (∀ t ∈ Set.Icc 0 T, 0 ≤ f t) →
        MonotoneOn f (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, f t ≤ C * ∫ (s : ℝ) in 0..t, f s / √(t - s)) → ∀ t ∈ Set.Icc 0 T, f t = 0
```

## eq_zero_of_self_iterated_integral_le

Stationary consequence of Dalang's iterated Gronwall lemma: a nonnegative bounded interval-integrable function `f` on `[0, T]` satisfying `f t ≤ C * ∫ s in (0 : ℝ)..t, f s` for all `t ∈ [0, T]` with `0 ≤ C` vanishes identically on `[0, T]`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L136) · theorem

```lean
@MeasureTheory.eq_zero_of_self_iterated_integral_le : ∀ {T C M : ℝ},
  0 ≤ C →
    ∀ {f : ℝ → ℝ},
      (∀ t ∈ Set.Icc 0 T, 0 ≤ f t) →
        IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T →
          (∀ t ∈ Set.Icc 0 T, f t ≤ M) →
            (∀ t ∈ Set.Icc 0 T, f t ≤ C * ∫ (s : ℝ) in 0..t, f s) → ∀ t ∈ Set.Icc 0 T, f t = 0
```

## exists_uniform_bound_of_singular_picard_ineq

**Uniform Picard moment bound for singular $(t - s)^{-1/2}$ Volterra recurrences**. If `K : ℕ → ℝ → ℝ` satisfies `K 0 t = 0`, `0 ≤ K n t`, `MonotoneOn (K n) (Icc 0 T)`, and `K (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, (A + K n s) / Real.sqrt (t - s)` for all `n : ℕ` and `t ∈ [0, T]` (with `0 ≤ C`, `0 ≤ A`, `0 ≤ T`), then there exists `B ≥ 0` such that `K n t ≤ B` for all `n : ℕ` and all `t ∈ [0, T]`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L712) · theorem

```lean
@MeasureTheory.exists_uniform_bound_of_singular_picard_ineq : ∀ {T C A : ℝ},
  0 ≤ T →
    0 ≤ C →
      0 ≤ A →
        ∀ {K : ℕ → ℝ → ℝ},
          (∀ t ∈ Set.Icc 0 T, K 0 t = 0) →
            (∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, 0 ≤ K n t) →
              (∀ (n : ℕ), MonotoneOn (K n) (Set.Icc 0 T)) →
                (∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, K (n + 1) t ≤ C * ∫ (s : ℝ) in 0..t, (A + K n s) / √(t - s)) →
                  ∃ B, 0 ≤ B ∧ ∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, K n t ≤ B
```

## integrableOn_rpow_neg_half

The power function `u ↦ u ^ (-1 / 2)` is integrable on `Ioc 0 t` for every `t ≥ 0`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L229) · theorem

```lean
@MeasureTheory.integrableOn_rpow_neg_half : ∀ {t : ℝ},
  0 ≤ t → MeasureTheory.IntegrableOn (fun u => u ^ (-(1 / 2))) (Set.Ioc 0 t) MeasureTheory.MeasureSpace.volume
```

## integral_inv_sqrt_mul_le_of_monotone

**Monotone singular convolution shift**: if `g : ℝ → ℝ` is nonnegative and monotone on `[0, T]`, then for all `0 ≤ r ≤ t ≤ T`, `∫ s in (0 : ℝ)..r, g s / Real.sqrt (r - s) ≤ ∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s)`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L291) · theorem

```lean
@MeasureTheory.integral_inv_sqrt_mul_le_of_monotone : ∀ {T r t : ℝ} {g : ℝ → ℝ},
  (∀ s ∈ Set.Icc 0 T, 0 ≤ g s) →
    MonotoneOn g (Set.Icc 0 T) →
      0 ≤ r → r ≤ t → t ≤ T → ∫ (s : ℝ) in 0..r, g s / √(r - s) ≤ ∫ (s : ℝ) in 0..t, g s / √(t - s)
```

## intervalIntegrable_div_sqrt_sub_of_bounded

If `g : ℝ → ℝ` is `AEStronglyMeasurable` on `Ioc 0 t` and bounded in norm by `B` on `Ioc 0 t`, then `s ↦ g s / Real.sqrt (t - s)` is interval-integrable on `[0, t]`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L252) · theorem

```lean
@MeasureTheory.intervalIntegrable_div_sqrt_sub_of_bounded : ∀ {t B : ℝ},
  0 ≤ t →
    ∀ {g : ℝ → ℝ},
      MeasureTheory.AEStronglyMeasurable g (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 t)) →
        (∀ s ∈ Set.Ioc 0 t, ‖g s‖ ≤ B) →
          IntervalIntegrable (fun s => g s / √(t - s)) MeasureTheory.MeasureSpace.volume 0 t
```

## intervalIntegrable_inv_sqrt_sub

For every `t ≥ 0`, the inverse-square-root kernel `s ↦ (Real.sqrt (t - s))⁻¹` is interval-integrable on `[0, t]`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L237) · theorem

```lean
@MeasureTheory.intervalIntegrable_inv_sqrt_sub : ∀ {t : ℝ},
  0 ≤ t → IntervalIntegrable (fun s => (√(t - s))⁻¹) MeasureTheory.MeasureSpace.volume 0 t
```

## singular_inv_sqrt_holder_upgrade

**Hölder upgrade for the $(t - s)^{-1/2}$ kernel** (general exponent `q > 2`). Let `q > 2` with conjugate exponent `p = q / (q - 1) ∈ (1, 2)`. If `g : ℝ → ℝ` is nonnegative and `AEStronglyMeasurable` on `Ioc 0 t` with `s ↦ (g s) ^ q` interval-integrable on `[0, t]` and `0 ≤ t ≤ T`, then `(∫ s in (0 : ℝ)..t, g s / Real.sqrt (t - s)) ^ q ≤ (T ^ (1 - p / 2) / (1 - p / 2)) ^ (q / p) * ∫ s in (0 : ℝ)..t, (g s) ^ q`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L364) · theorem

```lean
@MeasureTheory.singular_inv_sqrt_holder_upgrade : ∀ {T t q : ℝ},
  2 < q →
    0 ≤ t →
      t ≤ T →
        ∀ {g : ℝ → ℝ},
          (∀ s ∈ Set.Ioc 0 t, 0 ≤ g s) →
            MeasureTheory.AEStronglyMeasurable g (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 t)) →
              IntervalIntegrable (fun s => g s ^ q) MeasureTheory.MeasureSpace.volume 0 t →
                (∫ (s : ℝ) in 0..t, g s / √(t - s)) ^ q ≤
                  (T ^ (1 - q / (q - 1) / 2) / (1 - q / (q - 1) / 2)) ^ (q / (q / (q - 1))) * ∫ (s : ℝ) in 0..t, g s ^ q
```

## singular_inv_sqrt_holder_upgrade_cube

Concrete `q = 3` specialization of `singular_inv_sqrt_holder_upgrade`, with conjugate exponent `p = 3 / 2` and explicit constant `16 * Real.sqrt T`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L479) · theorem

```lean
@MeasureTheory.singular_inv_sqrt_holder_upgrade_cube : ∀ {T t : ℝ},
  0 ≤ t →
    t ≤ T →
      ∀ {g : ℝ → ℝ},
        (∀ s ∈ Set.Ioc 0 t, 0 ≤ g s) →
          MeasureTheory.AEStronglyMeasurable g (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 t)) →
            IntervalIntegrable (fun s => g s ^ 3) MeasureTheory.MeasureSpace.volume 0 t →
              (∫ (s : ℝ) in 0..t, g s / √(t - s)) ^ 3 ≤ 16 * √T * ∫ (s : ℝ) in 0..t, g s ^ 3
```

## summable_rpow_factorial_bound

For every `θ > 0` and nonnegative `M, C, t`, the sequence `(M * (C * t) ^ n / n!) ^ θ` is summable over `ℕ`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L156) · theorem

```lean
@MeasureTheory.summable_rpow_factorial_bound : ∀ {θ M C t : ℝ},
  0 < θ → 0 ≤ M → 0 ≤ C → 0 ≤ t → Summable fun n => (M * (C * t) ^ n / ↑n.factorial) ^ θ
```

## summable_rpow_of_dalang_iterated_gronwall

Summability of positive real powers under Dalang's iterated Gronwall hypotheses: for every `θ > 0` and every `t ∈ [0, T]`, `∑ n, (ϕ n t) ^ θ` converges.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L205) · theorem

```lean
@MeasureTheory.summable_rpow_of_dalang_iterated_gronwall : ∀ {T C M θ : ℝ},
  0 ≤ C →
    0 ≤ M →
      0 < θ →
        ∀ {ϕ : ℕ → ℝ → ℝ},
          (∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, 0 ≤ ϕ n t) →
            (∀ (n : ℕ), IntervalIntegrable (ϕ n) MeasureTheory.MeasureSpace.volume 0 T) →
              (∀ t ∈ Set.Icc 0 T, ϕ 0 t ≤ M) →
                (∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, ϕ (n + 1) t ≤ C * ∫ (s : ℝ) in 0..t, ϕ n s) →
                  ∀ {t : ℝ}, t ∈ Set.Icc 0 T → Summable fun n => ϕ n t ^ θ
```

## summable_rpow_of_singular_picard_diff

**Power summability for singular $(t - s)^{-1/2}$ Picard differences**: if `D : ℕ → ℝ → ℝ` is nonnegative, monotone on `[0, T]` for each `n`, and satisfies `D (n + 1) t ≤ C * ∫ s in (0 : ℝ)..t, D n s / Real.sqrt (t - s)` for all `n : ℕ` and `t ∈ [0, T]` (with `0 ≤ C` and `0 ≤ T`), then `∑ n, (D n t) ^ θ` converges for every `θ > 0` and every `t ∈ [0, T]`.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L816) · theorem

```lean
@MeasureTheory.summable_rpow_of_singular_picard_diff : ∀ {T C θ : ℝ},
  0 ≤ T →
    0 ≤ C →
      0 < θ →
        ∀ {D : ℕ → ℝ → ℝ},
          (∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, 0 ≤ D n t) →
            (∀ (n : ℕ), MonotoneOn (D n) (Set.Icc 0 T)) →
              (∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, D (n + 1) t ≤ C * ∫ (s : ℝ) in 0..t, D n s / √(t - s)) →
                ∀ {t : ℝ}, t ∈ Set.Icc 0 T → Summable fun n => D n t ^ θ
```

## summable_sqrt_of_singular_picard_diff

**Square-root summability for singular $(t - s)^{-1/2}$ Picard differences**: under the hypotheses of `summable_rpow_of_singular_picard_diff`, the series `∑ n, Real.sqrt (D n T)` converges.

[PDEControl.Estimates.SingularGronwall](PDEControl/Estimates/SingularGronwall.lean#L849) · theorem

```lean
@MeasureTheory.summable_sqrt_of_singular_picard_diff : ∀ {T C : ℝ},
  0 ≤ T →
    0 ≤ C →
      ∀ {D : ℕ → ℝ → ℝ},
        (∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, 0 ≤ D n t) →
          (∀ (n : ℕ), MonotoneOn (D n) (Set.Icc 0 T)) →
            (∀ (n : ℕ), ∀ t ∈ Set.Icc 0 T, D (n + 1) t ≤ C * ∫ (s : ℝ) in 0..t, D n s / √(t - s)) →
              Summable fun n => √(D n T)
```

## NoSlip.Analysis.A.coercive_compact_inverse

Poincaré control, compact energy embedding, compact positive inverse and Stokes eigenbasis together.

[PDEControl.Domain.A.StokesForm](PDEControl/Domain/A/StokesForm.lean#L53) · theorem

```lean
@NoSlip.Analysis.A.coercive_compact_inverse : ∀ {d : ℕ} [inst : NeZero d] {D : Set (NoSlip.NS.Space d)}
  (hd : NoSlip.NS.Regular D),
  (∃ K,
      0 < K ∧
        ∀ (v : NoSlip.NS.State D) (q : NoSlip.NS.Grad D),
          NoSlip.NS.Dirichlet (↑v) q → ‖v‖ ^ 2 ≤ K ^ 2 * NoSlip.NS.diss q) ∧
    IsCompactOperator ⇑(NoSlip.Form.inclusion hd) ∧
      (∃ T,
          (∀ (u f : NoSlip.NS.State D), NoSlip.Form.Stokes u f ↔ T f = u) ∧
            IsCompactOperator ⇑T ∧
              Function.Injective ⇑T ∧ (↑T).IsSymmetric ∧ ∀ (f : NoSlip.NS.State D), 0 ≤ Inner.inner ℝ (T f) f) ∧
        Nonempty (NoSlip.Form.Spectrum D)
```

## NoSlip.Analysis.A.compact_positive_basis

A compact positive injective symmetric operator has a countable eigenbasis with positive reciprocal rates and finite sublevels.

[PDEControl.Domain.A.StokesBasis](PDEControl/Domain/A/StokesBasis.lean#L50) · theorem

```lean
@NoSlip.Analysis.A.compact_positive_basis : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E),
  IsCompactOperator ⇑T →
    Function.Injective ⇑T →
      (↑T).IsSymmetric →
        (∀ (x : E), 0 ≤ Inner.inner ℝ (T x) x) →
          ∃ ι,
            ∃ (_ : Countable ι),
              ∃ b rates,
                (∀ (i : ι), 0 < rates i) ∧
                  (∀ (i : ι), T (b i) = (rates i)⁻¹ • b i) ∧ ∀ (R : ℝ), {i | rates i ≤ R}.Finite
```

## NoSlip.Analysis.D.dirichlet_density

Approximate a finite energy solenoidal field in the graph norm.

[PDEControl.Domain.D.Density](PDEControl/Domain/D/Density.lean#L62) · theorem

```lean
@NoSlip.Analysis.D.dirichlet_density : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  NoSlip.NS.Regular D →
    ∀ (v : NoSlip.NS.State D) {q : NoSlip.NS.Grad D},
      NoSlip.NS.Dirichlet (↑v) q → ∀ (ε : ℝ), 0 < ε → ∃ u, ‖u.value - ↑v‖ ^ 2 + NoSlip.NS.diss (u.gradient - q) < ε
```

## NoSlip.Analysis.D.inward_pushforward

Approximation of states by smooth solenoidal tests with simultaneous convergence of Dirichlet gradients.

[PDEControl.Domain.D.Density](PDEControl/Domain/D/Density.lean#L45) · theorem

```lean
@NoSlip.Analysis.D.inward_pushforward : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  NoSlip.NS.Regular D →
    ∃ u,
      (∀ (v : NoSlip.NS.State D), Filter.Tendsto (fun n => (u n v).value) Filter.atTop (nhds ↑v)) ∧
        ∀ (v : NoSlip.NS.State D) (q : NoSlip.NS.Grad D),
          NoSlip.NS.Dirichlet (↑v) q → Filter.Tendsto (fun n => (u n v).gradient) Filter.atTop (nhds q)
```

## NoSlip.D.d3_L2_norm_sq_integral

Express the squared Bochner L² norm as the integral of the squared pointwise norm.

[PDEControl.Domain.D.D42_BochnerEhrling](PDEControl/Domain/D/D42_BochnerEhrling.lean#L17) · theorem

```lean
@NoSlip.D.d3_L2_norm_sq_integral : ∀ {X : Type u_1} {E : Type u_2} [inst : MeasurableSpace X]
  [inst_1 : NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : MeasureTheory.Measure X) (f : ↥(MeasureTheory.Lp E 2 μ)),
  ‖f‖ ^ 2 = ∫ (t : X), ‖↑↑f t‖ ^ 2 ∂μ
```

## NoSlip.D.d3_L2_sq_integrable

The squared pointwise norm of an L² representative is integrable.

[PDEControl.Domain.D.D42_BochnerEhrling](PDEControl/Domain/D/D42_BochnerEhrling.lean#L26) · theorem

```lean
@NoSlip.D.d3_L2_sq_integrable : ∀ {X : Type u_1} {E : Type u_2} [inst : MeasurableSpace X]
  [inst_1 : NormedAddCommGroup E] (μ : MeasureTheory.Measure X) (f : ↥(MeasureTheory.Lp E 2 μ)),
  MeasureTheory.Integrable (fun t => ‖↑↑f t‖ ^ 2) μ
```

## NoSlip.D.d3_compLp_sub

Composition by a bounded linear operator preserves subtraction in L².

[PDEControl.Domain.D.D42_BochnerEhrling](PDEControl/Domain/D/D42_BochnerEhrling.lean#L32) · theorem

```lean
@NoSlip.D.d3_compLp_sub : ∀ {X : Type u_1} {E : Type u_2} {G : Type u_3} [inst : MeasurableSpace X]
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℝ E] [inst_3 : NormedAddCommGroup G] [inst_4 : NormedSpace ℝ G]
  (μ : MeasureTheory.Measure X) (L : E →L[ℝ] G) (f g : ↥(MeasureTheory.Lp E 2 μ)),
  L.compLp (f - g) = L.compLp f - L.compLp g
```

## NoSlip.D.d3_compact_finite_tests

Bound squared norms on a compact set by finitely many weighted tests from a separating family and a positive error.

[PDEControl.Domain.D.D41_EhrlingFinite](PDEControl/Domain/D/D41_EhrlingFinite.lean#L18) · theorem

```lean
@NoSlip.D.d3_compact_finite_tests : ∀ {H : Type u_1} {ι : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : NormedSpace ℝ H] (K : Set H),
  IsCompact K →
    ∀ (ℓ : ι → H →L[ℝ] ℝ),
      (∀ (x : H), x ≠ 0 → ∃ j, (ℓ j) x ≠ 0) →
        ∀ (ε : ℝ), 0 < ε → ∃ F, ∀ x ∈ K, ‖x‖ ^ 2 ≤ ε + ∑ p ∈ F, ↑p.2 * ‖(ℓ p.1) x‖ ^ 2
```

## NoSlip.D.d3_ehrling_L2

Obtain finitely many observations selected from a separating family in the integrated Ehrling inequality for a compact embedding.

[PDEControl.Domain.D.D42_BochnerEhrling](PDEControl/Domain/D/D42_BochnerEhrling.lean#L88) · theorem

```lean
@NoSlip.D.d3_ehrling_L2 : ∀ {X : Type u_1} {V : Type u_2} {H : Type u_3} {ι : Type u_4} [inst : MeasurableSpace X]
  [inst_1 : NormedAddCommGroup V] [inst_2 : InnerProductSpace ℝ V] [inst_3 : NormedAddCommGroup H]
  [inst_4 : InnerProductSpace ℝ H] (μ : MeasureTheory.Measure X) (i : V →L[ℝ] H),
  IsCompact (closure (⇑i '' Metric.closedBall 0 1)) →
    ∀ (ℓ : ι → H →L[ℝ] ℝ),
      (∀ (x : H), x ≠ 0 → ∃ j, (ℓ j) x ≠ 0) →
        ∀ (ε : ℝ),
          0 < ε →
            ∃ F,
              ∀ (f : ↥(MeasureTheory.Lp V 2 μ)),
                ‖i.compLp f‖ ^ 2 ≤ ε * ‖f‖ ^ 2 + ∑ p ∈ F, ↑p.2 * ‖(ℓ p.1).compLp (i.compLp f)‖ ^ 2
```

## NoSlip.D.d3_ehrling_finite

Control the image norm squared by a small multiple of the source norm squared and finitely many weighted observations.

[PDEControl.Domain.D.D41_EhrlingFinite](PDEControl/Domain/D/D41_EhrlingFinite.lean#L68) · theorem

```lean
@NoSlip.D.d3_ehrling_finite : ∀ {V : Type u_1} {H : Type u_2} {ι : Type u_3} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H] (i : V →L[ℝ] H),
  IsCompact (closure (⇑i '' Metric.closedBall 0 1)) →
    ∀ (ℓ : ι → H →L[ℝ] ℝ),
      (∀ (x : H), x ≠ 0 → ∃ j, (ℓ j) x ≠ 0) →
        ∀ (ε : ℝ), 0 < ε → ∃ F, ∀ (v : V), ‖i v‖ ^ 2 ≤ ε * ‖v‖ ^ 2 + ∑ p ∈ F, ↑p.2 * ‖(ℓ p.1) (i v)‖ ^ 2
```

## NoSlip.D.d3_integrate_finite_tests

Lift a fixed finite observation inequality to Bochner L² with the same tests.

[PDEControl.Domain.D.D42_BochnerEhrling](PDEControl/Domain/D/D42_BochnerEhrling.lean#L41) · theorem

```lean
@NoSlip.D.d3_integrate_finite_tests : ∀ {X : Type u_1} {V : Type u_2} {H : Type u_3} {ι : Type u_4}
  [inst : MeasurableSpace X] [inst_1 : NormedAddCommGroup V] [inst_2 : InnerProductSpace ℝ V]
  [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] (μ : MeasureTheory.Measure X) (i : V →L[ℝ] H)
  (ℓ : ι → H →L[ℝ] ℝ) (ε : ℝ) (F : Finset (ι × ℕ)),
  (∀ (v : V), ‖i v‖ ^ 2 ≤ ε * ‖v‖ ^ 2 + ∑ p ∈ F, ↑p.2 * ‖(ℓ p.1) (i v)‖ ^ 2) →
    ∀ (f : ↥(MeasureTheory.Lp V 2 μ)),
      ‖i.compLp f‖ ^ 2 ≤ ε * ‖f‖ ^ 2 + ∑ p ∈ F, ↑p.2 * ‖(ℓ p.1).compLp (i.compLp f)‖ ^ 2
```

## NoSlip.Form.Energy

Solenoidal Dirichlet energy space realized through gradients.

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L28) · def

```lean
@NoSlip.Form.Energy : {d : ℕ} → Set (NoSlip.NS.Space d) → Type
```

## NoSlip.Form.Spectrum

Countable Hilbert eigenbasis for the Stokes graph with finite rate sublevels.

[PDEControl.Domain.A.StokesForm](PDEControl/Domain/A/StokesForm.lean#L17) · structure

```lean
@NoSlip.Form.Spectrum : {d : ℕ} → Set (NoSlip.NS.Space d) → Type 1
```

## NoSlip.Form.Spectrum.Root

Unbounded Stokes square root defined as a graph of spectral coefficients.

[PDEControl.Domain.A.SquareRoot](PDEControl/Domain/A/SquareRoot.lean#L19) · def

```lean
@NoSlip.Form.Spectrum.Root : {d : ℕ} →
  {D : Set (NoSlip.NS.Space d)} → NoSlip.Form.Spectrum D → NoSlip.NS.State D → NoSlip.NS.State D → Prop
```

## NoSlip.Form.Spectrum.energyBasis

Hilbert basis for the solenoidal energy space.

[PDEControl.Domain.A.EnergyBasis](PDEControl/Domain/A/EnergyBasis.lean#L63) · def

```lean
@NoSlip.Form.Spectrum.energyBasis : {d : ℕ} →
  {D : Set (NoSlip.NS.Space d)} →
    [NeZero d] → (s : NoSlip.Form.Spectrum D) → NoSlip.NS.Regular D → HilbertBasis s.Index ℝ (NoSlip.Form.Energy D)
```

## NoSlip.Form.Spectrum.energy_coeff

Energy coordinates are velocity coordinates scaled by the square root of the rate.

[PDEControl.Domain.A.EnergyBasis](PDEControl/Domain/A/EnergyBasis.lean#L67) · theorem

```lean
@NoSlip.Form.Spectrum.energy_coeff : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d]
  (s : NoSlip.Form.Spectrum D) (hd : NoSlip.NS.Regular D) (i : s.Index) (x : NoSlip.Form.Energy D),
  Inner.inner ℝ ((s.energyBasis hd) i) x = √(s.rate i) * Inner.inner ℝ (s.basis i) ((NoSlip.Form.inclusion hd) x)
```

## NoSlip.Form.Spectrum.energy_graph

Equivalence between the energy relation and the square root graph with a specified squared norm.

[PDEControl.Domain.A.SquareRoot](PDEControl/Domain/A/SquareRoot.lean#L57) · theorem

```lean
@NoSlip.Form.Spectrum.energy_graph : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D) [NeZero d],
  NoSlip.NS.Regular D → ∀ (u : NoSlip.NS.State D) (e : ℝ), NoSlip.NS.V D u e ↔ ∃ g, s.Root u g ∧ ‖g‖ ^ 2 = e
```

## NoSlip.Form.Spectrum.energy_series

Exact characterization of finite energy by a weighted spectral sum.

[PDEControl.Domain.A.SquareRoot](PDEControl/Domain/A/SquareRoot.lean#L73) · theorem

```lean
@NoSlip.Form.Spectrum.energy_series : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D) [NeZero d],
  NoSlip.NS.Regular D →
    ∀ (u : NoSlip.NS.State D) (e : ℝ),
      NoSlip.NS.V D u e ↔ HasSum (fun i => s.rate i * Inner.inner ℝ (s.basis i) u ^ 2) e
```

## NoSlip.Form.Spectrum.energy_to_root

Every energy vector belongs to the square root domain with matching norms.

[PDEControl.Domain.A.SquareRoot](PDEControl/Domain/A/SquareRoot.lean#L41) · theorem

```lean
@NoSlip.Form.Spectrum.energy_to_root : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D)
  [inst : NeZero d] (hd : NoSlip.NS.Regular D) (x : NoSlip.Form.Energy D),
  ∃ g, s.Root ((NoSlip.Form.inclusion hd) x) g ∧ ‖g‖ ^ 2 = ‖x‖ ^ 2
```

## NoSlip.Form.Spectrum.heat

Stokes semigroup with the identity convention at negative parameters.

[PDEControl.Domain.A.StokesHeat](PDEControl/Domain/A/StokesHeat.lean#L23) · def

```lean
@NoSlip.Form.Spectrum.heat : {d : ℕ} →
  {D : Set (NoSlip.NS.Space d)} → NoSlip.Form.Spectrum D → ℝ → NoSlip.NS.State D →L[ℝ] NoSlip.NS.State D
```

## NoSlip.Form.Spectrum.heat_add

Semigroup law for nonnegative times.

[PDEControl.Domain.A.StokesHeat](PDEControl/Domain/A/StokesHeat.lean#L38) · theorem

```lean
@NoSlip.Form.Spectrum.heat_add : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D) {t r : ℝ},
  0 ≤ t → 0 ≤ r → ∀ (x : NoSlip.NS.State D), (s.heat (t + r)) x = (s.heat t) ((s.heat r) x)
```

## NoSlip.Form.Spectrum.heat_coeff

Heat evolution multiplies each mode by its exponential decay factor.

[PDEControl.Domain.A.StokesHeat](PDEControl/Domain/A/StokesHeat.lean#L26) · theorem

```lean
@NoSlip.Form.Spectrum.heat_coeff : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D) {t : ℝ},
  0 ≤ t →
    ∀ (x : NoSlip.NS.State D) (i : s.Index),
      Inner.inner ℝ (s.basis i) ((s.heat t) x) = Real.exp (-(t * s.rate i)) * Inner.inner ℝ (s.basis i) x
```

## NoSlip.Form.Spectrum.heat_continuous

Strong continuity of the spectral evolution through time zero.

[PDEControl.Domain.A.HeatContinuity](PDEControl/Domain/A/HeatContinuity.lean#L16) · theorem

```lean
@NoSlip.Form.Spectrum.heat_continuous : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D)
  (x : NoSlip.NS.State D), Continuous fun t => (s.heat t) x
```

## NoSlip.Form.Spectrum.heat_factor

Bound the exponential symbol by one.

[PDEControl.Domain.A.StokesHeat](PDEControl/Domain/A/StokesHeat.lean#L18) · theorem

```lean
@NoSlip.Form.Spectrum.heat_factor : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D) (t : ℝ)
  (i : s.Index), |Real.exp (-(Max.max t 0 * s.rate i))| ≤ 1
```

## NoSlip.Form.Spectrum.heat_joint

Joint continuity in time and initial velocity.

[PDEControl.Domain.A.HeatContinuity](PDEControl/Domain/A/HeatContinuity.lean#L30) · theorem

```lean
@NoSlip.Form.Spectrum.heat_joint : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D),
  Continuous fun z => (s.heat z.1) z.2
```

## NoSlip.Form.Spectrum.heat_norm

The Stokes heat flow is contractive.

[PDEControl.Domain.A.StokesHeat](PDEControl/Domain/A/StokesHeat.lean#L30) · theorem

```lean
@NoSlip.Form.Spectrum.heat_norm : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D) (t : ℝ)
  (x : NoSlip.NS.State D), ‖(s.heat t) x‖ ≤ ‖x‖
```

## NoSlip.Form.Spectrum.heat_symmetric

Symmetry of the Stokes heat flow at nonnegative times.

[PDEControl.Domain.A.StokesHeat](PDEControl/Domain/A/StokesHeat.lean#L45) · theorem

```lean
@NoSlip.Form.Spectrum.heat_symmetric : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D) {t : ℝ},
  0 ≤ t → ∀ (x y : NoSlip.NS.State D), Inner.inner ℝ ((s.heat t) x) y = Inner.inner ℝ x ((s.heat t) y)
```

## NoSlip.Form.Spectrum.heat_zero

The time zero map fixes every state.

[PDEControl.Domain.A.StokesHeat](PDEControl/Domain/A/StokesHeat.lean#L33) · theorem

```lean
@NoSlip.Form.Spectrum.heat_zero : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D)
  (x : NoSlip.NS.State D), (s.heat 0) x = x
```

## NoSlip.Form.Spectrum.mode

Normalized energy eigenmode associated with a velocity eigenvector.

[PDEControl.Domain.A.EnergyBasis](PDEControl/Domain/A/EnergyBasis.lean#L28) · def

```lean
@NoSlip.Form.Spectrum.mode : {d : ℕ} →
  {D : Set (NoSlip.NS.Space d)} →
    [NeZero d] → (s : NoSlip.Form.Spectrum D) → NoSlip.NS.Regular D → s.Index → NoSlip.Form.Energy D
```

## NoSlip.Form.Spectrum.mode_coeff

Relation between energy and velocity coefficients.

[PDEControl.Domain.A.EnergyBasis](PDEControl/Domain/A/EnergyBasis.lean#L30) · theorem

```lean
@NoSlip.Form.Spectrum.mode_coeff : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d]
  (s : NoSlip.Form.Spectrum D) (hd : NoSlip.NS.Regular D) (i : s.Index) (x : NoSlip.Form.Energy D),
  Inner.inner ℝ (s.mode hd i) x = √(s.rate i) * Inner.inner ℝ (s.basis i) ((NoSlip.Form.inclusion hd) x)
```

## NoSlip.Form.Spectrum.mode_orthonormal

Energy modes are orthonormal.

[PDEControl.Domain.A.EnergyBasis](PDEControl/Domain/A/EnergyBasis.lean#L34) · theorem

```lean
@NoSlip.Form.Spectrum.mode_orthonormal : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d]
  (s : NoSlip.Form.Spectrum D) (hd : NoSlip.NS.Regular D), Orthonormal ℝ (s.mode hd)
```

## NoSlip.Form.Spectrum.mode_total

Energy modes have trivial orthogonal complement.

[PDEControl.Domain.A.EnergyBasis](PDEControl/Domain/A/EnergyBasis.lean#L49) · theorem

```lean
@NoSlip.Form.Spectrum.mode_total : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d]
  (s : NoSlip.Form.Spectrum D) (hd : NoSlip.NS.Regular D), (Submodule.span ℝ (Set.range (s.mode hd)))ᗮ = ⊥
```

## NoSlip.Form.Spectrum.resolvent

The inverse acts on each mode by the reciprocal Stokes rate.

[PDEControl.Domain.A.StokesForm](PDEControl/Domain/A/StokesForm.lean#L31) · theorem

```lean
@NoSlip.Form.Spectrum.resolvent : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (s : NoSlip.Form.Spectrum D)
  (hd : NoSlip.NS.Regular D) (i : s.Index), (NoSlip.Form.inverse hd) (s.basis i) = (s.rate i)⁻¹ • s.basis i
```

## NoSlip.Form.Spectrum.root_exists

Finite weighted energy gives a square root image.

[PDEControl.Domain.A.SquareRoot](PDEControl/Domain/A/SquareRoot.lean#L31) · theorem

```lean
@NoSlip.Form.Spectrum.root_exists : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D)
  {u : NoSlip.NS.State D}, (Summable fun i => s.rate i * Inner.inner ℝ (s.basis i) u ^ 2) → ∃ g, s.Root u g
```

## NoSlip.Form.Spectrum.root_sum

Weighted squared coefficients sum to the squared norm of the square root.

[PDEControl.Domain.A.SquareRoot](PDEControl/Domain/A/SquareRoot.lean#L25) · theorem

```lean
@NoSlip.Form.Spectrum.root_sum : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D)
  {u g : NoSlip.NS.State D}, s.Root u g → HasSum (fun i => s.rate i * Inner.inner ℝ (s.basis i) u ^ 2) (‖g‖ ^ 2)
```

## NoSlip.Form.Spectrum.root_to_energy

Recover an energy space representative from the square root graph.

[PDEControl.Domain.A.SquareRoot](PDEControl/Domain/A/SquareRoot.lean#L50) · theorem

```lean
@NoSlip.Form.Spectrum.root_to_energy : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D)
  [inst : NeZero d] (hd : NoSlip.NS.Regular D) {u g : NoSlip.NS.State D},
  s.Root u g → ∃ x, (NoSlip.Form.inclusion hd) x = u
```

## NoSlip.Form.Spectrum.root_unique

The square root graph is single valued.

[PDEControl.Domain.A.SquareRoot](PDEControl/Domain/A/SquareRoot.lean#L22) · theorem

```lean
@NoSlip.Form.Spectrum.root_unique : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (s : NoSlip.Form.Spectrum D)
  {u g h : NoSlip.NS.State D}, s.Root u g → s.Root u h → g = h
```

## NoSlip.Form.Stokes

Solenoidal variational Stokes graph with zero boundary data.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L15) · def

```lean
@NoSlip.Form.Stokes : {d : ℕ} → {D : Set (NoSlip.NS.Space d)} → NoSlip.NS.State D → NoSlip.NS.State D → Prop
```

## NoSlip.Form.Stokes.dissipation

Pairing the Stokes output with the velocity gives its Dirichlet energy.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L59) · theorem

```lean
@NoSlip.Form.Stokes.dissipation : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  NoSlip.NS.Regular D →
    ∀ {u f : NoSlip.NS.State D},
      NoSlip.Form.Stokes u f →
        ∀ {q : NoSlip.NS.Grad D}, NoSlip.NS.Dirichlet (↑u) q → Inner.inner ℝ f u = NoSlip.NS.diss q
```

## NoSlip.Form.Stokes.of_inverse

Applying the inverse gives a solution of the Stokes graph.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L39) · theorem

```lean
@NoSlip.Form.Stokes.of_inverse : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D)
  (f : NoSlip.NS.State D), NoSlip.Form.Stokes ((NoSlip.Form.inverse hd) f) f
```

## NoSlip.Form.Stokes.single

The Stokes graph is single valued.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L55) · theorem

```lean
@NoSlip.Form.Stokes.single : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [NeZero d],
  NoSlip.NS.Regular D → ∀ {u f g : NoSlip.NS.State D}, NoSlip.Form.Stokes u f → NoSlip.Form.Stokes u g → f = g
```

## NoSlip.Form.average_gap

Bound the L² smoothing error by the outer radius for tests of dissipation at most one.

[PDEControl.Domain.A.UniformApprox](PDEControl/Domain/A/UniformApprox.lean#L50) · theorem

```lean
@NoSlip.Form.average_gap : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (hd : NoSlip.NS.Regular D) (n : ℕ)
  (a : NoSlip.NS.Test D),
  NoSlip.NS.diss a.gradient ≤ 1 → Dist.dist (NoSlip.Form.averageField hd n a) a.value ≤ (NoSlip.Push.kernel d n).rOut
```

## NoSlip.Form.compact_inclusion

Compactness of the Dirichlet solenoidal energy space embedding into L².

[PDEControl.Domain.A.Rellich](PDEControl/Domain/A/Rellich.lean#L34) · theorem

```lean
@NoSlip.Form.compact_inclusion : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D),
  IsCompactOperator ⇑(NoSlip.Form.inclusion hd)
```

## NoSlip.Form.continuous_diss

The energy depends continuously on the gradient columns.

[PDEControl.Domain.A.Poincare](PDEControl/Domain/A/Poincare.lean#L32) · theorem

```lean
@NoSlip.Form.continuous_diss : ∀ {d : ℕ} (D : Set (NoSlip.NS.Space d)), Continuous NoSlip.NS.diss
```

## NoSlip.Form.energy_complete

The gradient norm makes the energy space complete.

[PDEControl.Domain.A.EnergyComplete](PDEControl/Domain/A/EnergyComplete.lean#L31) · theorem

```lean
@NoSlip.Form.energy_complete : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [NeZero d],
  NoSlip.NS.Regular D → CompleteSpace (NoSlip.Form.Energy D)
```

## NoSlip.Form.eq_of_coeff

Uniqueness of vectors from their Hilbert coordinates.

[PDEControl.Domain.A.Coordinates](PDEControl/Domain/A/Coordinates.lean#L15) · theorem

```lean
@NoSlip.Form.eq_of_coeff : ∀ {E ι : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  (b : HilbertBasis ι ℝ E) {x y : E}, (∀ (i : ι), Inner.inner ℝ (b i) x = Inner.inner ℝ (b i) y) → x = y
```

## NoSlip.Form.gradients_closed

Closedness of the solenoidal Dirichlet gradient subspace.

[PDEControl.Domain.A.EnergyComplete](PDEControl/Domain/A/EnergyComplete.lean#L18) · theorem

```lean
@NoSlip.Form.gradients_closed : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [NeZero d],
  NoSlip.NS.Regular D → IsClosed ↑(NoSlip.Form.gradients D)
```

## NoSlip.Form.inclusion

Continuous embedding from the energy space to solenoidal L².

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L75) · def

```lean
@NoSlip.Form.inclusion : {d : ℕ} →
  {D : Set (NoSlip.NS.Space d)} → [NeZero d] → NoSlip.NS.Regular D → NoSlip.Form.Energy D →L[ℝ] NoSlip.NS.State D
```

## NoSlip.Form.inclusion_dense

The energy space has dense image in the state space.

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L98) · theorem

```lean
@NoSlip.Form.inclusion_dense : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D),
  DenseRange ⇑(NoSlip.Form.inclusion hd)
```

## NoSlip.Form.inclusion_graph

The embedded field retains its weak gradient.

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L78) · theorem

```lean
@NoSlip.Form.inclusion_graph : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D)
  (x : NoSlip.Form.Energy D), NoSlip.NS.Dirichlet (↑((NoSlip.Form.inclusion hd) x)) (NoSlip.Form.deriv x)
```

## NoSlip.Form.inclusion_injective

The energy space embedding is injective.

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L84) · theorem

```lean
@NoSlip.Form.inclusion_injective : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D),
  Function.Injective ⇑(NoSlip.Form.inclusion hd)
```

## NoSlip.Form.inclusion_range

The range consists exactly of finite energy states.

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L90) · theorem

```lean
@NoSlip.Form.inclusion_range : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D),
  Set.range ⇑(NoSlip.Form.inclusion hd) = {v | ∃ e, NoSlip.NS.V D v e}
```

## NoSlip.Form.inverse

Bounded inverse of the variational Stokes operator on the velocity space.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L21) · def

```lean
@NoSlip.Form.inverse : {d : ℕ} →
  {D : Set (NoSlip.NS.Space d)} → [NeZero d] → NoSlip.NS.Regular D → NoSlip.NS.State D →L[ℝ] NoSlip.NS.State D
```

## NoSlip.Form.inverse_compact

The variational inverse is compact.

[PDEControl.Domain.A.StokesForm](PDEControl/Domain/A/StokesForm.lean#L28) · theorem

```lean
@NoSlip.Form.inverse_compact : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D),
  IsCompactOperator ⇑(NoSlip.Form.inverse hd)
```

## NoSlip.Form.inverse_injective

The inverse is injective.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L36) · theorem

```lean
@NoSlip.Form.inverse_injective : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D),
  Function.Injective ⇑(NoSlip.Form.inverse hd)
```

## NoSlip.Form.inverse_nonneg

The inverse is nonnegative.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L32) · theorem

```lean
@NoSlip.Form.inverse_nonneg : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D)
  (f : NoSlip.NS.State D), 0 ≤ Inner.inner ℝ ((NoSlip.Form.inverse hd) f) f
```

## NoSlip.Form.inverse_pair

Factorization of the inverse pairing through energy solutions.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L24) · theorem

```lean
@NoSlip.Form.inverse_pair : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D)
  (f g : NoSlip.NS.State D),
  Inner.inner ℝ f ((NoSlip.Form.inverse hd) g) = Inner.inner ℝ ((NoSlip.Form.solve hd) f) ((NoSlip.Form.solve hd) g)
```

## NoSlip.Form.inverse_symmetric

The inverse is symmetric.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L27) · theorem

```lean
@NoSlip.Form.inverse_symmetric : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D),
  (↑(NoSlip.Form.inverse hd)).IsSymmetric
```

## NoSlip.Form.mean_gap

Bound the integrated squared smoothing error by radius squared times dissipation.

[PDEControl.Domain.A.UniformApprox](PDEControl/Domain/A/UniformApprox.lean#L33) · theorem

```lean
@NoSlip.Form.mean_gap : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  NoSlip.NS.Regular D →
    ∀ (n : ℕ) (a : NoSlip.NS.Test D),
      ∫ (x : NoSlip.NS.Space d) in D, ‖NoSlip.Form.average n a x - a.field x‖ ^ 2 ≤
        (NoSlip.Push.kernel d n).rOut ^ 2 * NoSlip.NS.diss a.gradient
```

## NoSlip.Form.multiplier

Continuous linear map associated to a bounded diagonal symbol.

[PDEControl.Domain.A.SpectralMultiplier](PDEControl/Domain/A/SpectralMultiplier.lean#L52) · def

```lean
@NoSlip.Form.multiplier : {ι H G : Type} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] →
      [inst_2 : NormedAddCommGroup G] →
        [inst_3 : InnerProductSpace ℝ G] →
          HilbertBasis ι ℝ H → HilbertBasis ι ℝ G → {a : ι → ℝ} → {M : ℝ} → 0 ≤ M → (∀ (i : ι), |a i| ≤ M) → H →L[ℝ] G
```

## NoSlip.Form.multiplier_coeff

Exact action of a diagonal multiplier on coordinates.

[PDEControl.Domain.A.SpectralMultiplier](PDEControl/Domain/A/SpectralMultiplier.lean#L55) · theorem

```lean
@NoSlip.Form.multiplier_coeff : ∀ {ι H G : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  [inst_2 : NormedAddCommGroup G] [inst_3 : InnerProductSpace ℝ G] (b : HilbertBasis ι ℝ H) (c : HilbertBasis ι ℝ G)
  {a : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ (i : ι), |a i| ≤ M) (x : H) (i : ι),
  Inner.inner ℝ (c i) ((NoSlip.Form.multiplier b c hM h) x) = a i * Inner.inner ℝ (b i) x
```

## NoSlip.Form.multiplier_exists

Realization of bounded diagonal multipliers between two Hilbert bases.

[PDEControl.Domain.A.SpectralMultiplier](PDEControl/Domain/A/SpectralMultiplier.lean#L18) · theorem

```lean
@NoSlip.Form.multiplier_exists : ∀ {ι H G : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  [inst_2 : NormedAddCommGroup G] [inst_3 : InnerProductSpace ℝ G] (b : HilbertBasis ι ℝ H) (c : HilbertBasis ι ℝ G)
  {a : ι → ℝ} {M : ℝ},
  (∀ (i : ι), |a i| ≤ M) → ∀ (x : H), ∃ y, ∀ (i : ι), Inner.inner ℝ (c i) y = a i * Inner.inner ℝ (b i) x
```

## NoSlip.Form.multiplier_norm

The multiplier norm on a vector is bounded by the symbol bound times the input norm.

[PDEControl.Domain.A.SpectralMultiplier](PDEControl/Domain/A/SpectralMultiplier.lean#L41) · theorem

```lean
@NoSlip.Form.multiplier_norm : ∀ {ι H G : Type} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  [inst_2 : NormedAddCommGroup G] [inst_3 : InnerProductSpace ℝ G] (b : HilbertBasis ι ℝ H) (c : HilbertBasis ι ℝ G)
  {a : ι → ℝ} {M : ℝ}, 0 ≤ M → ∀ (h : ∀ (i : ι), |a i| ≤ M) (x : H), ‖(NoSlip.Form.multiplierLinear b c h) x‖ ≤ M * ‖x‖
```

## NoSlip.Form.near_test

Approximate an energy unit ball element by a bounded energy test in L².

[PDEControl.Domain.A.Rellich](PDEControl/Domain/A/Rellich.lean#L20) · theorem

```lean
@NoSlip.Form.near_test : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D),
  ∀ x ∈ Metric.ball 0 1,
    ∀ {ε : ℝ}, 0 < ε → ∃ a, NoSlip.NS.diss a.gradient ≤ 1 ∧ Dist.dist a.value ↑((NoSlip.Form.inclusion hd) x) < ε
```

## NoSlip.Form.norm_energy

Squared energy space norm equals gradient energy.

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L32) · theorem

```lean
@NoSlip.Form.norm_energy : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (x : NoSlip.Form.Energy D),
  ‖x‖ ^ 2 = NoSlip.NS.diss (NoSlip.Form.deriv x)
```

## NoSlip.Form.parseval

Sum of squared real coordinates equals the squared norm.

[PDEControl.Domain.A.Coordinates](PDEControl/Domain/A/Coordinates.lean#L20) · theorem

```lean
@NoSlip.Form.parseval : ∀ {E ι : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  (b : HilbertBasis ι ℝ E) (x : E), HasSum (fun i => Inner.inner ℝ (b i) x ^ 2) (‖x‖ ^ 2)
```

## NoSlip.Form.poincare

Poincaré inequality for solenoidal Dirichlet fields on regular bounded domains.

[PDEControl.Domain.A.Poincare](PDEControl/Domain/A/Poincare.lean#L35) · theorem

```lean
@NoSlip.Form.poincare : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [NeZero d],
  NoSlip.NS.Regular D →
    ∃ K,
      0 < K ∧
        ∀ (v : NoSlip.NS.State D) (q : NoSlip.NS.Grad D),
          NoSlip.NS.Dirichlet (↑v) q → ‖v‖ ^ 2 ≤ K ^ 2 * NoSlip.NS.diss q
```

## NoSlip.Form.primitive_bound

Bounded reconstruction in the state norm.

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L66) · theorem

```lean
@NoSlip.Form.primitive_bound : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [NeZero d],
  NoSlip.NS.Regular D → ∃ K, 0 < K ∧ ∀ (x : NoSlip.Form.Energy D), ‖NoSlip.Form.primitive x‖ ≤ K * ‖x‖
```

## NoSlip.Form.primitive_graph

The reconstructed velocity has the prescribed Dirichlet gradient.

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L37) · theorem

```lean
@NoSlip.Form.primitive_graph : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (x : NoSlip.Form.Energy D),
  NoSlip.NS.Dirichlet (↑(NoSlip.Form.primitive x)) (NoSlip.Form.deriv x)
```

## NoSlip.Form.primitive_unique

A gradient determines its Dirichlet velocity uniquely.

[PDEControl.Domain.A.EnergySpace](PDEControl/Domain/A/EnergySpace.lean#L48) · theorem

```lean
@NoSlip.Form.primitive_unique : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [NeZero d],
  NoSlip.NS.Regular D →
    ∀ {v w : NoSlip.NS.State D} {q : NoSlip.NS.Grad D}, NoSlip.NS.Dirichlet (↑v) q → NoSlip.NS.Dirichlet (↑w) q → v = w
```

## NoSlip.Form.realize

Realize any square summable family as Hilbert coordinates.

[PDEControl.Domain.A.Coordinates](PDEControl/Domain/A/Coordinates.lean#L25) · theorem

```lean
@NoSlip.Form.realize : ∀ {E ι : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  (b : HilbertBasis ι ℝ E) {a : ι → ℝ}, (Summable fun i => a i ^ 2) → ∃ x, ∀ (i : ι), Inner.inner ℝ (b i) x = a i
```

## NoSlip.Form.shift_bound

Bound the integrated translation error by the weighted kernel radius squared and dissipation.

[PDEControl.Domain.A.UniformApprox](PDEControl/Domain/A/UniformApprox.lean#L15) · theorem

```lean
@NoSlip.Form.shift_bound : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  NoSlip.NS.Regular D →
    ∀ (n : ℕ) (a : NoSlip.NS.Test D) {y : NoSlip.NS.Space d},
      y ∈ NoSlip.Form.shifts d n →
        ∫ (x : NoSlip.NS.Space d) in D, NoSlip.Form.discrepancy n a x y ≤
          NoSlip.Push.bump d n y * ((NoSlip.Push.kernel d n).rOut ^ 2 * NoSlip.NS.diss a.gradient)
```

## NoSlip.Form.solve

The solution operator is the adjoint of the energy embedding.

[PDEControl.Domain.A.EnergyComplete](PDEControl/Domain/A/EnergyComplete.lean#L34) · def

```lean
@NoSlip.Form.solve : {d : ℕ} →
  {D : Set (NoSlip.NS.Space d)} → [NeZero d] → NoSlip.NS.Regular D → NoSlip.NS.State D →L[ℝ] NoSlip.Form.Energy D
```

## NoSlip.Form.solve_injective

The solution operator has trivial kernel.

[PDEControl.Domain.A.EnergyComplete](PDEControl/Domain/A/EnergyComplete.lean#L49) · theorem

```lean
@NoSlip.Form.solve_injective : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D),
  Function.Injective ⇑(NoSlip.Form.solve hd)
```

## NoSlip.Form.solve_test

Variational identity of the energy solution.

[PDEControl.Domain.A.EnergyComplete](PDEControl/Domain/A/EnergyComplete.lean#L38) · theorem

```lean
@NoSlip.Form.solve_test : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D)
  (f : NoSlip.NS.State D) (x : NoSlip.Form.Energy D),
  Inner.inner ℝ ((NoSlip.Form.solve hd) f) x = Inner.inner ℝ f ((NoSlip.Form.inclusion hd) x)
```

## NoSlip.Form.solve_unique

Uniqueness of the variational solution in the energy space.

[PDEControl.Domain.A.EnergyComplete](PDEControl/Domain/A/EnergyComplete.lean#L43) · theorem

```lean
@NoSlip.Form.solve_unique : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D)
  (f : NoSlip.NS.State D) (w : NoSlip.Form.Energy D),
  (∀ (x : NoSlip.Form.Energy D), Inner.inner ℝ w x = Inner.inner ℝ f ((NoSlip.Form.inclusion hd) x)) →
    w = (NoSlip.Form.solve hd) f
```

## NoSlip.Form.spectrum_exists

Existence of the Stokes spectrum on a regular bounded domain.

[PDEControl.Domain.A.StokesForm](PDEControl/Domain/A/StokesForm.lean#L37) · theorem

```lean
@NoSlip.Form.spectrum_exists : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [NeZero d],
  NoSlip.NS.Regular D → Nonempty (NoSlip.Form.Spectrum D)
```

## NoSlip.Form.stokes_iff

Exact characterization of the Stokes graph by the inverse.

[PDEControl.Domain.A.StokesInverse](PDEControl/Domain/A/StokesInverse.lean#L46) · theorem

```lean
@NoSlip.Form.stokes_iff : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} [inst : NeZero d] (hd : NoSlip.NS.Regular D)
  (u f : NoSlip.NS.State D), NoSlip.Form.Stokes u f ↔ (NoSlip.Form.inverse hd) f = u
```

## NoSlip.Form.test_poincare

Poincaré bound for compactly supported solenoidal tests by a translation beyond the diameter.

[PDEControl.Domain.A.Poincare](PDEControl/Domain/A/Poincare.lean#L24) · theorem

```lean
@NoSlip.Form.test_poincare : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  NoSlip.NS.Regular D →
    ∀ (a : NoSlip.NS.Test D) {h : NoSlip.NS.Space d},
      Metric.diam D < ‖h‖ → ‖a.value‖ ^ 2 ≤ ‖h‖ ^ 2 * NoSlip.NS.diss a.gradient
```

## NoSlip.Form.translation_energy

Bound the squared translation error by displacement squared times Dirichlet energy.

[PDEControl.Domain.A.TranslationEnergy](PDEControl/Domain/A/TranslationEnergy.lean#L40) · theorem

```lean
@NoSlip.Form.translation_energy : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  NoSlip.NS.Regular D →
    ∀ (a : NoSlip.NS.Test D) (h : NoSlip.NS.Space d),
      ∫ (x : NoSlip.NS.Space d) in D, ‖a.field (x + h) - a.field x‖ ^ 2 ≤ ‖h‖ ^ 2 * NoSlip.NS.diss a.gradient
```

## NoSlip.Kinematic.ScalarH1

Absolutely continuous function with square integrable derivative on the unit interval.

[PDEControl.Domain.D.ModeDensity](PDEControl/Domain/D/ModeDensity.lean#L44) · def

```lean
@NoSlip.Kinematic.ScalarH1 : (ℝ → ℝ) → Prop
```

## NoSlip.Kinematic.modeEnergy

Integrated derivative energy plus frequency weighted state energy.

[PDEControl.Domain.D.ModeDensity](PDEControl/Domain/D/ModeDensity.lean#L41) · def

```lean
@NoSlip.Kinematic.modeEnergy : ℝ → (ℝ → ℝ) → ℝ
```

## NoSlip.Kinematic.spectralEnergy_tsum

Decompose total spectral energy into mode energies.

[PDEControl.Domain.D.Tonelli](PDEControl/Domain/D/Tonelli.lean#L106) · theorem

```lean
@NoSlip.Kinematic.spectralEnergy_tsum : ∀ (k : ℕ → ℝ) (f : ℕ → ℝ → ℝ),
  (∀ (j : ℕ), NoSlip.Kinematic.ScalarH1 (f j)) →
    NoSlip.Kinematic.spectralEnergy k f = ∑' (j : ℕ), ENNReal.ofReal (NoSlip.Kinematic.modeEnergy (k j) (f j))
```

## NoSlip.Kinematic.spectral_modes_summable_ae

Finite total energy yields simultaneous summability of the two component energies almost everywhere.

[PDEControl.Domain.D.Tonelli](PDEControl/Domain/D/Tonelli.lean#L205) · theorem

```lean
@NoSlip.Kinematic.spectral_modes_summable_ae : ∀ (k : ℕ → ℝ) (f : ℕ → ℝ → ℝ),
  (∀ (j : ℕ), NoSlip.Kinematic.ScalarH1 (f j)) →
    NoSlip.Kinematic.spectralEnergy k f ≠ ⊤ →
      ∀ᵐ (t : ℝ) ∂NoSlip.Kinematic.timeMeasure,
        (Summable fun j => deriv (f j) t ^ 2) ∧ Summable fun j => k j ^ 2 * f j t ^ 2
```

## NoSlip.Modes.countable_of_finite_sublevels

A real rate function with finite sublevel sets has countable domain.

[PDEControl.Domain.A.StokesBasis](PDEControl/Domain/A/StokesBasis.lean#L34) · theorem

```lean
@NoSlip.Modes.countable_of_finite_sublevels : ∀ {ι : Type u_1} {rates : ι → ℝ},
  (∀ (R : ℝ), {i | rates i ≤ R}.Finite) → Countable ι
```

## NoSlip.Modes.eigen_separation

Separation estimate for images of distinct orthonormal eigenvectors.

[PDEControl.Domain.A.SpectralPacking](PDEControl/Domain/A/SpectralPacking.lean#L34) · theorem

```lean
@NoSlip.Modes.eigen_separation : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {ι : Type u_2} {b : ι → E} {T : E →L[ℝ] E} {μ : ι → ℝ},
  Orthonormal ℝ b → (∀ (i : ι), T (b i) = μ i • b i) → ∀ {i j : ι}, i ≠ j → μ i ≤ Dist.dist (T (b i)) (T (b j))
```

## NoSlip.Modes.eigenfamily

A compact injective symmetric operator admits an orthonormal eigenbasis.

[PDEControl.Domain.A.Eigenfamily](PDEControl/Domain/A/Eigenfamily.lean#L35) · theorem

```lean
@NoSlip.Modes.eigenfamily : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [CompleteSpace E] {T : E →L[ℝ] E},
  IsCompactOperator ⇑T → Function.Injective ⇑T → (↑T).IsSymmetric → ∃ ι b μ, ∀ (i : ι), T (b i) = μ i • b i
```

## NoSlip.Modes.finite_block

Every eigenspace of a compact injective operator is finite dimensional.

[PDEControl.Domain.A.Eigenfamily](PDEControl/Domain/A/Eigenfamily.lean#L27) · theorem

```lean
@NoSlip.Modes.finite_block : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [CompleteSpace E] {T : E →L[ℝ] E},
  IsCompactOperator ⇑T → Function.Injective ⇑T → ∀ (μ : ℝ), FiniteDimensional ℝ ↥(Module.End.eigenspace (↑T) μ)
```

## NoSlip.Modes.finite_large

Only finitely many orthonormal eigenvectors have eigenvalue above a fixed positive threshold.

[PDEControl.Domain.A.SpectralPacking](PDEControl/Domain/A/SpectralPacking.lean#L44) · theorem

```lean
@NoSlip.Modes.finite_large : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {ι : Type u_2} {b : ι → E} {T : E →L[ℝ] E} {μ : ι → ℝ},
  IsCompactOperator ⇑T → Orthonormal ℝ b → (∀ (i : ι), T (b i) = μ i • b i) → ∀ {r : ℝ}, 0 < r → {i | r ≤ μ i}.Finite
```

## NoSlip.Modes.finite_reciprocal

Positive reciprocal eigenvalues have finite sublevel sets.

[PDEControl.Domain.A.StokesBasis](PDEControl/Domain/A/StokesBasis.lean#L25) · theorem

```lean
@NoSlip.Modes.finite_reciprocal : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {T : E →L[ℝ] E} {ι : Type u_2} {b : ι → E} {μ : ι → ℝ},
  IsCompactOperator ⇑T →
    Orthonormal ℝ b → (∀ (i : ι), T (b i) = μ i • b i) → (∀ (i : ι), 0 < μ i) → ∀ (R : ℝ), {i | (μ i)⁻¹ ≤ R}.Finite
```

## NoSlip.Modes.finite_separated

A uniformly separated family in a totally bounded set is finite.

[PDEControl.Domain.A.SpectralPacking](PDEControl/Domain/A/SpectralPacking.lean#L18) · theorem

```lean
@NoSlip.Modes.finite_separated : ∀ {X : Type u_1} {J : Type u_2} [inst : PseudoMetricSpace X] {s : Set X},
  TotallyBounded s →
    ∀ {f : J → X}, (∀ (j : J), f j ∈ s) → ∀ {r : ℝ}, 0 < r → (∀ (i j : J), i ≠ j → r ≤ Dist.dist (f i) (f j)) → Finite J
```

## NoSlip.Modes.kernel_eigen

The zero eigenspace of an injective operator is trivial.

[PDEControl.Domain.A.Eigenfamily](PDEControl/Domain/A/Eigenfamily.lean#L19) · theorem

```lean
@NoSlip.Modes.kernel_eigen : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {T : E →L[ℝ] E}, Function.Injective ⇑T → Module.End.eigenspace (↑T) 0 = ⊥
```

## NoSlip.Modes.orthonormal_positive

Positivity of eigenvalues of an injective nonnegative operator on an orthonormal family.

[PDEControl.Domain.A.StokesBasis](PDEControl/Domain/A/StokesBasis.lean#L18) · theorem

```lean
@NoSlip.Modes.orthonormal_positive : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {T : E →L[ℝ] E} {ι : Type u_2} {b : ι → E} {μ : ι → ℝ},
  Function.Injective ⇑T →
    (∀ (x : E), 0 ≤ Inner.inner ℝ (T x) x) → Orthonormal ℝ b → (∀ (i : ι), T (b i) = μ i • b i) → ∀ (i : ι), 0 < μ i
```

## NoSlip.NS.Dirichlet

Weak derivative of the zero extension tested across the boundary.

[PDEControl.Domain.NS.Dirichlet](PDEControl/Domain/NS/Dirichlet.lean#L19) · def

```lean
@NoSlip.NS.Dirichlet : {d : ℕ} → {D : Set (NoSlip.NS.Space d)} → ↥(NoSlip.NS.Field D) → NoSlip.NS.Grad D → Prop
```

## NoSlip.NS.Dirichlet.sobolev

The zero extension graph implies the interior graph.

[PDEControl.Domain.NS.Dirichlet](PDEControl/Domain/NS/Dirichlet.lean#L23) · theorem

```lean
@NoSlip.NS.Dirichlet.sobolev : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v : ↥(NoSlip.NS.Field D)}
  {q : NoSlip.NS.Grad D}, NoSlip.NS.Dirichlet v q → NoSlip.NS.Sobolev v q
```

## NoSlip.NS.Dirichlet.unique

Uniqueness of the zero extension gradient.

[PDEControl.Domain.NS.GraphUnique](PDEControl/Domain/NS/GraphUnique.lean#L47) · theorem

```lean
@NoSlip.NS.Dirichlet.unique : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v : ↥(NoSlip.NS.Field D)}
  {q r : NoSlip.NS.Grad D}, NoSlip.NS.Dirichlet v q → IsOpen D → NoSlip.NS.Dirichlet v r → q = r
```

## NoSlip.NS.Field

Square integrable vector fields on a region.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L21) · def

```lean
@NoSlip.NS.Field : {d : ℕ} →
  (D : Set (NoSlip.NS.Space d)) →
    AddSubgroup (NoSlip.NS.Space d →ₘ[MeasureTheory.MeasureSpace.volume.restrict D] NoSlip.NS.Space d)
```

## NoSlip.NS.Grad

Columns of a square integrable Jacobian.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L22) · def

```lean
@NoSlip.NS.Grad : {d : ℕ} → Set (NoSlip.NS.Space d) → Type
```

## NoSlip.NS.Regular

Bounded connected open region with smooth local defining functions and nonvanishing boundary gradients.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L42) · structure

```lean
@NoSlip.NS.Regular : {d : ℕ} → Set (NoSlip.NS.Space d) → Prop
```

## NoSlip.NS.ScalarTest

Ambient smooth compactly supported scalar function.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L32) · def

```lean
@NoSlip.NS.ScalarTest : {d : ℕ} → (NoSlip.NS.Space d → ℝ) → Prop
```

## NoSlip.NS.Sobolev

Free boundary vector Sobolev graph using interior tests.

[PDEControl.Domain.NS.Dirichlet](PDEControl/Domain/NS/Dirichlet.lean#L21) · def

```lean
@NoSlip.NS.Sobolev : {d : ℕ} → {D : Set (NoSlip.NS.Space d)} → ↥(NoSlip.NS.Field D) → NoSlip.NS.Grad D → Prop
```

## NoSlip.NS.Sobolev.advect_classical

For a smooth representative the weak advection formula gives every directional derivative on one full measure set.

[PDEControl.Domain.NS.ClassicalSlice](PDEControl/Domain/NS/ClassicalSlice.lean#L83) · theorem

```lean
@NoSlip.NS.Sobolev.advect_classical : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)}
  {f : NoSlip.NS.Space d → NoSlip.NS.Space d} {v : ↥(NoSlip.NS.Field D)} {q : NoSlip.NS.Grad D},
  NoSlip.NS.Sobolev v q →
    IsOpen D →
      ContDiffOn ℝ (↑⊤) f D →
        (fun x => ↑↑v x) =ᵐ[MeasureTheory.MeasureSpace.volume.restrict D] f →
          ∀ᵐ (x : NoSlip.NS.Space d) ∂MeasureTheory.MeasureSpace.volume.restrict D,
            ∀ (w : NoSlip.NS.Space d), NoSlip.NS.advect w q x = (fderiv ℝ f x) w
```

## NoSlip.NS.Sobolev.classical

Weak gradient columns agree almost everywhere with the derivatives of a smooth representative.

[PDEControl.Domain.NS.ClassicalSlice](PDEControl/Domain/NS/ClassicalSlice.lean#L51) · theorem

```lean
@NoSlip.NS.Sobolev.classical : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {f : NoSlip.NS.Space d → NoSlip.NS.Space d}
  {v : ↥(NoSlip.NS.Field D)} {q : NoSlip.NS.Grad D},
  NoSlip.NS.Sobolev v q →
    IsOpen D →
      ContDiffOn ℝ (↑⊤) f D →
        (fun x => ↑↑v x) =ᵐ[MeasureTheory.MeasureSpace.volume.restrict D] f →
          ∀ (i : Fin d),
            (fun x => ↑↑(q i) x) =ᵐ[MeasureTheory.MeasureSpace.volume.restrict D] fun x =>
              (fderiv ℝ f x) (NoSlip.NS.axis i)
```

## NoSlip.NS.Sobolev.congr_value

Equal velocity data on an open region have identical weak gradients.

[PDEControl.Domain.NS.GraphUnique](PDEControl/Domain/NS/GraphUnique.lean#L44) · theorem

```lean
@NoSlip.NS.Sobolev.congr_value : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v u : ↥(NoSlip.NS.Field D)}
  {q r : NoSlip.NS.Grad D}, NoSlip.NS.Sobolev v q → IsOpen D → NoSlip.NS.Sobolev u r → v = u → q = r
```

## NoSlip.NS.Sobolev.of_zero

The derivative of the zero field is zero.

[PDEControl.Domain.NS.GraphUnique](PDEControl/Domain/NS/GraphUnique.lean#L28) · theorem

```lean
@NoSlip.NS.Sobolev.of_zero : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {q : NoSlip.NS.Grad D},
  IsOpen D → NoSlip.NS.Sobolev 0 q → q = 0
```

## NoSlip.NS.Sobolev.unique

Weak Jacobians on open sets are unique.

[PDEControl.Domain.NS.GraphUnique](PDEControl/Domain/NS/GraphUnique.lean#L39) · theorem

```lean
@NoSlip.NS.Sobolev.unique : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v : ↥(NoSlip.NS.Field D)} {q r : NoSlip.NS.Grad D},
  NoSlip.NS.Sobolev v q → IsOpen D → NoSlip.NS.Sobolev v r → q = r
```

## NoSlip.NS.Space

Euclidean space in dimension d.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L19) · def

```lean
@NoSlip.NS.Space : ℕ → Type
```

## NoSlip.NS.State

Incompressible L² state with weak zero normal trace.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L59) · def

```lean
@NoSlip.NS.State : {d : ℕ} → Set (NoSlip.NS.Space d) → Type
```

## NoSlip.NS.StrongOn.gradient_match

Strong trajectories with a common endpoint velocity have matching gradients at the join.

[PDEControl.Domain.NS.GraphUnique](PDEControl/Domain/NS/GraphUnique.lean#L56) · theorem

```lean
@NoSlip.NS.StrongOn.gradient_match : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {u v : NoSlip.NS.Path D} {a b c : ℝ},
  NoSlip.NS.StrongOn u a b → NoSlip.NS.StrongOn v b c → IsOpen D → a ≤ b → b ≤ c → u.v b = v.v b → u.dx b = v.dx b
```

## NoSlip.NS.Test

Smooth solenoidal vector field supported compactly inside the region.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L34) · structure

```lean
@NoSlip.NS.Test : {d : ℕ} → Set (NoSlip.NS.Space d) → Type
```

## NoSlip.NS.WeakJacobian

Distributional Jacobian with a specified test class.

[PDEControl.Domain.NS.Dirichlet](PDEControl/Domain/NS/Dirichlet.lean#L15) · def

```lean
@NoSlip.NS.WeakJacobian : {d : ℕ} →
  {D : Set (NoSlip.NS.Space d)} → ↥(NoSlip.NS.Field D) → NoSlip.NS.Grad D → ((NoSlip.NS.Space d → ℝ) → Prop) → Prop
```

## NoSlip.NS.WeakJacobian.add

Addition preserves the weak Jacobian relation.

[PDEControl.Domain.NS.GraphClosed](PDEControl/Domain/NS/GraphClosed.lean#L88) · theorem

```lean
@NoSlip.NS.WeakJacobian.add : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v u : ↥(NoSlip.NS.Field D)}
  {q r : NoSlip.NS.Grad D} {T : (NoSlip.NS.Space d → ℝ) → Prop},
  NoSlip.NS.WeakJacobian v q T → NoSlip.NS.WeakJacobian u r T → NoSlip.NS.WeakJacobian (v + u) (q + r) T
```

## NoSlip.NS.WeakJacobian.limit

Strong limits of fields and their weak gradients preserve the graph.

[PDEControl.Domain.NS.GraphClosed](PDEControl/Domain/NS/GraphClosed.lean#L74) · theorem

```lean
@NoSlip.NS.WeakJacobian.limit : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v : ↥(NoSlip.NS.Field D)}
  {q : NoSlip.NS.Grad D} {T : (NoSlip.NS.Space d → ℝ) → Prop} {α : Type u_1} {l : Filter α} [l.NeBot]
  {a : α → ↥(NoSlip.NS.Field D)} {b : α → NoSlip.NS.Grad D},
  Filter.Tendsto a l (nhds v) →
    Filter.Tendsto b l (nhds q) → (∀ᶠ (j : α) in l, NoSlip.NS.WeakJacobian (a j) (b j) T) → NoSlip.NS.WeakJacobian v q T
```

## NoSlip.NS.WeakJacobian.smul

Scalar multiplication preserves the weak Jacobian relation.

[PDEControl.Domain.NS.GraphClosed](PDEControl/Domain/NS/GraphClosed.lean#L95) · theorem

```lean
@NoSlip.NS.WeakJacobian.smul : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v : ↥(NoSlip.NS.Field D)} {q : NoSlip.NS.Grad D}
  {T : (NoSlip.NS.Space d → ℝ) → Prop},
  NoSlip.NS.WeakJacobian v q T → ∀ (c : ℝ), NoSlip.NS.WeakJacobian (c • v) (c • q) T
```

## NoSlip.NS.WeakJacobian.sub

Subtraction preserves the weak Jacobian relation.

[PDEControl.Domain.NS.GraphClosed](PDEControl/Domain/NS/GraphClosed.lean#L102) · theorem

```lean
@NoSlip.NS.WeakJacobian.sub : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v u : ↥(NoSlip.NS.Field D)}
  {q r : NoSlip.NS.Grad D} {T : (NoSlip.NS.Space d → ℝ) → Prop},
  NoSlip.NS.WeakJacobian v q T → NoSlip.NS.WeakJacobian u r T → NoSlip.NS.WeakJacobian (v - u) (q - r) T
```

## NoSlip.NS.classical_ibp

Integrate a smooth field by parts against a compactly supported test.

[PDEControl.Domain.NS.ClassicalSlice](PDEControl/Domain/NS/ClassicalSlice.lean#L28) · theorem

```lean
@NoSlip.NS.classical_ibp : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {f : NoSlip.NS.Space d → NoSlip.NS.Space d}
  {φ : NoSlip.NS.Space d → ℝ},
  IsOpen D →
    ContDiffOn ℝ (↑⊤) f D →
      NoSlip.NS.ScalarTest φ →
        tsupport φ ⊆ D →
          ∀ (i : Fin d),
            ∫ (x : NoSlip.NS.Space d) in D, (fderiv ℝ φ x) (NoSlip.NS.axis i) • f x =
              -∫ (x : NoSlip.NS.Space d) in D, φ x • (fderiv ℝ f x) (NoSlip.NS.axis i)
```

## NoSlip.NS.classical_solenoidal

A smooth representative of a solenoidal state has pointwise zero divergence in the open region.

[PDEControl.Domain.NS.ClassicalDivergence](PDEControl/Domain/NS/ClassicalDivergence.lean#L55) · theorem

```lean
@NoSlip.NS.classical_solenoidal : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {f : NoSlip.NS.Space d → NoSlip.NS.Space d}
  {v : ↥(NoSlip.NS.Field D)},
  IsOpen D →
    ContDiffOn ℝ (↑⊤) f D →
      v ∈ NoSlip.NS.sol D →
        (fun x => ↑↑v x) =ᵐ[MeasureTheory.MeasureSpace.volume.restrict D] f → ∀ x ∈ D, NoSlip.NS.divergence f x = 0
```

## NoSlip.NS.dirichlet_closed

Closedness of the zero extension graph.

[PDEControl.Domain.NS.GraphClosed](PDEControl/Domain/NS/GraphClosed.lean#L84) · theorem

```lean
@NoSlip.NS.dirichlet_closed : ∀ {d : ℕ} (D : Set (NoSlip.NS.Space d)), IsClosed {p | NoSlip.NS.Dirichlet p.1 p.2}
```

## NoSlip.NS.dirichlet_zero

The zero field has zero Dirichlet derivative.

[PDEControl.Domain.NS.Dirichlet](PDEControl/Domain/NS/Dirichlet.lean#L33) · theorem

```lean
@NoSlip.NS.dirichlet_zero : ∀ {d : ℕ} (D : Set (NoSlip.NS.Space d)), NoSlip.NS.Dirichlet 0 0
```

## NoSlip.NS.diss

Sum of squared column norms of the gradient.

[PDEControl.Domain.NS.Dirichlet](PDEControl/Domain/NS/Dirichlet.lean#L26) · def

```lean
@NoSlip.NS.diss : {d : ℕ} → {D : Set (NoSlip.NS.Space d)} → NoSlip.NS.Grad D → ℝ
```

## NoSlip.NS.diss_nonneg

Gradient energy is nonnegative.

[PDEControl.Domain.NS.Dirichlet](PDEControl/Domain/NS/Dirichlet.lean#L28) · theorem

```lean
@NoSlip.NS.diss_nonneg : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (q : NoSlip.NS.Grad D), 0 ≤ NoSlip.NS.diss q
```

## NoSlip.NS.field_zero_of_tests

An L² field annihilating interior tests vanishes on an open region.

[PDEControl.Domain.NS.GraphUnique](PDEControl/Domain/NS/GraphUnique.lean#L17) · theorem

```lean
@NoSlip.NS.field_zero_of_tests : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  IsOpen D →
    ∀ (v : ↥(NoSlip.NS.Field D)),
      (∀ (φ : NoSlip.NS.Space d → ℝ),
          NoSlip.NS.ScalarTest φ → tsupport φ ⊆ D → ∫ (x : NoSlip.NS.Space d) in D, φ x • ↑↑v x = 0) →
        v = 0
```

## NoSlip.NS.jacobian_iff_probe

Characterize a weak Jacobian by L² pairings.

[PDEControl.Domain.NS.GraphClosed](PDEControl/Domain/NS/GraphClosed.lean#L49) · theorem

```lean
@NoSlip.NS.jacobian_iff_probe : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v : ↥(NoSlip.NS.Field D)}
  {q : NoSlip.NS.Grad D} {T : (NoSlip.NS.Space d → ℝ) → Prop},
  NoSlip.NS.WeakJacobian v q T ↔
    ∀ (φ : NoSlip.NS.Space d → ℝ) (hφ : NoSlip.NS.ScalarTest φ),
      T φ →
        ∀ (i : Fin d) (w : NoSlip.NS.Space d),
          Inner.inner ℝ (NoSlip.NS.probe (NoSlip.NS.ScalarTest.partialWeight hφ i) w D) v =
            -Inner.inner ℝ
                (NoSlip.NS.probe
                  (have this := ⟨ContDiff.continuous hφ.left, hφ.right⟩;
                  this)
                  w D)
                (q i)
```

## NoSlip.NS.leray

Orthogonal projection onto the solenoidal space.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L69) · def

```lean
@NoSlip.NS.leray : {d : ℕ} → (D : Set (NoSlip.NS.Space d)) → ↥(NoSlip.NS.Field D) →L[ℝ] NoSlip.NS.State D
```

## NoSlip.NS.leray_grad

The projection annihilates gradient tests.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L80) · theorem

```lean
@NoSlip.NS.leray_grad : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {g : ↥(NoSlip.NS.Field D)},
  g ∈ NoSlip.NS.gradTests D → (NoSlip.NS.leray D) g = 0
```

## NoSlip.NS.leray_inner

Pairing with a solenoidal vector removes the projection.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L77) · theorem

```lean
@NoSlip.NS.leray_inner : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (g : ↥(NoSlip.NS.Field D)) (u : NoSlip.NS.State D),
  Inner.inner ℝ ((NoSlip.NS.leray D) g) u = Inner.inner ℝ g ↑u
```

## NoSlip.NS.leray_onto

The Leray projection is surjective.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L74) · theorem

```lean
@NoSlip.NS.leray_onto : ∀ {d : ℕ} (D : Set (NoSlip.NS.Space d)), Function.Surjective ⇑(NoSlip.NS.leray D)
```

## NoSlip.NS.leray_quotient

Two fields have equal projections exactly when their difference belongs to the closure of the potential span.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L84) · theorem

```lean
@NoSlip.NS.leray_quotient : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (g h : ↥(NoSlip.NS.Field D)),
  (NoSlip.NS.leray D) g = (NoSlip.NS.leray D) h ↔ g - h ∈ (NoSlip.NS.potential D).topologicalClosure
```

## NoSlip.NS.sobolev_closed

Closedness of the free Sobolev graph.

[PDEControl.Domain.NS.GraphClosed](PDEControl/Domain/NS/GraphClosed.lean#L80) · theorem

```lean
@NoSlip.NS.sobolev_closed : ∀ {d : ℕ} (D : Set (NoSlip.NS.Space d)), IsClosed {p | NoSlip.NS.Sobolev p.1 p.2}
```

## NoSlip.NS.sol

Orthogonal complement of the closed potential directions.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L57) · def

```lean
@NoSlip.NS.sol : {d : ℕ} → (D : Set (NoSlip.NS.Space d)) → Submodule ℝ ↥(NoSlip.NS.Field D)
```

## NoSlip.NS.sol_closed

The solenoidal space is closed.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L63) · theorem

```lean
@NoSlip.NS.sol_closed : ∀ {d : ℕ} (D : Set (NoSlip.NS.Space d)), IsClosed ↑(NoSlip.NS.sol D)
```

## NoSlip.NS.weak_jacobian_graph_closed

The graph is closed for any prescribed scalar test class.

[PDEControl.Domain.NS.GraphClosed](PDEControl/Domain/NS/GraphClosed.lean#L61) · theorem

```lean
@NoSlip.NS.weak_jacobian_graph_closed : ∀ {d : ℕ} (D : Set (NoSlip.NS.Space d)) (T : (NoSlip.NS.Space d → ℝ) → Prop),
  IsClosed {p | NoSlip.NS.WeakJacobian p.1 p.2 T}
```

## NoSlip.NS.weak_normal_iff

Characterization of solenoidal fields with weak zero normal trace by ambient gradient tests.

[PDEControl.Domain.NS.WeakNormal](PDEControl/Domain/NS/WeakNormal.lean#L27) · theorem

```lean
@NoSlip.NS.weak_normal_iff : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (v : ↥(NoSlip.NS.Field D)),
  v ∈ NoSlip.NS.sol D ↔
    ∀ (φ : NoSlip.NS.Space d → ℝ),
      NoSlip.NS.ScalarTest φ → ∫ (x : NoSlip.NS.Space d) in D, Inner.inner ℝ (NoSlip.NS.grad φ x) (↑↑v x) = 0
```

## NoSlip.NS.zero_extended_divergence

Distributional incompressibility of the zero extension.

[PDEControl.Domain.NS.Space](PDEControl/Domain/NS/Space.lean#L89) · theorem

```lean
@NoSlip.NS.zero_extended_divergence : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (u : NoSlip.NS.State D)
  {φ : NoSlip.NS.Space d → ℝ},
  NoSlip.NS.ScalarTest φ →
    MeasureTheory.MemLp (NoSlip.NS.grad φ) 2 (MeasureTheory.MeasureSpace.volume.restrict D) →
      ∫ (x : NoSlip.NS.Space d) in D, Inner.inner ℝ (NoSlip.NS.grad φ x) (↑↑↑u x) = 0
```

## NoSlip.Push.extend_back

The zero extension agrees with the original field on its domain.

[PDEControl.Domain.D.ZeroExtension](PDEControl/Domain/D/ZeroExtension.lean#L20) · theorem

```lean
@NoSlip.Push.extend_back : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (hd : IsOpen D) (v : ↥(NoSlip.NS.Field D)),
  MeasureTheory.MemLp.toLp (NoSlip.Push.extendZero v) (MeasureTheory.MemLp.restrict D (NoSlip.Push.extend_mem hd v)) = v
```

## NoSlip.Push.extend_derivative

For Dirichlet data the distributional derivative of the zero extension is the extended gradient.

[PDEControl.Domain.D.ZeroExtension](PDEControl/Domain/D/ZeroExtension.lean#L44) · theorem

```lean
@NoSlip.Push.extend_derivative : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v : ↥(NoSlip.NS.Field D)}
  {q : NoSlip.NS.Grad D},
  IsOpen D →
    NoSlip.NS.Dirichlet v q →
      ∀ {φ : NoSlip.NS.Space d → ℝ},
        NoSlip.NS.ScalarTest φ →
          ∀ (i : Fin d),
            ∫ (x : NoSlip.NS.Space d), (fderiv ℝ φ x) (NoSlip.NS.axis i) • NoSlip.Push.extendZero v x =
              -∫ (x : NoSlip.NS.Space d), φ x • NoSlip.Push.extendZero (q i) x
```

## NoSlip.Push.extend_mem

Zero extension of a field on an open set preserves square integrability.

[PDEControl.Domain.D.ZeroExtension](PDEControl/Domain/D/ZeroExtension.lean#L17) · theorem

```lean
@NoSlip.Push.extend_mem : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  IsOpen D →
    ∀ (v : ↥(NoSlip.NS.Field D)), MeasureTheory.MemLp (NoSlip.Push.extendZero v) 2 MeasureTheory.MeasureSpace.volume
```

## NoSlip.Push.extend_sol

Zero extension of a solenoidal state satisfies the whole-space weak constraint.

[PDEControl.Domain.D.ZeroExtension](PDEControl/Domain/D/ZeroExtension.lean#L33) · theorem

```lean
@NoSlip.Push.extend_sol : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {v : ↥(NoSlip.NS.Field D)},
  IsOpen D → v ∈ NoSlip.NS.sol D → NoSlip.Push.Weak Set.univ (NoSlip.Push.extendZero v)
```

## NoSlip.Push.extend_support

The support of the zero extension is contained in the domain.

[PDEControl.Domain.D.ZeroExtension](PDEControl/Domain/D/ZeroExtension.lean#L27) · theorem

```lean
@NoSlip.Push.extend_support : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} (v : ↥(NoSlip.NS.Field D)),
  Function.support (NoSlip.Push.extendZero v) ⊆ closure D
```

## NoSlip.Push.integral_extend

Transfer a weighted integral of a zero extension to the domain.

[PDEControl.Domain.D.ZeroExtension](PDEControl/Domain/D/ZeroExtension.lean#L37) · theorem

```lean
@NoSlip.Push.integral_extend : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)},
  IsOpen D →
    ∀ (v : ↥(NoSlip.NS.Field D)) (φ : NoSlip.NS.Space d → ℝ),
      ∫ (x : NoSlip.NS.Space d), φ x • NoSlip.Push.extendZero v x = ∫ (x : NoSlip.NS.Space d) in D, φ x • ↑↑v x
```

## NoSlip.Push.meanSquare_integrable

Mollifying the squared norm of L² data gives an integrable function.

[PDEControl.Domain.D.MollifierSquare](PDEControl/Domain/D/MollifierSquare.lean#L22) · theorem

```lean
@NoSlip.Push.meanSquare_integrable : ∀ {d : ℕ} {f : NoSlip.NS.Space d → NoSlip.NS.Space d} (n : ℕ),
  MeasureTheory.MemLp f 2 MeasureTheory.MeasureSpace.volume →
    MeasureTheory.Integrable (NoSlip.Push.meanSquare n f) MeasureTheory.MeasureSpace.volume
```

## NoSlip.Push.meanSquare_mass

Normalized mollification preserves the integral of the squared norm being averaged.

[PDEControl.Domain.D.MollifierSquare](PDEControl/Domain/D/MollifierSquare.lean#L26) · theorem

```lean
@NoSlip.Push.meanSquare_mass : ∀ {d : ℕ} {f : NoSlip.NS.Space d → NoSlip.NS.Space d} (n : ℕ),
  MeasureTheory.MemLp f 2 MeasureTheory.MeasureSpace.volume →
    ∫ (x : NoSlip.NS.Space d), NoSlip.Push.meanSquare n f x = ∫ (x : NoSlip.NS.Space d), ‖f x‖ ^ 2
```

## NoSlip.Push.mollified_energy

Bound the squared norm of a mollified field by the mollified squared norm pointwise.

[PDEControl.Domain.D.MollifierSquare](PDEControl/Domain/D/MollifierSquare.lean#L32) · theorem

```lean
@NoSlip.Push.mollified_energy : ∀ {d : ℕ} {f : NoSlip.NS.Space d → NoSlip.NS.Space d} (n : ℕ),
  MeasureTheory.MemLp f 2 MeasureTheory.MeasureSpace.volume →
    MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
      ∀ (x : NoSlip.NS.Space d), ‖NoSlip.Push.smoothBy (NoSlip.Push.bump d n) f x‖ ^ 2 ≤ NoSlip.Push.meanSquare n f x
```

## NoSlip.Push.smoothBy_contraction

Smoothing by the normalized bump is contractive in L².

[PDEControl.Domain.D.MollifierSquare](PDEControl/Domain/D/MollifierSquare.lean#L52) · theorem

```lean
@NoSlip.Push.smoothBy_contraction : ∀ {d : ℕ} {f : NoSlip.NS.Space d → NoSlip.NS.Space d} (n : ℕ)
  (hf : MeasureTheory.MemLp f 2 MeasureTheory.MeasureSpace.volume)
  (hl : MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume),
  ‖MeasureTheory.MemLp.toLp (NoSlip.Push.smoothBy (NoSlip.Push.bump d n) f) (NoSlip.Push.smoothBy_two n hf hl)‖ ≤
    ‖MeasureTheory.MemLp.toLp f hf‖
```

## NoSlip.Push.smoothBy_two

Smoothing preserves square integrability for locally integrable L² data.

[PDEControl.Domain.D.MollifierSquare](PDEControl/Domain/D/MollifierSquare.lean#L42) · theorem

```lean
@NoSlip.Push.smoothBy_two : ∀ {d : ℕ} {f : NoSlip.NS.Space d → NoSlip.NS.Space d} (n : ℕ),
  MeasureTheory.MemLp f 2 MeasureTheory.MeasureSpace.volume →
    MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
      MeasureTheory.MemLp (NoSlip.Push.smoothBy (NoSlip.Push.bump d n) f) 2 MeasureTheory.MeasureSpace.volume
```

## NoSlip.Push.square_jensen

Bound a squared norm of a normalized weighted integral by the weighted second moment.

[PDEControl.Domain.D.SquareJensen](PDEControl/Domain/D/SquareJensen.lean#L16) · theorem

```lean
@NoSlip.Push.square_jensen : ∀ {X : Type u_1} {E : Type u_2} [inst : MeasurableSpace X] [inst_1 : NormedAddCommGroup E]
  [inst_2 : NormedSpace ℝ E] {μ : MeasureTheory.Measure X} {a : X → ℝ} {f : X → E},
  MeasureTheory.Integrable a μ →
    (∀ (y : X), 0 ≤ a y) →
      ∫ (y : X), a y ∂μ = 1 →
        MeasureTheory.Integrable (fun y => a y • f y) μ →
          MeasureTheory.Integrable (fun y => a y * ‖f y‖ ^ 2) μ →
            ‖∫ (y : X), a y • f y ∂μ‖ ^ 2 ≤ ∫ (y : X), a y * ‖f y‖ ^ 2 ∂μ
```

## NoSlip.Series.assemble

Assemble a Bochner path with all coordinate equalities on one common full measure set.

[PDEControl.Domain.A.SeriesBundle](PDEControl/Domain/A/SeriesBundle.lean#L69) · theorem

```lean
@NoSlip.Series.assemble : ∀ {E ι : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {μ : MeasureTheory.Measure ℝ} {q : ι → ℝ → ℝ} (b : HilbertBasis ι ℝ E) [Countable ι],
  (∀ (i : ι), MeasureTheory.MemLp (q i) 2 μ) →
    Summable (NoSlip.Series.cost μ q) →
      ∃ x, MeasureTheory.MemLp x 2 μ ∧ ∀ᵐ (t : ℝ) ∂μ, ∀ (i : ι), Inner.inner ℝ (b i) (x t) = q i t
```

## NoSlip.Series.continuous_series

Continuity from coordinate continuity and summable domination.

[PDEControl.Domain.A.SeriesContinuity](PDEControl/Domain/A/SeriesContinuity.lean#L19) · theorem

```lean
@NoSlip.Series.continuous_series : ∀ {E ι : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  (b : HilbertBasis ι ℝ E) {S : Set ℝ} (x : ℝ → E),
  (∀ (i : ι), ContinuousOn (fun t => Inner.inner ℝ (b i) (x t)) S) →
    ∀ {M : ι → ℝ}, Summable M → (∀ t ∈ S, ∀ (i : ι), Inner.inner ℝ (b i) (x t) ^ 2 ≤ M i) → ContinuousOn x S
```

## NoSlip.Series.coord_reconstruct

The reconstructed vector has the prescribed coordinates.

[PDEControl.Domain.A.SeriesBundle](PDEControl/Domain/A/SeriesBundle.lean#L27) · theorem

```lean
@NoSlip.Series.coord_reconstruct : ∀ {E ι : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {q : ι → ℝ → ℝ} (b : HilbertBasis ι ℝ E) {t : ℝ},
  (Summable fun i => q i t ^ 2) → ∀ (i : ι), Inner.inner ℝ (b i) (NoSlip.Series.reconstruct b q t) = q i t
```

## NoSlip.Series.cost_sum

Interchange summation and integration for square integrable coordinates with finite total cost.

[PDEControl.Domain.A.CoefficientEnergy](PDEControl/Domain/A/CoefficientEnergy.lean#L54) · theorem

```lean
@NoSlip.Series.cost_sum : ∀ {ι : Type} {μ : MeasureTheory.Measure ℝ} {q : ι → ℝ → ℝ} [Countable ι],
  (∀ (i : ι), MeasureTheory.MemLp (q i) 2 μ) →
    Summable (NoSlip.Series.cost μ q) → HasSum (NoSlip.Series.cost μ q) (∫ (t : ℝ), ∑' (i : ι), q i t ^ 2 ∂μ)
```

## NoSlip.Series.mem_reconstruct

Finite integrated coefficient energy gives a Bochner L² path.

[PDEControl.Domain.A.SeriesBundle](PDEControl/Domain/A/SeriesBundle.lean#L58) · theorem

```lean
@NoSlip.Series.mem_reconstruct : ∀ {E ι : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {μ : MeasureTheory.Measure ℝ} {q : ι → ℝ → ℝ} (b : HilbertBasis ι ℝ E) [Countable ι],
  (∀ (i : ι), MeasureTheory.MemLp (q i) 2 μ) →
    Summable (NoSlip.Series.cost μ q) → MeasureTheory.MemLp (NoSlip.Series.reconstruct b q) 2 μ
```

## NoSlip.Series.reconstruct

Reconstruct a time dependent vector from Hilbert coefficients.

[PDEControl.Domain.A.SeriesBundle](PDEControl/Domain/A/SeriesBundle.lean#L18) · def

```lean
@NoSlip.Series.reconstruct : {E ι : Type} →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → HilbertBasis ι ℝ E → (ι → ℝ → ℝ) → ℝ → E
```

## NoSlip.Series.reconstruct_continuous

Continuity of a reconstructed Hilbert series.

[PDEControl.Domain.A.SeriesContinuity](PDEControl/Domain/A/SeriesContinuity.lean#L42) · theorem

```lean
@NoSlip.Series.reconstruct_continuous : ∀ {E ι : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {q : ι → ℝ → ℝ} (b : HilbertBasis ι ℝ E) {S : Set ℝ},
  (∀ (i : ι), ContinuousOn (q i) S) →
    ∀ {M : ι → ℝ}, Summable M → (∀ t ∈ S, ∀ (i : ι), q i t ^ 2 ≤ M i) → ContinuousOn (NoSlip.Series.reconstruct b q) S
```

## NoSlip.Series.sum_reconstruct

Strong summation at each time with square summable coefficients.

[PDEControl.Domain.A.SeriesBundle](PDEControl/Domain/A/SeriesBundle.lean#L20) · theorem

```lean
@NoSlip.Series.sum_reconstruct : ∀ {E ι : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {q : ι → ℝ → ℝ} (b : HilbertBasis ι ℝ E) {t : ℝ},
  (Summable fun i => q i t ^ 2) → HasSum (fun i => q i t • b i) (NoSlip.Series.reconstruct b q t)
```

## NoSlip.Series.summable_ae

Summable integrated coordinate energies imply pointwise square summability almost everywhere.

[PDEControl.Domain.A.CoefficientEnergy](PDEControl/Domain/A/CoefficientEnergy.lean#L48) · theorem

```lean
@NoSlip.Series.summable_ae : ∀ {ι : Type} {μ : MeasureTheory.Measure ℝ} {q : ι → ℝ → ℝ} [Countable ι],
  (∀ (i : ι), MeasureTheory.MemLp (q i) 2 μ) →
    Summable (NoSlip.Series.cost μ q) → ∀ᵐ (t : ℝ) ∂μ, Summable fun i => q i t ^ 2
```

## Admissible

A densely defined endpoint map is admissible with bound C if it is bounded in the ambient input norm.

[PDEControl.Duality.Admissible](PDEControl/Duality/Admissible.lean#L14) · def

```lean
@PDEControl.Duality.Admissible : {U : Type u_1} →
  {H : Type u_2} →
    [inst : NormedAddCommGroup U] →
      [inst_1 : NormedSpace ℝ U] →
        [inst_2 : NormedAddCommGroup H] → [inst_3 : NormedSpace ℝ H] → (D : Submodule ℝ U) → (↥D →ₗ[ℝ] H) → ℝ → Prop
```

## PDEControl.Duality.ComplexSobolevKdVGraph

Complex H³ differential graph with both endpoint values and the right derivative zero.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L82) · def

```lean
@PDEControl.Duality.ComplexSobolevKdVGraph : (L : ℝ) →
  ↥(PDEControl.Duality.IntervalCL2 L) → ↥(PDEControl.Duality.IntervalCL2 L) → Prop
```

## PDEControl.Duality.DirichletGradient

H₀¹ as the L² product closure of smooth compactly supported value and derivative pairs.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L12) · def

```lean
@PDEControl.Duality.DirichletGradient : {L : ℝ} → ↥(PDEControl.KdV.IntervalL2 L) → ↥(PDEControl.KdV.IntervalL2 L) → Prop
```

## PDEControl.Duality.DirichletSlice

A value is the primitive of its gradient with zero right endpoint.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L40) · def

```lean
@PDEControl.Duality.DirichletSlice : (L : ℝ) → ↥(PDEControl.KdV.IntervalL2 L) → ↥(PDEControl.KdV.IntervalL2 L) → Prop
```

## PDEControl.Duality.EnergyBanach

Closed subspace of energy pairs satisfying the Dirichlet constraints.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L23) · def

```lean
@PDEControl.Duality.EnergyBanach : {L T : ℝ} → 0 ≤ L → 0 ≤ T → Submodule ℝ (PDEControl.Duality.EnergyPair L T)
```

## EnergyEvolution

Energy class data with a distributional time derivative tested against every spatial vector. No continuous representative is required as input.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L47) · def

```lean
@PDEControl.Duality.EnergyEvolution : {V : Type u_1} →
  {H : Type u_2} →
    [inst : NormedAddCommGroup V] →
      [inst_1 : NormedSpace ℝ V] →
        [inst_2 : NormedAddCommGroup H] →
          [inst_3 : InnerProductSpace ℝ H] →
            PDEControl.Duality.GelfandTriple V H → ℝ → (ℝ → V) → (ℝ → StrongDual ℝ V) → Prop
```

## PDEControl.Duality.EnergyPair

Continuous state trajectory paired with a square integrable gradient.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L12) · def

```lean
@PDEControl.Duality.EnergyPair : ℝ → ℝ → Type
```

## GelfandTriple

An injective bounded inclusion with dense range in the real pivot space.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L15) · structure

```lean
@PDEControl.Duality.GelfandTriple : (V : Type u_1) →
  (H : Type u_2) →
    [inst : NormedAddCommGroup V] →
      [NormedSpace ℝ V] → [inst : NormedAddCommGroup H] → [InnerProductSpace ℝ H] → Type (max u_1 u_2)
```

## PDEControl.Duality.HasComplexH3WeakJet

Square integrability and three successive complex weak derivatives.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L48) · def

```lean
@PDEControl.Duality.HasComplexH3WeakJet : ℝ → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → (ℝ → ℂ) → Prop
```

## PDEControl.Duality.HasIntervalComplexWeakDeriv

Distributional derivative tested against real smooth compactly supported functions.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L19) · def

```lean
@PDEControl.Duality.HasIntervalComplexWeakDeriv : ℝ → (ℝ → ℂ) → (ℝ → ℂ) → Prop
```

## Inputs

Input functions modulo almost everywhere equality on the time window.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L14) · def

```lean
@PDEControl.Duality.Inputs : (U : Type u_1) →
  [inst : NormedAddCommGroup U] →
    (T : ℝ) → AddSubgroup (ℝ →ₘ[MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)] U)
```

## PDEControl.Duality.IntervalCL2

Complex L² on the open interval.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L71) · def

```lean
@PDEControl.Duality.IntervalCL2 : (L : ℝ) → AddSubgroup (ℝ →ₘ[PDEControl.KdV.intervalMeasure L] ℂ)
```

## IntervalH1

Distributional H¹ graph without boundary conditions.

[PDEControl.Duality.IntervalSobolev](PDEControl/Duality/IntervalSobolev.lean#L12) · def

```lean
@PDEControl.Duality.IntervalH1 : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
```

## PDEControl.Duality.MixedL2

Bochner L² in time with spatial L² values.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L11) · def

```lean
@PDEControl.Duality.MixedL2 : (T L : ℝ) →
  AddSubgroup (ℝ →ₘ[PDEControl.KdV.intervalMeasure T] ↥(PDEControl.KdV.IntervalL2 L))
```

## PDEControl.Duality.OnSegment

Continuous profiles on a closed segment.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L71) · def

```lean
@PDEControl.Duality.OnSegment : ℝ → (E : Type u_1) → [TopologicalSpace E] → Type u_1
```

## RodAC

Scalar absolute continuity and a specified almost everywhere derivative.

[PDEControl.Duality.HeatScalar](PDEControl/Duality/HeatScalar.lean#L14) · def

```lean
@PDEControl.Duality.RodAC : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
```

## RodGradient

Weak spatial derivative with homogeneous Dirichlet traces. Tests need not vanish at the walls.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L18) · def

```lean
@PDEControl.Duality.RodGradient : Papers.arxiv_2008_02094.HeatState → Papers.arxiv_2008_02094.HeatState → Prop
```

## RodWeak

Integrated energy solution, tested against all Dirichlet Sobolev functions.

[PDEControl.Duality.HeatBalance](PDEControl/Duality/HeatBalance.lean#L13) · def

```lean
@PDEControl.Duality.RodWeak : ℝ →
  Papers.arxiv_2008_02094.HeatState →
    (ℝ → Papers.arxiv_2008_02094.HeatState) → (ℝ → Papers.arxiv_2008_02094.HeatState) → Prop
```

## ShiftFamily

Inverse G of a possibly unbounded accretive generator and its positive shifts.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L21) · structure

```lean
@PDEControl.Duality.ShiftFamily : (H : Type u_1) → [inst : NormedAddCommGroup H] → [InnerProductSpace ℝ H] → Type u_1
```

## actuator

Integrate a bounded actuator against the contraction semigroup.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L68) · def

```lean
@PDEControl.Duality.ShiftFamily.actuator : {H : Type u_1} →
  {U : Type u_2} →
    [inst : NormedAddCommGroup H] →
      [inst_1 : InnerProductSpace ℝ H] →
        [CompleteSpace H] →
          [inst_3 : NormedAddCommGroup U] →
            [inst_4 : NormedSpace ℝ U] →
              PDEControl.Duality.ShiftFamily H →
                {T : ℝ} → 0 ≤ T → (U →L[ℝ] H) → ↥(PDEControl.Duality.Inputs U T) →L[ℝ] H
```

## actuator_apply

Identify the actuator endpoint with the physical Duhamel integral.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L72) · theorem

```lean
@PDEControl.Duality.ShiftFamily.actuator_apply : ∀ {H : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : CompleteSpace H] [inst_3 : NormedAddCommGroup U] [inst_4 : NormedSpace ℝ U]
  (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T) (B : U →L[ℝ] H) (u : ↥(PDEControl.Duality.Inputs U T)),
  (R.actuator hT B) u = R.response hT (fun s => B (↑↑u s)) 0 T
```

## actuator_norm

A bounded actuator is L¹ admissible with a horizon independent bound.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L77) · theorem

```lean
@PDEControl.Duality.ShiftFamily.actuator_norm : ∀ {H : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : CompleteSpace H] [inst_3 : NormedAddCommGroup U] [inst_4 : NormedSpace ℝ U]
  (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T) (B : U →L[ℝ] H), ‖R.actuator hT B‖ ≤ ‖B‖
```

## approxOrbit

Approximating trajectory at integer shifts.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L348) · def

```lean
@PDEControl.Duality.ShiftFamily.approxOrbit : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → H → ℕ → ℝ → H
```

## approx_lipschitz

Contraction of the approximating flow.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L376) · theorem

```lean
@PDEControl.Duality.ShiftFamily.approx_lipschitz : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) (n : ℕ) {t : ℝ},
  0 ≤ t → ∀ (x y : H), Dist.dist (R.approxOrbit x n t) (R.approxOrbit y n t) ≤ Dist.dist x y
```

## commute

Positive shifts commute with the inverse.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L118) · theorem

```lean
@PDEControl.Duality.ShiftFamily.commute : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {t : ℝ},
  0 < t → ∀ (x : H), (R.K t) (R.G x) = R.G ((R.K t) x)
```

## continuous_shift

Strong continuity in the shift parameter.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L85) · theorem

```lean
@PDEControl.Duality.ShiftFamily.continuous_shift : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) (x : H),
  ContinuousOn (fun t => (R.K t) x) (Set.Ioi 0)
```

## continuous_shift_op

Operator norm continuity on the positive axis.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L126) · theorem

```lean
@PDEControl.Duality.ShiftFamily.continuous_shift_op : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H), ContinuousOn R.K (Set.Ioi 0)
```

## core_bound

Decay estimate on the range of the inverse.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L104) · theorem

```lean
@PDEControl.Duality.ShiftFamily.core_bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {x a : H},
  x = R.G a → ∀ {t : ℝ}, 0 < t → ‖(R.K t) x‖ ≤ 2 * ‖a‖ / t
```

## core_uniform_cauchy

Uniform Cauchy property on domain data.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L352) · theorem

```lean
@PDEControl.Duality.ShiftFamily.core_uniform_cauchy : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H),
  0 ≤ T → ∀ (f : H), UniformCauchySeqOn (R.approxOrbit (R.G f)) Filter.atTop (Set.Icc 0 T)
```

## difference

Resolvent difference identity for two positive shifts.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L68) · theorem

```lean
@PDEControl.Duality.ShiftFamily.difference : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {s t : ℝ},
  0 < s → 0 < t → ∀ (x : H), (R.K s) x - (R.K t) x = (t - s) • (R.K s) (R.G ((R.K t) x))
```

## distributed

Full-state control following the free trajectory with constant negative gain.

[PDEControl.Duality.DistributedControl](PDEControl/Duality/DistributedControl.lean#L12) · def

```lean
@PDEControl.Duality.ShiftFamily.distributed : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → ℝ → H → ℝ → H
```

## distributed_continuous

The distributed control is continuous on the entire time window.

[PDEControl.Duality.DistributedControl](PDEControl/Duality/DistributedControl.lean#L15) · theorem

```lean
@PDEControl.Duality.ShiftFamily.distributed_continuous : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ},
  0 ≤ T → ∀ (x : H), ContinuousOn (R.distributed T x) (Set.Icc 0 T)
```

## distributed_cost

Pointwise control cost for a positive horizon.

[PDEControl.Duality.DistributedControl](PDEControl/Duality/DistributedControl.lean#L20) · theorem

```lean
@PDEControl.Duality.ShiftFamily.distributed_cost : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ},
  0 < T → ∀ (x : H) {s : ℝ}, 0 ≤ s → ‖R.distributed T x s‖ ≤ T⁻¹ * ‖x‖
```

## distributed_null

Null controllability for the identity actuator on any positive time interval.

[PDEControl.Duality.DistributedControl](PDEControl/Duality/DistributedControl.lean#L50) · theorem

```lean
@PDEControl.Duality.ShiftFamily.distributed_null : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (ht : 0 < T)
  (x : H),
  ∃ f,
    IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ T⁻¹ * ‖x‖) ∧ R.mild (LT.lt.le ht) x f T = 0
```

## distributed_path

The mild solution is the free orbit multiplied by a linear ramp to zero.

[PDEControl.Duality.DistributedControl](PDEControl/Duality/DistributedControl.lean#L45) · theorem

```lean
@PDEControl.Duality.ShiftFamily.distributed_path : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (ht : 0 ≤ T) (x : H)
  {t : ℝ}, t ∈ Set.Icc 0 T → R.mild ht x (R.distributed T x) t = (1 - t / T) • R.homogeneous t x
```

## distributed_response

The forced contribution along the free orbit is an explicit scalar multiple of that orbit.

[PDEControl.Duality.DistributedControl](PDEControl/Duality/DistributedControl.lean#L27) · theorem

```lean
@PDEControl.Duality.ShiftFamily.distributed_response : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (ht : 0 ≤ T) (x : H)
  {t : ℝ}, t ∈ Set.Icc 0 T → R.response ht (R.distributed T x) 0 t = (t * -T⁻¹) • R.homogeneous t x
```

## endpoint

The bounded input-to-state map at the final time.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L59) · def

```lean
@PDEControl.Duality.ShiftFamily.endpoint : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] →
      [CompleteSpace H] → PDEControl.Duality.ShiftFamily H → {T : ℝ} → 0 ≤ T → ↥(PDEControl.Duality.Inputs H T) →L[ℝ] H
```

## endpoint_bound

Contractive endpoint estimate on the Bochner L¹ space.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L53) · theorem

```lean
@PDEControl.Duality.ShiftFamily.endpoint_bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T)
  (u : ↥(PDEControl.Duality.Inputs H T)), ‖R.response hT (↑↑u) 0 T‖ ≤ ‖u‖
```

## extension_bound

The clamped propagator never increases the norm.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L22) · theorem

```lean
@PDEControl.Duality.ShiftFamily.extension_bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T) (t : ℝ)
  (x : H), ‖R.orbitExtension hT x t‖ ≤ ‖x‖
```

## extension_joint

Strong continuity and contractivity yield joint continuity in time and state.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L27) · theorem

```lean
@PDEControl.Duality.ShiftFamily.extension_joint : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T),
  Continuous fun z => R.orbitExtension hT z.2 z.1
```

## forcedOrbit

Fixed interval Duhamel convolution for a separable source.

[PDEControl.Duality.Duhamel](PDEControl/Duality/Duhamel.lean#L29) · def

```lean
@PDEControl.Duality.ShiftFamily.forcedOrbit : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] → {T : ℝ} → PDEControl.Duality.ShiftFamily H → 0 ≤ T → (ℝ → ℝ) → H → ℝ → H
```

## forcedOrbit_deriv

Differentiate the convolution through its scalar time profile.

[PDEControl.Duality.Duhamel](PDEControl/Duality/Duhamel.lean#L34) · theorem

```lean
@PDEControl.Duality.ShiftFamily.forcedOrbit_deriv : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H) (hT : 0 ≤ T)
  (a : ℝ → ℝ),
  Differentiable ℝ a →
    Continuous (deriv a) → ∀ (f : H) (t : ℝ), HasDerivAt (R.forcedOrbit hT a f) (R.forcedOrbit hT (deriv a) f t) t
```

## forcedOrbit_graph

Duhamel trajectory belongs to the generator domain and solves the forced equation.

[PDEControl.Duality.Duhamel](PDEControl/Duality/Duhamel.lean#L72) · theorem

```lean
@PDEControl.Duality.ShiftFamily.forcedOrbit_graph : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H) (hT : 0 ≤ T)
  (a : ℝ → ℝ),
  Differentiable ℝ a →
    Continuous (deriv a) →
      (∀ s ≤ 0, a s = 0) →
        ∀ (f : H) {t : ℝ}, t ∈ Set.Icc 0 T → R.forcedOrbit hT a f t = R.G (a t • f - R.forcedOrbit hT (deriv a) f t)
```

## forcedOrbit_initial

Causal input yields zero initial state.

[PDEControl.Duality.Duhamel](PDEControl/Duality/Duhamel.lean#L61) · theorem

```lean
@PDEControl.Duality.ShiftFamily.forcedOrbit_initial : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H) (hT : 0 ≤ T) (a : ℝ → ℝ),
  (∀ s ≤ 0, a s = 0) → ∀ (f : H), R.forcedOrbit hT a f 0 = 0
```

## forcedOrbit_weak

The Duhamel trajectory satisfies the tested evolution equation at each time.

[PDEControl.Duality.WeakOrbit](PDEControl/Duality/WeakOrbit.lean#L22) · theorem

```lean
@PDEControl.Duality.ShiftFamily.forcedOrbit_weak : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ}
  (hT : 0 ≤ T) (a : ℝ → ℝ),
  Differentiable ℝ a →
    Continuous (deriv a) →
      (∀ s ≤ 0, a s = 0) →
        ∀ (f : H) {t : ℝ},
          t ∈ Set.Icc 0 T →
            ∀ (φ : H),
              Inner.inner ℝ (deriv (R.forcedOrbit hT a f) t) ((ContinuousLinearMap.adjoint R.G) φ) +
                  Inner.inner ℝ (R.forcedOrbit hT a f t) φ =
                Inner.inner ℝ (a t • f) ((ContinuousLinearMap.adjoint R.G) φ)
```

## generator_iff

Characterize the unbounded generator graph by the right derivative at zero.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L587) · theorem

```lean
@PDEControl.Duality.ShiftFamily.generator_iff : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) (x f : H),
  x = R.G f ↔ HasDerivWithinAt (fun t => R.homogeneous t x) (-f) (Set.Icc 0 1) 0
```

## homogeneous

Strong limit of the approximating trajectories.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L402) · def

```lean
@PDEControl.Duality.ShiftFamily.homogeneous : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → ℝ → H → H
```

## homogeneous_add_time

Semigroup composition law on nonnegative times.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L437) · theorem

```lean
@PDEControl.Duality.ShiftFamily.homogeneous_add_time : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {s t : ℝ},
  0 ≤ s → 0 ≤ t → ∀ (x : H), R.homogeneous (s + t) x = R.homogeneous s (R.homogeneous t x)
```

## homogeneous_commute

The semigroup commutes with the bounded inverse.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L550) · theorem

```lean
@PDEControl.Duality.ShiftFamily.homogeneous_commute : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {t : ℝ},
  0 ≤ t → ∀ (f : H), R.homogeneous t (R.G f) = R.G (R.homogeneous t f)
```

## homogeneous_continuous

Strong continuity of the limit trajectory.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L413) · theorem

```lean
@PDEControl.Duality.ShiftFamily.homogeneous_continuous : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H),
  0 ≤ T → ∀ (x : H), ContinuousOn (fun t => R.homogeneous t x) (Set.Icc 0 T)
```

## homogeneous_contraction

Contractivity of the limit semigroup.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L431) · theorem

```lean
@PDEControl.Duality.ShiftFamily.homogeneous_contraction : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {t : ℝ},
  0 ≤ t → ∀ (x : H), ‖R.homogeneous t x‖ ≤ ‖x‖
```

## homogeneous_derivative

Strong derivative on domain data.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L565) · theorem

```lean
@PDEControl.Duality.ShiftFamily.homogeneous_derivative : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H),
  0 ≤ T →
    ∀ {t : ℝ},
      t ∈ Set.Icc 0 T →
        ∀ (f : H), HasDerivWithinAt (fun τ => R.homogeneous τ (R.G f)) (-R.homogeneous t f) (Set.Icc 0 T) t
```

## homogeneous_integral

Integrated generator identity on domain data.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L507) · theorem

```lean
@PDEControl.Duality.ShiftFamily.homogeneous_integral : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {t : ℝ},
  0 ≤ t → ∀ (f : H), R.homogeneous t (R.G f) - R.G f = -∫ (τ : ℝ) in 0..t, R.homogeneous τ f
```

## homogeneous_uniform

Uniform convergence of Yosida approximations on a compact interval.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L406) · theorem

```lean
@PDEControl.Duality.ShiftFamily.homogeneous_uniform : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H),
  0 ≤ T → ∀ (x : H), TendstoUniformlyOn (R.approxOrbit x) (fun t => R.homogeneous t x) Filter.atTop (Set.Icc 0 T)
```

## homogeneous_zero

Initial value of the limit orbit.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L425) · theorem

```lean
@PDEControl.Duality.ShiftFamily.homogeneous_zero : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) (x : H),
  R.homogeneous 0 x = x
```

## kernel

Weighted resolvent kernel.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L164) · def

```lean
@PDEControl.Duality.ShiftFamily.kernel : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → ℝ → ℝ → H →L[ℝ] H
```

## kernel_integrable

Integrability of the Balakrishnan kernel for orders between zero and one.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L169) · theorem

```lean
@PDEControl.Duality.ShiftFamily.kernel_integrable : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {α : ℝ},
  α ∈ Set.Ioo 0 1 → MeasureTheory.IntegrableOn (R.kernel α) (Set.Ioi 0) MeasureTheory.MeasureSpace.volume
```

## mild

Mild trajectory with initial state and Bochner integrable forcing.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L117) · def

```lean
@PDEControl.Duality.ShiftFamily.mild : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → {T : ℝ} → 0 ≤ T → H → (ℝ → H) → ℝ → H
```

## mild_continuous

Continuity up to both endpoints for L¹ data.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L125) · theorem

```lean
@PDEControl.Duality.ShiftFamily.mild_continuous : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T) (x : H)
  {f : ℝ → H}, IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T → ContinuousOn (R.mild hT x f) (Set.Icc 0 T)
```

## mild_initial

The mild trajectory attains the initial datum.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L121) · theorem

```lean
@PDEControl.Duality.ShiftFamily.mild_initial : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T) (x : H)
  (f : ℝ → H), R.mild hT x f 0 = x
```

## mild_restart

Variation of constants on every subinterval of the horizon.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L130) · theorem

```lean
@PDEControl.Duality.ShiftFamily.mild_restart : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T) (x : H)
  {f : ℝ → H},
  IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T →
    ∀ {b t : ℝ}, 0 ≤ b → b ≤ t → t ≤ T → R.mild hT x f t = R.homogeneous (t - b) (R.mild hT x f b) + R.response hT f b t
```

## mild_stability

Stability in the initial datum and in the L¹ norm of the forcing.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L144) · theorem

```lean
@PDEControl.Duality.ShiftFamily.mild_stability : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T)
  (x y : H) {f g : ℝ → H} {t : ℝ},
  0 ≤ t →
    IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 t →
      IntervalIntegrable g MeasureTheory.MeasureSpace.volume 0 t →
        ‖R.mild hT x f t - R.mild hT y g t‖ ≤ ‖x - y‖ + ∫ (s : ℝ) in 0..t, ‖f s - g s‖
```

## orbitExtension

Extend an orbit by clamping time to the prescribed interval.

[PDEControl.Duality.Duhamel](PDEControl/Duality/Duhamel.lean#L14) · def

```lean
@PDEControl.Duality.ShiftFamily.orbitExtension : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] → {T : ℝ} → PDEControl.Duality.ShiftFamily H → 0 ≤ T → H → ℝ → H
```

## orbitExtension_cont

Continuity of the extended orbit.

[PDEControl.Duality.Duhamel](PDEControl/Duality/Duhamel.lean#L18) · theorem

```lean
@PDEControl.Duality.ShiftFamily.orbitExtension_cont : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H) (hT : 0 ≤ T)
  (f : H), Continuous (R.orbitExtension hT f)
```

## orbitExtension_eq

Recover the orbit on the time interval.

[PDEControl.Duality.Duhamel](PDEControl/Duality/Duhamel.lean#L24) · theorem

```lean
@PDEControl.Duality.ShiftFamily.orbitExtension_eq : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H) (hT : 0 ≤ T) (f : H) {τ : ℝ},
  τ ∈ Set.Icc 0 T → R.orbitExtension hT f τ = R.homogeneous τ f
```

## regularizedPower

Regularized fractional power integral.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L199) · def

```lean
@PDEControl.Duality.ShiftFamily.regularizedPower : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → ℝ → H →L[ℝ] H
```

## regularized_commute

Commutation of the regularized power.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L204) · theorem

```lean
@PDEControl.Duality.ShiftFamily.regularized_commute : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {α : ℝ},
  α ∈ Set.Ioo 0 1 → ∀ (x : H), (R.regularizedPower α) (R.G x) = R.G ((R.regularizedPower α) x)
```

## resolvent

Resolvent of the accretive operator.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L146) · def

```lean
@PDEControl.Duality.ShiftFamily.resolvent : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → ℝ → H →L[ℝ] H
```

## resolvent_norm

Two operator norm bounds for the resolvent.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L151) · theorem

```lean
@PDEControl.Duality.ShiftFamily.resolvent_norm : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {t : ℝ},
  0 < t → ‖R.resolvent t‖ ≤ ‖R.G‖ ∧ ‖R.resolvent t‖ ≤ 2 / t
```

## response

Bochner integral of the propagated source between two times.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L40) · def

```lean
@PDEControl.Duality.ShiftFamily.response : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → {T : ℝ} → 0 ≤ T → (ℝ → H) → ℝ → ℝ → H
```

## response_add

Superposition at the terminal time for integrable sources.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L34) · theorem

```lean
@PDEControl.Duality.ShiftFamily.response_add : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T)
  {f g : ℝ → H},
  IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T →
    IntervalIntegrable g MeasureTheory.MeasureSpace.volume 0 T →
      R.response hT (f + g) 0 T = R.response hT f 0 T + R.response hT g 0 T
```

## response_ae

The terminal response depends only on the almost everywhere class of a source.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L25) · theorem

```lean
@PDEControl.Duality.ShiftFamily.response_ae : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → H},
  f =ᵐ[MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)] g → R.response hT f 0 T = R.response hT g 0 T
```

## response_bound

L¹ forcing controls the endpoint with constant one.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L52) · theorem

```lean
@PDEControl.Duality.ShiftFamily.response_bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T)
  {f : ℝ → H} {a t : ℝ},
  a ≤ t → IntervalIntegrable f MeasureTheory.MeasureSpace.volume a t → ‖R.response hT f a t‖ ≤ ∫ (s : ℝ) in a..t, ‖f s‖
```

## response_continuous

A Bochner source gives a continuous trajectory on the closed time interval.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L60) · theorem

```lean
@PDEControl.Duality.ShiftFamily.response_continuous : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T)
  {f : ℝ → H},
  IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T → ContinuousOn (R.response hT f 0) (Set.Icc 0 T)
```

## response_restart

Restart the Duhamel integral at an intermediate time.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L93) · theorem

```lean
@PDEControl.Duality.ShiftFamily.response_restart : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T)
  {f : ℝ → H} {a b t : ℝ},
  0 ≤ a →
    a ≤ b →
      b ≤ t →
        t ≤ T →
          IntervalIntegrable f MeasureTheory.MeasureSpace.volume a t →
            R.response hT f a t = R.homogeneous (t - b) (R.response hT f a b) + R.response hT f b t
```

## response_smul

Scalar multiplication commutes with terminal response.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L44) · theorem

```lean
@PDEControl.Duality.ShiftFamily.response_smul : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T) (c : ℝ)
  (f : ℝ → H), R.response hT (c • f) 0 T = c • R.response hT f 0 T
```

## shift_vanishes

Strong decay of the shift at infinity.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L482) · theorem

```lean
@PDEControl.Duality.ShiftFamily.shift_vanishes : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) (x : H),
  Filter.Tendsto (fun n => (R.K (↑n + 1)) x) Filter.atTop (nhds 0)
```

## solutionOperator

Bounded linear solution operator.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L466) · def

```lean
@PDEControl.Duality.ShiftFamily.solutionOperator : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] →
      [CompleteSpace H] → PDEControl.Duality.ShiftFamily H → {t : ℝ} → 0 ≤ t → H →L[ℝ] H
```

## source_integrable

Integrability of the Duhamel integrand for arbitrary interval integrable forcing.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L44) · theorem

```lean
@PDEControl.Duality.ShiftFamily.source_integrable : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} (hT : 0 ≤ T)
  {f : ℝ → H} {a b : ℝ},
  IntervalIntegrable f MeasureTheory.MeasureSpace.volume a b →
    ∀ (t : ℝ), IntervalIntegrable (fun s => R.orbitExtension hT (f s) (t - s)) MeasureTheory.MeasureSpace.volume a b
```

## tendsto_homogeneous

Pointwise convergence of Yosida trajectories.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L419) · theorem

```lean
@PDEControl.Duality.ShiftFamily.tendsto_homogeneous : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {t : ℝ},
  0 ≤ t → ∀ (x : H), Filter.Tendsto (fun n => R.approxOrbit x n t) Filter.atTop (nhds (R.homogeneous t x))
```

## uniform_cauchy

Uniform Cauchy property on compact time intervals for arbitrary data.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L384) · theorem

```lean
@PDEControl.Duality.ShiftFamily.uniform_cauchy : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (R : PDEControl.Duality.ShiftFamily H),
  0 ≤ T → ∀ (x : H), UniformCauchySeqOn (R.approxOrbit x) Filter.atTop (Set.Icc 0 T)
```

## weak_iff

Testing against the adjoint inverse is equivalent to the strong graph relation.

[PDEControl.Duality.WeakOrbit](PDEControl/Duality/WeakOrbit.lean#L12) · theorem

```lean
@PDEControl.Duality.ShiftFamily.weak_iff : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) (u v f : H),
  (∀ (φ : H),
      Inner.inner ℝ v ((ContinuousLinearMap.adjoint R.G) φ) + Inner.inner ℝ u φ =
        Inner.inner ℝ f ((ContinuousLinearMap.adjoint R.G) φ)) ↔
    u = R.G (f - v)
```

## weak_unique

Uniqueness for continuous trajectories when only their images under G have derivatives.

[PDEControl.Duality.WeakOrbit](PDEControl/Duality/WeakOrbit.lean#L32) · theorem

```lean
@PDEControl.Duality.ShiftFamily.weak_unique : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {T : ℝ} {u v f : ℝ → H},
  ContinuousOn u (Set.Icc 0 T) →
    ContinuousOn v (Set.Icc 0 T) →
      u 0 = v 0 →
        (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s => R.G (u s)) (R.G (f t) - u t) t) →
          (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s => R.G (v s)) (R.G (f t) - v t) t) → Set.EqOn u v (Set.Icc 0 T)
```

## yosida

Bounded Yosida approximation.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L218) · def

```lean
@PDEControl.Duality.ShiftFamily.yosida : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → ℝ → H →L[ℝ] H
```

## yosidaEvolution

Exponential of the negative Yosida approximation.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L247) · def

```lean
@PDEControl.Duality.ShiftFamily.yosidaEvolution : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] → PDEControl.Duality.ShiftFamily H → ℝ → ℝ → H →L[ℝ] H
```

## yosida_accretive

Accretivity of the Yosida approximation.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L232) · theorem

```lean
@PDEControl.Duality.ShiftFamily.yosida_accretive : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {r : ℝ},
  0 < r → ∀ (x : H), 0 ≤ Inner.inner ℝ ((R.yosida r) x) x
```

## yosida_comparison

Compare two Yosida orbits on the generator domain.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L292) · theorem

```lean
@PDEControl.Duality.ShiftFamily.yosida_comparison : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {r s t : ℝ},
  0 < r →
    0 < s →
      0 ≤ t →
        ∀ (f : H),
          ‖(R.yosidaEvolution r t) (R.G f) - (R.yosidaEvolution s t) (R.G f)‖ ^ 2 ≤ 16 * (r⁻¹ + s⁻¹) * ‖f‖ ^ 2 * t
```

## yosida_contraction

Contractivity of each Yosida evolution.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L258) · theorem

```lean
@PDEControl.Duality.ShiftFamily.yosida_contraction : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {r t : ℝ},
  0 < r → 0 ≤ t → ∀ (x : H), ‖(R.yosidaEvolution r t) x‖ ≤ ‖x‖
```

## yosida_deriv

Strong derivative of the approximating semigroup.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L251) · theorem

```lean
@PDEControl.Duality.ShiftFamily.yosida_deriv : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) (r t : ℝ) (x : H),
  HasDerivAt (fun s => (R.yosidaEvolution r s) x) (-(R.yosida r) ((R.yosidaEvolution r t) x)) t
```

## yosida_on_domain

Yosida action on the generator domain.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L240) · theorem

```lean
@PDEControl.Duality.ShiftFamily.yosida_on_domain : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {r : ℝ},
  0 < r → ∀ (x : H), (R.yosida r) (R.G x) = x - (R.K r) x
```

## yosida_pair

Graph relation for the Yosida approximation.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L223) · theorem

```lean
@PDEControl.Duality.ShiftFamily.yosida_pair : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (R : PDEControl.Duality.ShiftFamily H) {r : ℝ},
  0 < r → ∀ (x : H), x - r⁻¹ • (R.yosida r) x = R.G ((R.yosida r) x)
```

## yosida_velocity

Uniform velocity bound on domain data.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L273) · theorem

```lean
@PDEControl.Duality.ShiftFamily.yosida_velocity : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (R : PDEControl.Duality.ShiftFamily H) {r t : ℝ},
  0 < r → 0 ≤ t → ∀ (f : H), ‖(R.yosida r) ((R.yosidaEvolution r t) (R.G f))‖ ≤ 2 * ‖f‖
```

## PDEControl.Duality.SobolevKdVGraph

Real H³ graph of the sum of first and third derivatives with both values and the right first derivative zero.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L76) · def

```lean
@PDEControl.Duality.SobolevKdVGraph : (L : ℝ) → ↥(PDEControl.KdV.IntervalL2 L) → ↥(PDEControl.KdV.IntervalL2 L) → Prop
```

## PDEControl.Duality.TransportData

Local L¹ assumptions for the state, its conservative flux and the source on an open region.

[PDEControl.Duality.TransportDensity](PDEControl/Duality/TransportDensity.lean#L12) · def

```lean
@PDEControl.Duality.TransportData : Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop
```

## PDEControl.Duality.TransportDensity

Function-valued conservative transport on an open region, tested by iterated Lebesgue integrals.

[PDEControl.Duality.TransportDensity](PDEControl/Duality/TransportDensity.lean#L17) · def

```lean
@PDEControl.Duality.TransportDensity : Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop
```

## PDEControl.Duality.WeakDirichletLaplace

Positive weak Dirichlet Laplacian, using every energy test and no boundary condition on g.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L16) · def

```lean
@PDEControl.Duality.WeakDirichletLaplace : {L : ℝ} →
  ↥(PDEControl.KdV.IntervalL2 L) → ↥(PDEControl.KdV.IntervalL2 L) → Prop
```

## WeakEvolution

Distributional evolution in a real dual space tested against all spatial vectors.

[PDEControl.Duality.DualEvolution](PDEControl/Duality/DualEvolution.lean#L13) · def

```lean
@PDEControl.Duality.WeakEvolution : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : NormedSpace ℝ V] → ℝ → (ℝ → V →L[ℝ] ℝ) → (ℝ → V →L[ℝ] ℝ) → Prop
```

## PDEControl.Duality.WeakTransport

Conservative transport with source relative to a space-time measure. Each tested residual must be integrable.

[PDEControl.Duality.WeakTransport](PDEControl/Duality/WeakTransport.lean#L39) · def

```lean
@PDEControl.Duality.WeakTransport : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      [inst : MeasurableSpace E] →
        MeasureTheory.Measure (E × ℝ) → Set (E × ℝ) → (E × ℝ → E) → (E × ℝ → ℝ) → (E × ℝ → ℝ) → Prop
```

## PDEControl.Duality.adjoint_distance

Compare squared distances in the adjoint image of the unit ball with distances after applying the operator.

[PDEControl.Duality.CompactRows](PDEControl/Duality/CompactRows.lean#L19) · theorem

```lean
@PDEControl.Duality.adjoint_distance : ∀ {V H : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  [inst_2 : CompleteSpace V] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H]
  (J : V →L[ℝ] H) {x y : V},
  x ∈ ⇑(ContinuousLinearMap.adjoint J) '' Metric.ball 0 1 →
    y ∈ ⇑(ContinuousLinearMap.adjoint J) '' Metric.ball 0 1 → Dist.dist x y ^ 2 ≤ 2 * Dist.dist (J x) (J y)
```

## admissible_iff_extension

Finite-time admissibility is equivalent to a unique bounded extension with the same bound.

[PDEControl.Duality.Admissible](PDEControl/Duality/Admissible.lean#L23) · theorem

```lean
@PDEControl.Duality.admissible_iff_extension : ∀ {U : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup U]
  [inst_1 : NormedSpace ℝ U] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H] [CompleteSpace H]
  (D : Submodule ℝ U) (F : ↥D →ₗ[ℝ] H),
  DenseRange ⇑D.subtypeL →
    ∀ {C : ℝ}, 0 ≤ C → (PDEControl.Duality.Admissible D F C ↔ ∃! K, ‖K‖ ≤ C ∧ ∀ (u : ↥D), K ↑u = F u)
```

## admissible_iff_lift

For an injective state embedding, an extrapolated endpoint lifts exactly under admissibility.

[PDEControl.Duality.Admissible](PDEControl/Duality/Admissible.lean#L84) · theorem

```lean
@PDEControl.Duality.admissible_iff_lift : ∀ {U : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup U]
  [inst_1 : NormedSpace ℝ U] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H] [CompleteSpace H]
  (D : Submodule ℝ U) (F : ↥D →ₗ[ℝ] H) {Z : Type u_3} [inst_5 : NormedAddCommGroup Z] [inst_6 : NormedSpace ℝ Z],
  DenseRange ⇑D.subtypeL →
    ∀ {C : ℝ},
      0 ≤ C →
        ∀ (J : H →L[ℝ] Z),
          Function.Injective ⇑J →
            ∀ (W : U →L[ℝ] Z),
              (∀ (u : ↥D), J (F u) = W ↑u) → (PDEControl.Duality.Admissible D F C ↔ ∃! K, ‖K‖ ≤ C ∧ J ∘SL K = W)
```

## admissible_iff_observation

A bounded core map admits a dual observation operator with the same cost bound.

[PDEControl.Duality.Admissible](PDEControl/Duality/Admissible.lean#L58) · theorem

```lean
@PDEControl.Duality.admissible_iff_observation : ∀ {X : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [CompleteSpace X] [inst_3 : NormedAddCommGroup Y] [inst_4 : InnerProductSpace ℝ Y]
  [CompleteSpace Y] (E : Submodule ℝ X) (P : ↥E →ₗ[ℝ] Y),
  DenseRange ⇑E.subtypeL →
    ∀ {C : ℝ},
      0 ≤ C →
        (PDEControl.Duality.Admissible E P C ↔
          ∃ O, ‖O‖ ≤ C ∧ ∀ (u : ↥E) (y : Y), Inner.inner ℝ (P u) y = Inner.inner ℝ (↑u) (O y))
```

## admissible_lift

Extend the input map in the state norm and identify its image in an extrapolation space.

[PDEControl.Duality.Admissible](PDEControl/Duality/Admissible.lean#L73) · theorem

```lean
@PDEControl.Duality.admissible_lift : ∀ {U : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup U]
  [inst_1 : NormedSpace ℝ U] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H] [CompleteSpace H]
  (D : Submodule ℝ U) (F : ↥D →ₗ[ℝ] H) {Z : Type u_3} [inst_5 : NormedAddCommGroup Z] [inst_6 : NormedSpace ℝ Z],
  DenseRange ⇑D.subtypeL →
    ∀ {C : ℝ},
      0 ≤ C →
        ∀ (J : H →L[ℝ] Z) (W : U →L[ℝ] Z),
          (∀ (u : ↥D), J (F u) = W ↑u) →
            PDEControl.Duality.Admissible D F C → ∃ K, ‖K‖ ≤ C ∧ (∀ (u : ↥D), K ↑u = F u) ∧ J ∘SL K = W
```

## admissible_of_observation

An observation operator representing the dual pairing gives a control bound on the core.

[PDEControl.Duality.Admissible](PDEControl/Duality/Admissible.lean#L47) · theorem

```lean
@PDEControl.Duality.admissible_of_observation : ∀ {X : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [CompleteSpace X] [inst_3 : NormedAddCommGroup Y] [inst_4 : InnerProductSpace ℝ Y]
  [CompleteSpace Y] (E : Submodule ℝ X) (P : ↥E →ₗ[ℝ] Y) (O : Y →L[ℝ] X),
  (∀ (u : ↥E) (y : Y), Inner.inner ℝ (P u) y = Inner.inner ℝ (↑u) (O y)) → PDEControl.Duality.Admissible E P ‖O‖
```

## approximate_iff_observation_injective

Approximate controllability is equivalent to injectivity of the adjoint observation.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L24) · theorem

```lean
@PDEControl.Duality.approximate_iff_observation_injective : ∀ {X : Type u_1} {U : Type u_2}
  [inst : NormedAddCommGroup X] [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X]
  [inst_3 : NormedAddCommGroup U] [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X),
  (↑K).range.topologicalClosure = ⊤ ↔ Function.Injective ⇑(ContinuousLinearMap.adjoint K)
```

## aubin_lions

Aubin–Lions for a compact energy inclusion. Uniform L² bounds for the states in V and the distributional derivatives in V* give strong convergence in the pivot L² space.

[PDEControl.Duality.AubinLions](PDEControl/Duality/AubinLions.lean#L17) · theorem

```lean
@PDEControl.Duality.aubin_lions : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}
  {G : PDEControl.Duality.GelfandTriple V H} {u : ℕ → ℝ → V} {d : ℕ → ℝ → StrongDual ℝ V} {M N : NNReal},
  IsCompactOperator ⇑G.J →
    (∀ (n : ℕ), PDEControl.Duality.EnergyEvolution G T (u n) (d n)) →
      (∀ (n : ℕ), MeasureTheory.eLpNorm (u n) 2 (PDEControl.KdV.intervalMeasure T) ≤ ↑M) →
        (∀ (n : ℕ), MeasureTheory.eLpNorm (d n) 2 (PDEControl.KdV.intervalMeasure T) ≤ ↑N) →
          ∃ φ,
            StrictMono φ ∧
              ∃ g,
                MeasureTheory.MemLp g 2 (PDEControl.KdV.intervalMeasure T) ∧
                  Filter.Tendsto
                    (fun n =>
                      MeasureTheory.eLpNorm (fun t => G.J (u (φ n) t) - g t) 2 (PDEControl.KdV.intervalMeasure T))
                    Filter.atTop (nhds 0)
```

## aubin_lions_L2

Strong subsequential convergence as a limit in Mathlib's Bochner L² space.

[PDEControl.Duality.AubinLions](PDEControl/Duality/AubinLions.lean#L29) · theorem

```lean
@PDEControl.Duality.aubin_lions_L2 : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}
  {G : PDEControl.Duality.GelfandTriple V H} {u : ℕ → ℝ → V} {d : ℕ → ℝ → StrongDual ℝ V} {M N : NNReal},
  IsCompactOperator ⇑G.J →
    ∀ (h : ∀ (n : ℕ), PDEControl.Duality.EnergyEvolution G T (u n) (d n)),
      (∀ (n : ℕ), MeasureTheory.eLpNorm (u n) 2 (PDEControl.KdV.intervalMeasure T) ≤ ↑M) →
        (∀ (n : ℕ), MeasureTheory.eLpNorm (d n) 2 (PDEControl.KdV.intervalMeasure T) ≤ ↑N) →
          ∃ φ,
            StrictMono φ ∧
              ∃ g,
                Filter.Tendsto (fun n => G.J.compLp (MeasureTheory.MemLp.toLp (u (φ n)) (h (φ n)).left)) Filter.atTop
                  (nhds g)
```

## PDEControl.Duality.bounded_weakDerivative

Recover a bounded linear gradient from a bounded map of a Banach space into L² whose values all admit L² weak derivatives.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L257) · theorem

```lean
@PDEControl.Duality.bounded_weakDerivative : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [CompleteSpace E] {L : ℝ},
  0 < L →
    ∀ (A : E →L[ℝ] ↥(PDEControl.KdV.IntervalL2 L)),
      (∀ (x : E), ∃ b, PDEControl.KdV.HasIntervalWeakDeriv L ↑↑(A x) ↑↑b) →
        ∃ B, ∀ (x : E), PDEControl.KdV.HasIntervalWeakDeriv L ↑↑(A x) ↑↑(B x)
```

## PDEControl.Duality.bv_cell_approximation

Countably indexed measurable cells suffice even without a global measurability hypothesis on f.

[PDEControl.Duality.BVSampling](PDEControl/Duality/BVSampling.lean#L41) · theorem

```lean
@PDEControl.Duality.bv_cell_approximation : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {a b : ℝ} {f : ℝ → E},
  BoundedVariationOn f (Set.Ioo a b) →
    ∀ (cell : ℕ → ℝ → ℕ) (point : ℕ → ℕ → ℝ),
      (∀ (n : ℕ), Measurable (cell n)) →
        (∀ (n : ℕ), Set.MapsTo (point n ∘ cell n) (Set.Ioo a b) (Set.Ioo a b)) →
          (∀ x ∈ Set.Ioo a b, Filter.Tendsto (fun n => point n (cell n x)) Filter.atTop (nhds x)) →
            Filter.Tendsto (fun n => ∫ (x : ℝ) in Set.Ioo a b, Dist.dist (f (point n (cell n x))) (f x)) Filter.atTop
              (nhds 0)
```

## PDEControl.Duality.bv_midpoint_L1

Uniform midpoint reconstructions of finite-dimensional BV data converge in L1.

[PDEControl.Duality.MidpointSampling](PDEControl/Duality/MidpointSampling.lean#L41) · theorem

```lean
@PDEControl.Duality.bv_midpoint_L1 : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {f : ℝ → E},
  BoundedVariationOn f (Set.Ioo 0 1) →
    Filter.Tendsto
      (fun n => ∫ (x : ℝ) in Set.Ioo 0 1, Dist.dist (f (PDEControl.Duality.cellMidpoint n ⌊x * (↑n + 1)⌋₊)) (f x))
      Filter.atTop (nhds 0)
```

## PDEControl.Duality.bv_samples_L1

L1 convergence for arbitrary consistent samplers with measurable sampled values.

[PDEControl.Duality.BVSampling](PDEControl/Duality/BVSampling.lean#L21) · theorem

```lean
@PDEControl.Duality.bv_samples_L1 : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {a b : ℝ} {f : ℝ → E},
  BoundedVariationOn f (Set.Ioo a b) →
    ∀ (p : ℕ → ℝ → ℝ),
      (∀ (n : ℕ), Set.MapsTo (p n) (Set.Ioo a b) (Set.Ioo a b)) →
        (∀ x ∈ Set.Ioo a b, Filter.Tendsto (fun n => p n x) Filter.atTop (nhds x)) →
          (∀ (n : ℕ),
              MeasureTheory.AEStronglyMeasurable (f ∘ p n) (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioo a b))) →
            Filter.Tendsto (fun n => ∫ (x : ℝ) in Set.Ioo a b, Dist.dist (f (p n x)) (f x)) Filter.atTop (nhds 0)
```

## PDEControl.Duality.bv_samples_ae

Consistent sampling inside an open interval recovers BV data almost everywhere.

[PDEControl.Duality.BVSampling](PDEControl/Duality/BVSampling.lean#L13) · theorem

```lean
@PDEControl.Duality.bv_samples_ae : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {a b : ℝ} {f : ℝ → E},
  BoundedVariationOn f (Set.Ioo a b) →
    ∀ (p : ℕ → ℝ → ℝ),
      (∀ x ∈ Set.Ioo a b, Filter.Tendsto (fun n => p n x) Filter.atTop (nhds x)) →
        ∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioo a b),
          Filter.Tendsto (fun n => f (p n x)) Filter.atTop (nhds (f x))
```

## carleman_flux

Differentiate the energy flux in the conjugated scalar heat equation.

[PDEControl.Duality.Carleman](PDEControl/Duality/Carleman.lean#L13) · theorem

```lean
@PDEControl.Duality.carleman_flux : ∀ {φ p u : ℝ → ℝ} {t q v : ℝ} (lam : ℝ),
  HasDerivAt φ (p t) t →
    HasDerivAt p q t →
      HasDerivAt u v t →
        HasDerivAt (fun s => (lam - p s) * (Real.exp (φ s) * u s) ^ 2)
          (-q * (Real.exp (φ t) * u t) ^ 2 +
            (lam - p t) * (2 * (Real.exp (φ t) * u t) * (Real.exp (φ t) * p t * u t + Real.exp (φ t) * v)))
          t
```

## carleman_mode

Time Carleman estimate for a scalar heat mode with zero endpoint data.

[PDEControl.Duality.Carleman](PDEControl/Duality/Carleman.lean#L30) · theorem

```lean
@PDEControl.Duality.carleman_mode : ∀ {a b : ℝ},
  a ≤ b →
    ∀ (lam : ℝ) {φ p q u v : ℝ → ℝ},
      (∀ t ∈ Set.Icc a b, HasDerivAt φ (p t) t) →
        (∀ t ∈ Set.Icc a b, HasDerivAt p (q t) t) →
          (∀ t ∈ Set.Icc a b, HasDerivAt u (v t) t) →
            ContinuousOn q (Set.Icc a b) →
              ContinuousOn v (Set.Icc a b) →
                u a = 0 →
                  u b = 0 →
                    ∫ (t : ℝ) in a..b, q t * (Real.exp (φ t) * u t) ^ 2 ≤
                      ∫ (t : ℝ) in a..b, (Real.exp (φ t) * (v t + lam * u t)) ^ 2
```

## carleman_square

Pointwise Carleman inequality after retaining the signed flux derivative.

[PDEControl.Duality.Carleman](PDEControl/Duality/Carleman.lean#L24) · theorem

```lean
@PDEControl.Duality.carleman_square : ∀ (e u v p q lam : ℝ),
  q * (e * u) ^ 2 + (-q * (e * u) ^ 2 + (lam - p) * (2 * (e * u) * (e * p * u + e * v))) ≤ (e * (v + lam * u)) ^ 2
```

## PDEControl.Duality.cellMidpoint

Midpoint of cell k in a uniform partition of the unit interval into n+1 cells.

[PDEControl.Duality.MidpointSampling](PDEControl/Duality/MidpointSampling.lean#L14) · def

```lean
@PDEControl.Duality.cellMidpoint : ℕ → ℕ → ℝ
```

## PDEControl.Duality.characteristic_balance

The material derivative integrates to the endpoint difference along a characteristic.

[PDEControl.Duality.Characteristic](PDEControl/Duality/Characteristic.lean#L17) · theorem

```lean
@PDEControl.Duality.characteristic_balance : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {V : E × ℝ → E} {γ : ℝ → E × ℝ} {a b : ℝ},
  Continuous V →
    Continuous γ →
      (∀ t ∈ Set.uIcc a b, HasDerivAt γ (V (γ t), 1) t) →
        ∀ {φ : E × ℝ → ℝ},
          ContDiff ℝ 1 φ → ∫ (t : ℝ) in a..b, PDEControl.Duality.materialDerivative V φ (γ t) = φ (γ b) - φ (γ a)
```

## PDEControl.Duality.characteristic_transport

The occupation measure of a characteristic solves homogeneous conservative transport away from its endpoints.

[PDEControl.Duality.Characteristic](PDEControl/Duality/Characteristic.lean#L26) · theorem

```lean
@PDEControl.Duality.characteristic_transport : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {V : E × ℝ → E} {γ : ℝ → E × ℝ} {a b : ℝ} [inst_2 : MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {D : Set (E × ℝ)},
  a ≤ b →
    Continuous V →
      Continuous γ →
        (∀ t ∈ Set.uIcc a b, HasDerivAt γ (V (γ t), 1) t) →
          γ a ∉ D →
            γ b ∉ D →
              PDEControl.Duality.WeakTransport
                (MeasureTheory.Measure.map γ (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b))) D V 1 0
```

## PDEControl.Duality.compact_adjoint

The Hilbert adjoint of a compact real linear operator is compact.

[PDEControl.Duality.CompactRows](PDEControl/Duality/CompactRows.lean#L31) · theorem

```lean
@PDEControl.Duality.compact_adjoint : ∀ {V H : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  [inst_2 : CompleteSpace V] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H]
  {J : V →L[ℝ] H}, IsCompactOperator ⇑J → IsCompactOperator ⇑(ContinuousLinearMap.adjoint J)
```

## PDEControl.Duality.compact_ball

The image of a closed ball under a compact operator has compact closure.

[PDEControl.Duality.CompactRows](PDEControl/Duality/CompactRows.lean#L15) · theorem

```lean
@PDEControl.Duality.compact_ball : ∀ {V H : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] {J : V →L[ℝ] H},
  IsCompactOperator ⇑J → ∀ (r : ℝ), IsCompact (closure (⇑J '' Metric.closedBall 0 r))
```

## PDEControl.Duality.compact_rows

Find common compact sets for state and adjoint rows over compact operator families and unit inputs.

[PDEControl.Duality.CompactRows](PDEControl/Duality/CompactRows.lean#L68) · theorem

```lean
@PDEControl.Duality.compact_rows : ∀ {V H : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  [inst_2 : CompleteSpace V] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H]
  {J : V →L[ℝ] H},
  IsCompactOperator ⇑J →
    ∀ {A : Set (H →L[ℝ] H)} {B : Set (V →L[ℝ] H)},
      IsCompact A →
        IsCompact B →
          ∃ KH,
            IsCompact KH ∧
              ∃ KV,
                IsCompact KV ∧
                  ∀ T ∈ A, ∀ N ∈ B, ∀ (u : V), ‖u‖ ≤ 1 → T (J u) ∈ KH ∧ PDEControl.Duality.dualCoeff J N u ∈ KV
```

## PDEControl.Duality.complexH3_iff_components

Characterize a complex H³ jet by two real H³ jets.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L53) · theorem

```lean
@PDEControl.Duality.complexH3_iff_components : ∀ {L : ℝ} (v p q d : ℝ → ℂ),
  PDEControl.Duality.HasComplexH3WeakJet L v p q d ↔
    PDEControl.KdV.HasH3WeakJet L (Complex.re ∘ v) (Complex.re ∘ p) (Complex.re ∘ q) (Complex.re ∘ d) ∧
      PDEControl.KdV.HasH3WeakJet L (Complex.im ∘ v) (Complex.im ∘ p) (Complex.im ∘ q) (Complex.im ∘ d)
```

## PDEControl.Duality.complexPair

Pair a complex function with a real smooth test.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L14) · def

```lean
@PDEControl.Duality.complexPair : {L : ℝ} → PDEControl.KdV.SmoothInput L → (ℝ → ℂ) → ℂ
```

## PDEControl.Duality.complexSobolevGraph_iff_components

Equivalence of the real and imaginary Sobolev graph conditions with the complex graph including all three traces.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L98) · theorem

```lean
@PDEControl.Duality.complexSobolevGraph_iff_components : ∀ {L : ℝ} (x f : ↥(PDEControl.Duality.IntervalCL2 L)),
  PDEControl.Duality.SobolevKdVGraph L ((PDEControl.Duality.rePart L) x) ((PDEControl.Duality.rePart L) f) ∧
      PDEControl.Duality.SobolevKdVGraph L ((PDEControl.Duality.imPart L) x) ((PDEControl.Duality.imPart L) f) ↔
    PDEControl.Duality.ComplexSobolevKdVGraph L x f
```

## PDEControl.Duality.complexWeakDeriv_iff_components

Characterize the complex L² weak derivative by real and imaginary weak derivatives.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L32) · theorem

```lean
@PDEControl.Duality.complexWeakDeriv_iff_components : ∀ {L : ℝ} {u v : ℝ → ℂ},
  MeasureTheory.MemLp u 2 (PDEControl.KdV.intervalMeasure L) →
    MeasureTheory.MemLp v 2 (PDEControl.KdV.intervalMeasure L) →
      (PDEControl.Duality.HasIntervalComplexWeakDeriv L u v ↔
        (PDEControl.KdV.HasIntervalWeakDeriv L (fun x => (u x).re) fun x => (v x).re) ∧
          PDEControl.KdV.HasIntervalWeakDeriv L (fun x => (u x).im) fun x => (v x).im)
```

## PDEControl.Duality.conditionalEnergy

The conditional second moment of a real inner product space valued signal.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L16) · def

```lean
@PDEControl.Duality.conditionalEnergy : {Ω : Type u_1} →
  {H : Type u_2} →
    {m₀ : MeasurableSpace Ω} → [NormedAddCommGroup H] → MeasureTheory.Measure Ω → MeasurableSpace Ω → (Ω → H) → Ω → ℝ
```

## PDEControl.Duality.conditionalPairing

Conditional cross moment for two real inner product space valued signals.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L20) · def

```lean
@PDEControl.Duality.conditionalPairing : {Ω : Type u_1} →
  {H : Type u_2} →
    {m₀ : MeasurableSpace Ω} →
      [inst : NormedAddCommGroup H] →
        [InnerProductSpace ℝ H] → MeasureTheory.Measure Ω → MeasurableSpace Ω → (Ω → H) → (Ω → H) → Ω → ℝ
```

## PDEControl.Duality.conditional_adjoint

A deterministic control map moves across the conditional pairing by its Hilbert adjoint.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L93) · theorem

```lean
@PDEControl.Duality.conditional_adjoint : ∀ {Ω : Type u_1} {H : Type u_2} {m₀ : MeasurableSpace Ω}
  [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {G : Type u_3} [inst_2 : NormedAddCommGroup G]
  [inst_3 : InnerProductSpace ℝ G] [inst_4 : CompleteSpace H] [inst_5 : CompleteSpace G] (m : MeasurableSpace Ω)
  (μ : MeasureTheory.Measure Ω) (K : H →L[ℝ] G) (U : Ω → H) (Z : Ω → G),
  PDEControl.Duality.conditionalPairing μ m (⇑K ∘ U) Z =
    PDEControl.Duality.conditionalPairing μ m U (⇑(ContinuousLinearMap.adjoint K) ∘ Z)
```

## PDEControl.Duality.conditional_cross_transfer

Matching three conditional energies in two spaces transfers their cross moment.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L84) · theorem

```lean
@PDEControl.Duality.conditional_cross_transfer : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H}
  {G : Type u_3} [inst_2 : NormedAddCommGroup G] [inst_3 : InnerProductSpace ℝ G] {U V : Ω → G},
  MeasureTheory.MemLp X 2 μ →
    MeasureTheory.MemLp Y 2 μ →
      MeasureTheory.MemLp U 2 μ →
        MeasureTheory.MemLp V 2 μ →
          PDEControl.Duality.conditionalEnergy μ m (X + Y) =ᵐ[μ] PDEControl.Duality.conditionalEnergy μ m (U + V) →
            PDEControl.Duality.conditionalEnergy μ m X =ᵐ[μ] PDEControl.Duality.conditionalEnergy μ m U →
              PDEControl.Duality.conditionalEnergy μ m Y =ᵐ[μ] PDEControl.Duality.conditionalEnergy μ m V →
                PDEControl.Duality.conditionalPairing μ m X Y =ᵐ[μ] PDEControl.Duality.conditionalPairing μ m U V
```

## PDEControl.Duality.conditional_energy_add

The energy of a sum splits into two diagonal terms and the conditional interaction.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L53) · theorem

```lean
@PDEControl.Duality.conditional_energy_add : ∀ {Ω : Type u_1} {H : Type u_2} {m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H}
  (m : MeasurableSpace Ω),
  MeasureTheory.MemLp X 2 μ →
    MeasureTheory.MemLp Y 2 μ →
      PDEControl.Duality.conditionalEnergy μ m (X + Y) =ᵐ[μ] fun ω =>
        PDEControl.Duality.conditionalEnergy μ m X ω + PDEControl.Duality.conditionalEnergy μ m Y ω +
          2 * PDEControl.Duality.conditionalPairing μ m X Y ω
```

## PDEControl.Duality.conditional_energy_iff_events

Conditional energy can be tested by integration over finite past events.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L75) · theorem

```lean
@PDEControl.Duality.conditional_energy_iff_events : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] {X : Ω → H} (hm : m ≤ m₀)
  [MeasureTheory.SigmaFinite (μ.trim hm)],
  MeasureTheory.MemLp X 2 μ →
    ∀ {A : Ω → ℝ},
      MeasureTheory.Integrable A μ →
        AEStronglyMeasurable[m] A μ →
          (A =ᵐ[μ] PDEControl.Duality.conditionalEnergy μ m X ↔
            ∀ (s : Set Ω), MeasurableSet[m] s → μ s < ⊤ → ∫ (ω : Ω) in s, A ω ∂μ = ∫ (ω : Ω) in s, ‖X ω‖ ^ 2 ∂μ)
```

## PDEControl.Duality.conditional_equal_iff_events

Two integrable signals have the same conditional mean iff their past event integrals agree.

[PDEControl.Duality.ConditionalTests](PDEControl/Duality/ConditionalTests.lean#L26) · theorem

```lean
@PDEControl.Duality.conditional_equal_iff_events : ∀ {Ω : Type u_1} {E : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E] (hm : m ≤ m₀)
  [MeasureTheory.SigmaFinite (μ.trim hm)] {X Y : Ω → E},
  MeasureTheory.Integrable X μ →
    MeasureTheory.Integrable Y μ →
      (μ[X | m] =ᵐ[μ] μ[Y | m] ↔
        ∀ (s : Set Ω), MeasurableSet[m] s → μ s < ⊤ → ∫ (ω : Ω) in s, X ω ∂μ = ∫ (ω : Ω) in s, Y ω ∂μ)
```

## PDEControl.Duality.conditional_mean_iff_events

A past-measurable candidate is the conditional mean exactly when it passes all finite past event tests.

[PDEControl.Duality.ConditionalTests](PDEControl/Duality/ConditionalTests.lean#L14) · theorem

```lean
@PDEControl.Duality.conditional_mean_iff_events : ∀ {Ω : Type u_1} {E : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E] (hm : m ≤ m₀)
  [MeasureTheory.SigmaFinite (μ.trim hm)] {X Y : Ω → E},
  MeasureTheory.Integrable X μ →
    MeasureTheory.Integrable Y μ →
      AEStronglyMeasurable[m] Y μ →
        (Y =ᵐ[μ] μ[X | m] ↔ ∀ (s : Set Ω), MeasurableSet[m] s → μ s < ⊤ → ∫ (ω : Ω) in s, Y ω ∂μ = ∫ (ω : Ω) in s, X ω ∂μ)
```

## PDEControl.Duality.conditional_observation

A bounded linear observation preserves conditional equality.

[PDEControl.Duality.ConditionalTests](PDEControl/Duality/ConditionalTests.lean#L42) · theorem

```lean
@PDEControl.Duality.conditional_observation : ∀ {Ω : Type u_1} {E : Type u_2} {F : Type u_3} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E]
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) {X Y : Ω → E},
  MeasureTheory.Integrable X μ →
    MeasureTheory.Integrable Y μ → μ[X | m] =ᵐ[μ] μ[Y | m] → μ[⇑T ∘ X | m] =ᵐ[μ] μ[⇑T ∘ Y | m]
```

## PDEControl.Duality.conditional_orthogonal_restrict

Conditional orthogonality is preserved when the available information is reduced.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L100) · theorem

```lean
@PDEControl.Duality.conditional_orthogonal_restrict : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H}
  {n : MeasurableSpace Ω},
  n ≤ m →
    ∀ (hm : m ≤ m₀) [MeasureTheory.SigmaFinite (μ.trim hm)],
      PDEControl.Duality.conditionalPairing μ m X Y =ᵐ[μ] 0 → PDEControl.Duality.conditionalPairing μ n X Y =ᵐ[μ] 0
```

## PDEControl.Duality.conditional_pairing_from_moments

A prescribed triple of conditional square moments determines the conditional cross moment.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L45) · theorem

```lean
@PDEControl.Duality.conditional_pairing_from_moments : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H},
  MeasureTheory.MemLp X 2 μ →
    MeasureTheory.MemLp Y 2 μ →
      ∀ {A B C : Ω → ℝ},
        PDEControl.Duality.conditionalEnergy μ m (X + Y) =ᵐ[μ] A →
          PDEControl.Duality.conditionalEnergy μ m X =ᵐ[μ] B →
            PDEControl.Duality.conditionalEnergy μ m Y =ᵐ[μ] C →
              PDEControl.Duality.conditionalPairing μ m X Y =ᵐ[μ] fun ω => (A ω - B ω - C ω) / 2
```

## PDEControl.Duality.conditional_polarization

Recover the conditional inner product from the three conditional energies.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L24) · theorem

```lean
@PDEControl.Duality.conditional_polarization : ∀ {Ω : Type u_1} {H : Type u_2} {m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H}
  (m : MeasurableSpace Ω),
  MeasureTheory.MemLp X 2 μ →
    MeasureTheory.MemLp Y 2 μ →
      PDEControl.Duality.conditionalPairing μ m X Y =ᵐ[μ] fun ω =>
        (PDEControl.Duality.conditionalEnergy μ m (X + Y) ω - PDEControl.Duality.conditionalEnergy μ m X ω -
            PDEControl.Duality.conditionalEnergy μ m Y ω) /
          2
```

## PDEControl.Duality.conditional_pythagoras_iff

Conditional Pythagoras is equivalent to vanishing of the conditional inner product.

[PDEControl.Duality.ConditionalPolarization](PDEControl/Duality/ConditionalPolarization.lean#L61) · theorem

```lean
@PDEControl.Duality.conditional_pythagoras_iff : ∀ {Ω : Type u_1} {H : Type u_2} {m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H}
  (m : MeasurableSpace Ω),
  MeasureTheory.MemLp X 2 μ →
    MeasureTheory.MemLp Y 2 μ →
      (PDEControl.Duality.conditionalEnergy μ m (X + Y) =ᵐ[μ]
          PDEControl.Duality.conditionalEnergy μ m X + PDEControl.Duality.conditionalEnergy μ m Y ↔
        PDEControl.Duality.conditionalPairing μ m X Y =ᵐ[μ] 0)
```

## PDEControl.Duality.conditional_restrict

Conditional equality descends to a smaller information set.

[PDEControl.Duality.ConditionalTests](PDEControl/Duality/ConditionalTests.lean#L35) · theorem

```lean
@PDEControl.Duality.conditional_restrict : ∀ {Ω : Type u_1} {E : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E]
  {n : MeasurableSpace Ω},
  n ≤ m →
    ∀ (hm : m ≤ m₀) [MeasureTheory.SigmaFinite (μ.trim hm)] {X Y : Ω → E},
      μ[X | m] =ᵐ[μ] μ[Y | m] → μ[X | n] =ᵐ[μ] μ[Y | n]
```

## PDEControl.Duality.conditional_superposition

Finite superpositions preserve the conditional equality of integrable signals.

[PDEControl.Duality.ConditionalTests](PDEControl/Duality/ConditionalTests.lean#L49) · theorem

```lean
@PDEControl.Duality.conditional_superposition : ∀ {Ω : Type u_1} {E : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E]
  {ι : Type u_3} (s : Finset ι) (X Y : ι → Ω → E),
  (∀ i ∈ s, MeasureTheory.Integrable (X i) μ) →
    (∀ i ∈ s, MeasureTheory.Integrable (Y i) μ) →
      (∀ i ∈ s, μ[X i | m] =ᵐ[μ] μ[Y i | m]) → μ[∑ i ∈ s, X i | m] =ᵐ[μ] μ[∑ i ∈ s, Y i | m]
```

## continuousRangeFactor

Bundle the range factor as a bounded real linear map without closing the range.

[PDEControl.Duality.RangeFactor](PDEControl/Duality/RangeFactor.lean#L109) · def

```lean
@PDEControl.Duality.continuousRangeFactor : {E : Type u_1} →
  {H : Type u_2} →
    {U : Type u_3} →
      [inst : AddCommGroup E] →
        [inst_1 : Module ℝ E] →
          [inst_2 : NormedAddCommGroup H] →
            [inst_3 : InnerProductSpace ℝ H] →
              [inst_4 : NormedAddCommGroup U] →
                [inst_5 : InnerProductSpace ℝ U] →
                  (A : E →ₗ[ℝ] H) → (B : E →ₗ[ℝ] U) → (C : ℝ) → (∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) → ↥B.range →L[ℝ] H
```

## continuousRangeFactor_norm_le

Bound the operator norm of the continuous range factor by the observation constant.

[PDEControl.Duality.RangeFactor](PDEControl/Duality/RangeFactor.lean#L140) · theorem

```lean
@PDEControl.Duality.continuousRangeFactor_norm_le : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3}
  [inst : AddCommGroup E] [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  [inst_4 : NormedAddCommGroup U] [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ),
  0 ≤ C → ∀ (hobs : ∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖), ‖PDEControl.Duality.continuousRangeFactor A B C hobs‖ ≤ C
```

## continuousRangeFactor_on_image

Evaluate the continuous factor on the image of a test vector.

[PDEControl.Duality.RangeFactor](PDEControl/Duality/RangeFactor.lean#L123) · theorem

```lean
@PDEControl.Duality.continuousRangeFactor_on_image : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3}
  [inst : AddCommGroup E] [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  [inst_4 : NormedAddCommGroup U] [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ)
  (hobs : ∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) (φ : E),
  (PDEControl.Duality.continuousRangeFactor A B C hobs) (B.rangeRestrict φ) = A φ
```

## control_implies_observability

Recover observability from a uniform control bound without assuming completeness of U.

[PDEControl.Duality.Duality](PDEControl/Duality/Duality.lean#L62) · theorem

```lean
@PDEControl.Duality.control_implies_observability : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3}
  [inst : AddCommGroup E] [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  [inst_4 : NormedAddCommGroup U] [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ),
  0 ≤ C →
    (∀ (z : H), ∃ g, ‖g‖ ≤ C * ‖z‖ ∧ ∀ (φ : E), Inner.inner ℝ g (B φ) = -Inner.inner ℝ z (A φ)) →
      ∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖
```

## control_norm_minimal

The adjoint-range representative minimizes the norm among all controls for the same target.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L77) · theorem

```lean
@PDEControl.Duality.control_norm_minimal : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) {u v : U},
  u ∈ (↑(ContinuousLinearMap.adjoint K)).range.topologicalClosure → K v = K u → ‖u‖ ≤ ‖v‖
```

## control_pythagoras

A control in the closure of the adjoint range is orthogonal to all changes preserving its terminal state.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L64) · theorem

```lean
@PDEControl.Duality.control_pythagoras : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) {u v : U},
  u ∈ (↑(ContinuousLinearMap.adjoint K)).range.topologicalClosure → K v = K u → ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖v - u‖ ^ 2
```

## cylinder_mass

Integrate the squared section norms over an arbitrary sigma-finite base.

[PDEControl.Duality.CylinderTrace](PDEControl/Duality/CylinderTrace.lean#L13) · theorem

```lean
@PDEControl.Duality.cylinder_mass : ∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  [MeasureTheory.SigmaFinite μ] {L : ℝ} {u : X → ℝ → ℝ},
  MeasureTheory.MemLp (Function.uncurry u) 2 (μ.prod (PDEControl.KdV.intervalMeasure L)) →
    MeasureTheory.Integrable (fun x => PDEControl.Duality.intervalMass L (u x)) μ ∧
      ∫ (x : X), PDEControl.Duality.intervalMass L (u x) ∂μ =
        ∫ (z : X × ℝ), u z.1 z.2 ^ 2 ∂μ.prod (PDEControl.KdV.intervalMeasure L)
```

## cylinder_trace

Uniform L² slice and face estimate on a cylinder for continuous vertical Sobolev representatives.

[PDEControl.Duality.CylinderTrace](PDEControl/Duality/CylinderTrace.lean#L22) · theorem

```lean
@PDEControl.Duality.cylinder_trace : ∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  [MeasureTheory.SigmaFinite μ] {L : ℝ} {u v : X → ℝ → ℝ},
  0 < L →
    MeasureTheory.MemLp (Function.uncurry u) 2 (μ.prod (PDEControl.KdV.intervalMeasure L)) →
      MeasureTheory.MemLp (Function.uncurry v) 2 (μ.prod (PDEControl.KdV.intervalMeasure L)) →
        (∀ᵐ (x : X) ∂μ, ContinuousOn (u x) (Set.Icc 0 L) ∧ PDEControl.Duality.IntervalH1 L (u x) (v x)) →
          ∀ {t : ℝ},
            t ∈ Set.Icc 0 L →
              MeasureTheory.AEStronglyMeasurable (fun x => u x t) μ →
                MeasureTheory.MemLp (fun x => u x t) 2 μ ∧
                  ∫ (x : X), u x t ^ 2 ∂μ ≤
                    2 *
                      ((∫ (z : X × ℝ), u z.1 z.2 ^ 2 ∂μ.prod (PDEControl.KdV.intervalMeasure L)) / L +
                        L * ∫ (z : X × ℝ), v z.1 z.2 ^ 2 ∂μ.prod (PDEControl.KdV.intervalMeasure L))
```

## cylinder_trace_unique

Equality of classes on the product determines the traces even on the end faces.

[PDEControl.Duality.CylinderTrace](PDEControl/Duality/CylinderTrace.lean#L46) · theorem

```lean
@PDEControl.Duality.cylinder_trace_unique : ∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  {L : ℝ} {u v : X → ℝ → ℝ},
  0 < L →
    (∀ᵐ (x : X) ∂μ, ContinuousOn (u x) (Set.Icc 0 L)) →
      (∀ᵐ (x : X) ∂μ, ContinuousOn (v x) (Set.Icc 0 L)) →
        Function.uncurry u =ᵐ[μ.prod (PDEControl.KdV.intervalMeasure L)] Function.uncurry v →
          ∀ᵐ (x : X) ∂μ, Set.EqOn (u x) (v x) (Set.Icc 0 L)
```

## dirichletFlow

Free heat flow on the first N Dirichlet modes of (0,π).

[PDEControl.Duality.LocalHeat](PDEControl/Duality/LocalHeat.lean#L77) · def

```lean
@PDEControl.Duality.dirichletFlow : (N : ℕ) → ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
```

## PDEControl.Duality.dirichletSlice_iff

Characterize the Dirichlet constraint by a primitive equality and vanishing right trace.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L155) · theorem

```lean
@PDEControl.Duality.dirichletSlice_iff : ∀ {L : ℝ} (h : 0 ≤ L) (y g : ↥(PDEControl.KdV.IntervalL2 L)),
  PDEControl.Duality.DirichletSlice L y g ↔
    y = (PDEControl.Duality.primitiveCLM h) g ∧ (PDEControl.Duality.rightTraceCLM h) g = 0
```

## PDEControl.Duality.dirichletSlice_weak

A Dirichlet slice on a positive length interval has the prescribed weak gradient.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L88) · theorem

```lean
@PDEControl.Duality.dirichletSlice_weak : ∀ {L : ℝ},
  0 < L →
    ∀ {u p : ↥(PDEControl.KdV.IntervalL2 L)},
      PDEControl.Duality.DirichletSlice L u p → PDEControl.KdV.HasIntervalWeakDeriv L ↑↑u ↑↑p
```

## dirichletWave

Dirichlet eigenfunctions on (0,π), indexed from zero.

[PDEControl.Duality.IntervalSpectrum](PDEControl/Duality/IntervalSpectrum.lean#L15) · def

```lean
@PDEControl.Duality.dirichletWave : {N : ℕ} → Fin N → ℝ → ℝ
```

## dirichlet_eigenfunction

Each L² basis vector has a smooth representative with zero wall traces and eigenvalue (n+1)².

[PDEControl.Duality.HeatEigenfunctions](PDEControl/Duality/HeatEigenfunctions.lean#L10) · theorem

```lean
@PDEControl.Duality.dirichlet_eigenfunction : ∀ (n : ℕ),
  ∃ e,
    ↑↑(Papers.arxiv_2008_02094.sineBasis n) =ᵐ[MeasureTheory.MeasureSpace.volume.restrict (Set.Ioo 0 Real.pi)] e ∧
      ContDiff ℝ ⊤ e ∧ e 0 = 0 ∧ e Real.pi = 0 ∧ ∀ (x : ℝ), deriv (deriv e) x = -PDEControl.Duality.heatRate n * e x
```

## PDEControl.Duality.dirichlet_first_derivative

The closure definition of H₀¹ gives the usual first weak derivative.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L56) · theorem

```lean
@PDEControl.Duality.dirichlet_first_derivative : ∀ {L : ℝ} {u g : ↥(PDEControl.KdV.IntervalL2 L)},
  0 < L → PDEControl.Duality.DirichletGradient u g → PDEControl.KdV.HasIntervalWeakDeriv L ↑↑u ↑↑g
```

## PDEControl.Duality.dirichlet_gradient_unique

The gradient is uniquely determined by the Dirichlet state.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L94) · theorem

```lean
@PDEControl.Duality.dirichlet_gradient_unique : ∀ {L : ℝ} {u g : ↥(PDEControl.KdV.IntervalL2 L)},
  0 < L →
    ∀ {w : ↥(PDEControl.KdV.IntervalL2 L)},
      PDEControl.Duality.DirichletGradient u g → PDEControl.Duality.DirichletGradient u w → g = w
```

## PDEControl.Duality.dirichlet_linf_bound

Bound a Dirichlet slice almost everywhere by its gradient norm times the square root of the length.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L64) · theorem

```lean
@PDEControl.Duality.dirichlet_linf_bound : ∀ {L : ℝ} {y g : ↥(PDEControl.KdV.IntervalL2 L)},
  PDEControl.Duality.DirichletSlice L y g → ∀ᵐ (x : ℝ) ∂PDEControl.KdV.intervalMeasure L, |↑↑y x| ≤ √L * ‖g‖
```

## PDEControl.Duality.dirichlet_test

Compactly supported test functions belong to the Dirichlet graph.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L21) · theorem

```lean
@PDEControl.Duality.dirichlet_test : ∀ {L : ℝ} (φ : PDEControl.KdV.SmoothInput L),
  PDEControl.Duality.DirichletGradient (PDEControl.Duality.smoothControl φ)
    (PDEControl.Duality.smoothControl (PDEControl.KdV.testDerivative φ))
```

## PDEControl.Duality.dirichlet_test_extension

A continuous linear identity on test pairs extends to the energy graph.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L26) · theorem

```lean
@PDEControl.Duality.dirichlet_test_extension : ∀ {L : ℝ} {g f : ↥(PDEControl.KdV.IntervalL2 L)},
  (∀ (φ : PDEControl.KdV.SmoothInput L),
      Inner.inner ℝ (PDEControl.Duality.smoothControl (PDEControl.KdV.testDerivative φ)) g =
        Inner.inner ℝ (PDEControl.Duality.smoothControl φ) f) →
    ∀ {v w : ↥(PDEControl.KdV.IntervalL2 L)},
      PDEControl.Duality.DirichletGradient v w → Inner.inner ℝ w g = Inner.inner ℝ v f
```

## PDEControl.Duality.dirichlet_to_rod

The interval closure graph embeds into the heat rod graph with zero wall traces.

[PDEControl.Duality.RodDirichlet](PDEControl/Duality/RodDirichlet.lean#L18) · theorem

```lean
@PDEControl.Duality.dirichlet_to_rod : ∀ {u g : Papers.arxiv_2008_02094.HeatState},
  PDEControl.Duality.DirichletGradient u g → PDEControl.Duality.RodGradient u g
```

## domain_sobolev

Sobolev inequality for smooth fields supported in a bounded region in Euclidean space.

[PDEControl.Duality.DomainTrace](PDEControl/Duality/DomainTrace.lean#L38) · theorem

```lean
@PDEControl.Duality.domain_sobolev : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {F : Type u_1}
  [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [inst_2 : FiniteDimensional ℝ F] {f : NoSlip.NS.Space d → F},
  ContDiff ℝ 1 f →
    Function.support f ⊆ D →
      ∀ {p r : NNReal},
        1 ≤ p →
          p < ↑d →
            (↑p)⁻¹ - (↑d)⁻¹ ≤ (↑r)⁻¹ →
              Bornology.IsBounded D →
                MeasureTheory.eLpNorm f (↑r) MeasureTheory.MeasureSpace.volume ≤
                  ↑(MeasureTheory.eLpNormLESNormFDerivOfLeConst F MeasureTheory.MeasureSpace.volume D p r) *
                    MeasureTheory.eLpNorm (fderiv ℝ f) (↑p) MeasureTheory.MeasureSpace.volume
```

## PDEControl.Duality.dualCoeff

The symmetric sum of the two compositions with adjoints.

[PDEControl.Duality.CompactRows](PDEControl/Duality/CompactRows.lean#L60) · def

```lean
@PDEControl.Duality.dualCoeff : {V H : Type} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : InnerProductSpace ℝ V] →
      [CompleteSpace V] →
        [inst_3 : NormedAddCommGroup H] →
          [inst_4 : InnerProductSpace ℝ H] → [CompleteSpace H] → (V →L[ℝ] H) → (V →L[ℝ] H) → V → V
```

## PDEControl.Duality.dualCoeff_pair

Express the pairing of the symmetric coefficient by two cross terms.

[PDEControl.Duality.CompactRows](PDEControl/Duality/CompactRows.lean#L63) · theorem

```lean
@PDEControl.Duality.dualCoeff_pair : ∀ {V H : Type} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  [inst_2 : CompleteSpace V] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H]
  (J N : V →L[ℝ] H) (u v : V),
  Inner.inner ℝ (PDEControl.Duality.dualCoeff J N u) v = Inner.inner ℝ (N u) (J v) + Inner.inner ℝ (J u) (N v)
```

## dual_norm_bound

Estimate the norm of a vector in the closure of a test set using only pairings on that set.

[PDEControl.Duality.TestDual](PDEControl/Duality/TestDual.lean#L34) · theorem

```lean
@PDEControl.Duality.dual_norm_bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  {R : Set H} {z : H}, z ∈ closure R → ∀ {C : ℝ}, 0 ≤ C → (∀ φ ∈ R, |Inner.inner ℝ z φ| ≤ C * ‖φ‖) → ‖z‖ ≤ C
```

## dual_pair_mem

Pairing a square integrable dual forcing with a fixed vector preserves integrability.

[PDEControl.Duality.DualEvolution](PDEControl/Duality/DualEvolution.lean#L18) · theorem

```lean
@PDEControl.Duality.dual_pair_mem : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {T : ℝ}
  {d : ℝ → V →L[ℝ] ℝ},
  MeasureTheory.MemLp d 2 (PDEControl.KdV.intervalMeasure T) →
    ∀ (v : V), MeasureTheory.MemLp (fun t => (d t) v) 2 (PDEControl.KdV.intervalMeasure T)
```

## dual_tests_iff

Under L² integrability, scalar distributional tests against every vector are equivalent to the vector distributional derivative in the strong dual.

[PDEControl.Duality.VectorTests](PDEControl/Duality/VectorTests.lean#L15) · theorem

```lean
@PDEControl.Duality.dual_tests_iff : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] {T : ℝ}
  {y d : ℝ → StrongDual ℝ V},
  MeasureTheory.MemLp y 2 (PDEControl.KdV.intervalMeasure T) →
    MeasureTheory.MemLp d 2 (PDEControl.KdV.intervalMeasure T) →
      ((∀ (v : V), PDEControl.KdV.HasIntervalWeakDeriv T (fun t => (y t) v) fun t => (d t) v) ↔
        TauCeti.HasWeakLineDerivOn MeasureTheory.MeasureSpace.volume (PDEControl.KdV.intervalOpen T) y d 1)
```

## endpoint_unique

Two continuous endpoint operators agreeing on the core agree everywhere.

[PDEControl.Duality.Admissible](PDEControl/Duality/Admissible.lean#L18) · theorem

```lean
@PDEControl.Duality.endpoint_unique : ∀ {U : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup U]
  [inst_1 : NormedSpace ℝ U] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H] (D : Submodule ℝ U),
  DenseRange ⇑D.subtypeL → ∀ {K L : U →L[ℝ] H}, (∀ (u : ↥D), K ↑u = L ↑u) → K = L
```

## PDEControl.Duality.energyConstraints

Linear residual for spatial reconstruction and the right boundary condition.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L16) · def

```lean
@PDEControl.Duality.energyConstraints : {L T : ℝ} →
  0 ≤ L →
    0 ≤ T → PDEControl.Duality.EnergyPair L T →L[ℝ] ↥(PDEControl.Duality.MixedL2 T L) × ↥(PDEControl.KdV.IntervalL2 T)
```

## PDEControl.Duality.energyCurve

Extend the continuous state component by constant endpoint values.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L100) · def

```lean
@PDEControl.Duality.energyCurve : {L T : ℝ} →
  {hL : 0 ≤ L} → {hT : 0 ≤ T} → ↥(PDEControl.Duality.EnergyBanach hL hT) → ℝ → ↥(PDEControl.KdV.IntervalL2 L)
```

## PDEControl.Duality.energyCurve_continuous

The extended state trajectory is continuous.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L116) · theorem

```lean
@PDEControl.Duality.energyCurve_continuous : ∀ {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T}
  (u : ↥(PDEControl.Duality.EnergyBanach hL hT)), Continuous (PDEControl.Duality.energyCurve u)
```

## PDEControl.Duality.energyPair_iff

Characterize the energy kernel by Dirichlet slices at almost every time.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L29) · theorem

```lean
@PDEControl.Duality.energyPair_iff : ∀ {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (a : PDEControl.Duality.EnergyPair L T),
  a ∈ (↑(PDEControl.Duality.energyConstraints hL hT)).ker ↔
    ∀ᵐ (t : ℝ) ∂PDEControl.KdV.intervalMeasure T,
      PDEControl.Duality.DirichletSlice L (PDEControl.Duality.flattenProfile hT a.1 t) (↑↑a.2 t)
```

## PDEControl.Duality.energyPaperNorm

Sum of the continuous state norm and the combined space-time norm.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L63) · def

```lean
@PDEControl.Duality.energyPaperNorm : {L T : ℝ} → 0 ≤ T → PDEControl.Duality.EnergyPair L T → ℝ
```

## energyResidual

Reconstruction and boundary residuals for a trajectory and its L² auxiliary field.

[PDEControl.Duality.EnergySpace](PDEControl/Duality/EnergySpace.lean#L15) · def

```lean
@PDEControl.Duality.energyResidual : {X : Type u_1} →
  {H : Type u_2} →
    {V : Type u_3} →
      {Z : Type u_4} →
        [inst : NormedAddCommGroup X] →
          [inst_1 : NormedSpace ℝ X] →
            [inst_2 : NormedAddCommGroup H] →
              [inst_3 : NormedSpace ℝ H] →
                [inst_4 : NormedAddCommGroup V] →
                  [inst_5 : NormedSpace ℝ V] →
                    [inst_6 : NormedAddCommGroup Z] →
                      [inst_7 : NormedSpace ℝ Z] →
                        {μ : MeasureTheory.Measure ℝ} →
                          (X →L[ℝ] ↥(MeasureTheory.Lp H 2 μ)) →
                            (V →L[ℝ] H) →
                              (V →L[ℝ] Z) →
                                X × ↥(MeasureTheory.Lp V 2 μ) →L[ℝ]
                                  ↥(MeasureTheory.Lp H 2 μ) × ↥(MeasureTheory.Lp Z 2 μ)
```

## energySpace

The energy space consists of pairs satisfying both constraints.

[PDEControl.Duality.EnergySpace](PDEControl/Duality/EnergySpace.lean#L21) · def

```lean
@PDEControl.Duality.energySpace : {X : Type u_1} →
  {H : Type u_2} →
    {V : Type u_3} →
      {Z : Type u_4} →
        [inst : NormedAddCommGroup X] →
          [inst_1 : NormedSpace ℝ X] →
            [inst_2 : NormedAddCommGroup H] →
              [inst_3 : NormedSpace ℝ H] →
                [inst_4 : NormedAddCommGroup V] →
                  [inst_5 : NormedSpace ℝ V] →
                    [inst_6 : NormedAddCommGroup Z] →
                      [inst_7 : NormedSpace ℝ Z] →
                        {μ : MeasureTheory.Measure ℝ} →
                          (X →L[ℝ] ↥(MeasureTheory.Lp H 2 μ)) →
                            (V →L[ℝ] H) → (V →L[ℝ] Z) → Submodule ℝ (X × ↥(MeasureTheory.Lp V 2 μ))
```

## energy_closed

The energy space is closed in the product norm.

[PDEControl.Duality.EnergySpace](PDEControl/Duality/EnergySpace.lean#L24) · theorem

```lean
@PDEControl.Duality.energy_closed : ∀ {X : Type u_1} {H : Type u_2} {V : Type u_3} {Z : Type u_4}
  [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H]
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : NormedAddCommGroup Z] [inst_7 : NormedSpace ℝ Z]
  {μ : MeasureTheory.Measure ℝ} (J : X →L[ℝ] ↥(MeasureTheory.Lp H 2 μ)) (P : V →L[ℝ] H) (B : V →L[ℝ] Z),
  IsClosed ↑(PDEControl.Duality.energySpace J P B)
```

## energy_complete

Completeness of the constrained energy space.

[PDEControl.Duality.EnergySpace](PDEControl/Duality/EnergySpace.lean#L28) · theorem

```lean
@PDEControl.Duality.energy_complete : ∀ {X : Type u_1} {H : Type u_2} {V : Type u_3} {Z : Type u_4}
  [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H]
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : NormedAddCommGroup Z] [inst_7 : NormedSpace ℝ Z]
  {μ : MeasureTheory.Measure ℝ} (J : X →L[ℝ] ↥(MeasureTheory.Lp H 2 μ)) (P : V →L[ℝ] H) (B : V →L[ℝ] Z)
  [CompleteSpace X] [CompleteSpace V], CompleteSpace ↥(PDEControl.Duality.energySpace J P B)
```

## energy_field_unique

Injectivity on the zero-trace subspace makes the auxiliary field unique.

[PDEControl.Duality.EnergySpace](PDEControl/Duality/EnergySpace.lean#L64) · theorem

```lean
@PDEControl.Duality.energy_field_unique : ∀ {X : Type u_1} {H : Type u_2} {V : Type u_3} {Z : Type u_4}
  [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H]
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : NormedAddCommGroup Z] [inst_7 : NormedSpace ℝ Z]
  {μ : MeasureTheory.Measure ℝ} (J : X →L[ℝ] ↥(MeasureTheory.Lp H 2 μ)) (P : V →L[ℝ] H) (B : V →L[ℝ] Z),
  Set.InjOn ⇑P ↑(↑B).ker →
    ∀ {x : X} {g h : ↥(MeasureTheory.Lp V 2 μ)},
      (x, g) ∈ PDEControl.Duality.energySpace J P B → (x, h) ∈ PDEControl.Duality.energySpace J P B → g = h
```

## energy_iff

Characterize energy pairs by reconstruction and zero trace almost everywhere.

[PDEControl.Duality.EnergySpace](PDEControl/Duality/EnergySpace.lean#L33) · theorem

```lean
@PDEControl.Duality.energy_iff : ∀ {X : Type u_1} {H : Type u_2} {V : Type u_3} {Z : Type u_4}
  [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H]
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : NormedAddCommGroup Z] [inst_7 : NormedSpace ℝ Z]
  {μ : MeasureTheory.Measure ℝ} (J : X →L[ℝ] ↥(MeasureTheory.Lp H 2 μ)) (P : V →L[ℝ] H) (B : V →L[ℝ] Z) (x : X)
  (g : ↥(MeasureTheory.Lp V 2 μ)),
  (x, g) ∈ PDEControl.Duality.energySpace J P B ↔ ∀ᵐ (t : ℝ) ∂μ, ↑↑(J x) t = P (↑↑g t) ∧ B (↑↑g t) = 0
```

## energy_limit

A strong limit of admissible pairs preserves the two almost everywhere constraints.

[PDEControl.Duality.EnergySpace](PDEControl/Duality/EnergySpace.lean#L56) · theorem

```lean
@PDEControl.Duality.energy_limit : ∀ {X : Type u_1} {H : Type u_2} {V : Type u_3} {Z : Type u_4}
  [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H]
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : NormedAddCommGroup Z] [inst_7 : NormedSpace ℝ Z]
  {μ : MeasureTheory.Measure ℝ} (J : X →L[ℝ] ↥(MeasureTheory.Lp H 2 μ)) (P : V →L[ℝ] H) (B : V →L[ℝ] Z) {x : X}
  {g : ↥(MeasureTheory.Lp V 2 μ)} {z : ℕ → X × ↥(MeasureTheory.Lp V 2 μ)},
  Filter.Tendsto z Filter.atTop (nhds (x, g)) →
    (∀ (n : ℕ), ∀ᵐ (t : ℝ) ∂μ, ↑↑(J (z n).1) t = P (↑↑(z n).2 t) ∧ B (↑↑(z n).2 t) = 0) →
      ∀ᵐ (t : ℝ) ∂μ, ↑↑(J x) t = P (↑↑g t) ∧ B (↑↑g t) = 0
```

## PDEControl.Duality.energy_norm_compare

Compare the product norm with the energy sum norm.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L66) · theorem

```lean
@PDEControl.Duality.energy_norm_compare : ∀ {L T : ℝ} (hT : 0 ≤ T) (a : PDEControl.Duality.EnergyPair L T),
  ‖a‖ ≤ PDEControl.Duality.energyPaperNorm hT a ∧
    PDEControl.Duality.energyPaperNorm hT a ≤ (2 + ‖PDEControl.Duality.profileToLp hT‖) * ‖a‖
```

## PDEControl.Duality.energy_slice_h1

Every energy pair satisfies the library interval H¹ condition almost everywhere in time on a positive length spatial interval.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L173) · theorem

```lean
@PDEControl.Duality.energy_slice_h1 : ∀ {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
  (u : ↥(PDEControl.Duality.EnergyBanach (LT.lt.le hL) hT)),
  ∀ᵐ (t : ℝ) ∂PDEControl.KdV.intervalMeasure T,
    PDEControl.Duality.IntervalH1 L ↑↑(PDEControl.Duality.energyCurve u t) ↑↑(↑↑(↑u).2 t)
```

## PDEControl.Duality.energy_time_slice

Given an energy class time derivative and compatible initial data, reconstruct every Dirichlet slice and identify the gradient almost everywhere.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L119) · theorem

```lean
@PDEControl.Duality.energy_time_slice : ∀ {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
  (u v : ↥(PDEControl.Duality.EnergyBanach (LT.lt.le hL) hT)) (p₀ : ↥(PDEControl.KdV.IntervalL2 L)),
  PDEControl.Duality.DirichletSlice L (PDEControl.Duality.energyCurve u 0) p₀ →
    (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (PDEControl.Duality.energyCurve u) (PDEControl.Duality.energyCurve v t) (Set.Icc 0 T) t) →
      (∀ t ∈ Set.Icc 0 T,
          PDEControl.Duality.DirichletSlice L (PDEControl.Duality.energyCurve u t)
            (PDEControl.Duality.timeIntegratedGradient v p₀ t)) ∧
        ↑↑(↑u).2 =ᵐ[PDEControl.KdV.intervalMeasure T] PDEControl.Duality.timeIntegratedGradient v p₀
```

## energy_vector_tests

The scalar energy evolution criterion supplies exactly the vector time derivative needed in both Lions–Magenes and Aubin–Lions.

[PDEControl.Duality.VectorTests](PDEControl/Duality/VectorTests.lean#L48) · theorem

```lean
@PDEControl.Duality.energy_vector_tests : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] {T : ℝ}
  {G : PDEControl.Duality.GelfandTriple V H} {u : ℝ → V} {d : ℝ → StrongDual ℝ V},
  PDEControl.Duality.EnergyEvolution G T u d →
    TauCeti.HasWeakLineDerivOn MeasureTheory.MeasureSpace.volume (PDEControl.KdV.intervalOpen T)
      (fun t => G.J.gelfandDual (G.J (u t))) d 1
```

## equal_observation_equal_initial

Equal observations give equal images under A.

[PDEControl.Duality.RangeFactor](PDEControl/Duality/RangeFactor.lean#L40) · theorem

```lean
@PDEControl.Duality.equal_observation_equal_initial : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3}
  [inst : AddCommGroup E] [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  [inst_4 : NormedAddCommGroup U] [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ),
  (∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) → ∀ (φ ψ : E), B φ = B ψ → A φ = A ψ
```

## PDEControl.Duality.evalEnergy

Bounded evaluation of the state at a given time.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L57) · def

```lean
@PDEControl.Duality.evalEnergy : {L T : ℝ} →
  (hL : 0 ≤ L) →
    (hT : 0 ≤ T) → ↑(Set.Icc 0 T) → ↥(PDEControl.Duality.EnergyBanach hL hT) →L[ℝ] ↥(PDEControl.KdV.IntervalL2 L)
```

## evolution

The evolution generated by the bounded operator −A.

[PDEControl.Duality.Semigroup](PDEControl/Duality/Semigroup.lean#L16) · def

```lean
@PDEControl.Duality.evolution : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → (H →L[ℝ] H) → ℝ → H →L[ℝ] H
```

## evolution_add

The operator exponential satisfies the semigroup law.

[PDEControl.Duality.Semigroup](PDEControl/Duality/Semigroup.lean#L23) · theorem

```lean
@PDEControl.Duality.evolution_add : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  [CompleteSpace H] (A : H →L[ℝ] H) (s t : ℝ) (x : H),
  (PDEControl.Duality.evolution A (s + t)) x = (PDEControl.Duality.evolution A s) ((PDEControl.Duality.evolution A t) x)
```

## evolution_contraction

Contractive semigroup estimate for a bounded accretive operator.

[PDEControl.Duality.Semigroup](PDEControl/Duality/Semigroup.lean#L46) · theorem

```lean
@PDEControl.Duality.evolution_contraction : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H),
  (∀ (x : H), 0 ≤ Inner.inner ℝ (A x) x) → ∀ {t : ℝ}, 0 ≤ t → ∀ (x : H), ‖(PDEControl.Duality.evolution A t) x‖ ≤ ‖x‖
```

## evolution_deriv

Strong derivative of an orbit for a bounded generator.

[PDEControl.Duality.Semigroup](PDEControl/Duality/Semigroup.lean#L31) · theorem

```lean
@PDEControl.Duality.evolution_deriv : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  [CompleteSpace H] (A : H →L[ℝ] H) (t : ℝ) (x : H),
  HasDerivAt (fun s => (PDEControl.Duality.evolution A s) x) (-A ((PDEControl.Duality.evolution A t) x)) t
```

## evolution_energy

Accretivity makes the squared norm of each orbit nonincreasing.

[PDEControl.Duality.Semigroup](PDEControl/Duality/Semigroup.lean#L37) · theorem

```lean
@PDEControl.Duality.evolution_energy : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  [CompleteSpace H] (A : H →L[ℝ] H),
  (∀ (x : H), 0 ≤ Inner.inner ℝ (A x) x) → ∀ (x : H), Antitone fun t => ‖(PDEControl.Duality.evolution A t) x‖ ^ 2
```

## evolution_zero

The orbit starts at the prescribed initial state.

[PDEControl.Duality.Semigroup](PDEControl/Duality/Semigroup.lean#L20) · theorem

```lean
@PDEControl.Duality.evolution_zero : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  (A : H →L[ℝ] H) (x : H), (PDEControl.Duality.evolution A 0) x = x
```

## exact_control_iff_observability

Exact reachability with a uniform cost bound is equivalent to a lower bound on observation.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L48) · theorem

```lean
@PDEControl.Duality.exact_control_iff_observability : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) {C : ℝ},
  0 ≤ C → ((∀ (x : X), ∃ u, ‖u‖ ≤ C * ‖x‖ ∧ K u = x) ↔ ∀ (φ : X), ‖φ‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) φ‖)
```

## exists_extended_control_functional

Use Hahn–Banach to extend the functional to the entire control space with the same bound.

[PDEControl.Duality.ObservationFunctional](PDEControl/Duality/ObservationFunctional.lean#L114) · theorem

```lean
@PDEControl.Duality.exists_extended_control_functional : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3}
  [inst : AddCommGroup E] [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  [inst_4 : NormedAddCommGroup U] [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ),
  0 ≤ C → (∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) → ∀ (z : H), ∃ L, ‖L‖ ≤ C * ‖z‖ ∧ ∀ (φ : E), L (B φ) = -Inner.inner ℝ z (A φ)
```

## finite_observation_bound

Bounded inverse on the observed range of an injective finite-dimensional map.

[PDEControl.Duality.LocalHeat](PDEControl/Duality/LocalHeat.lean#L42) · theorem

```lean
@PDEControl.Duality.finite_observation_bound : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F]
  (B : E →L[ℝ] F), Function.Injective ⇑B → ∃ C, 0 ≤ C ∧ ∀ (c : E), ‖c‖ ≤ C * ‖B c‖
```

## PDEControl.Duality.flattenProfile

Extend a continuous profile by clamping its argument to the segment.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L75) · def

```lean
@PDEControl.Duality.flattenProfile : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → {L : ℝ} → 0 ≤ L → PDEControl.Duality.OnSegment L E → ℝ → E
```

## PDEControl.Duality.flux_test_balance

A compactly supported test absorbs both terms of the directional integration by parts identity.

[PDEControl.Duality.TransportFlux](PDEControl/Duality/TransportFlux.lean#L10) · theorem

```lean
@PDEControl.Duality.flux_test_balance : ∀ {u φ : ℝ × ℝ → ℝ},
  ContDiff ℝ 1 u →
    ContDiff ℝ 1 φ →
      HasCompactSupport φ →
        ∀ (v : ℝ × ℝ),
          have r := fun z => u z * (fderiv ℝ φ z) v + (fderiv ℝ u z) v * φ z;
          MeasureTheory.Integrable r MeasureTheory.MeasureSpace.volume ∧ ∫ (z : ℝ × ℝ), r z = 0
```

## greenTrace

Green boundary pairing for one coordinate derivative against a smooth scalar test.

[PDEControl.Duality.DomainTrace](PDEControl/Duality/DomainTrace.lean#L13) · def

```lean
@PDEControl.Duality.greenTrace : {d : ℕ} →
  {D : Set (NoSlip.NS.Space d)} →
    {φ : NoSlip.NS.Space d → ℝ} →
      NoSlip.NS.ScalarTest φ → Fin d → NoSlip.NS.Space d → ↥(NoSlip.NS.Field D) → NoSlip.NS.Grad D → ℝ
```

## green_trace_bound

The weak boundary pairing is bounded by the two graph norms for fixed test data.

[PDEControl.Duality.DomainTrace](PDEControl/Duality/DomainTrace.lean#L19) · theorem

```lean
@PDEControl.Duality.green_trace_bound : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {φ : NoSlip.NS.Space d → ℝ}
  (h : NoSlip.NS.ScalarTest φ) (i : Fin d) (w : NoSlip.NS.Space d) (u : ↥(NoSlip.NS.Field D)) (q : NoSlip.NS.Grad D),
  |PDEControl.Duality.greenTrace h i w u q| ≤
    ‖NoSlip.NS.probe (NoSlip.NS.ScalarTest.partialWeight h i) w D‖ * ‖u‖ +
      ‖NoSlip.NS.probe
            (have this := ⟨ContDiff.continuous h.left, h.right⟩;
            this)
            w D‖ *
        ‖q i‖
```

## green_trace_interior

Interior tests give no boundary contribution for a free Sobolev field.

[PDEControl.Duality.DomainTrace](PDEControl/Duality/DomainTrace.lean#L26) · theorem

```lean
@PDEControl.Duality.green_trace_interior : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {u : ↥(NoSlip.NS.Field D)}
  {q : NoSlip.NS.Grad D},
  NoSlip.NS.Sobolev u q →
    ∀ {φ : NoSlip.NS.Space d → ℝ} (h : NoSlip.NS.ScalarTest φ),
      tsupport φ ⊆ D → ∀ (i : Fin d) (w : NoSlip.NS.Space d), PDEControl.Duality.greenTrace h i w u q = 0
```

## green_trace_kernel

Vanishing of every ambient boundary pairing characterizes the zero extension graph.

[PDEControl.Duality.DomainTrace](PDEControl/Duality/DomainTrace.lean#L31) · theorem

```lean
@PDEControl.Duality.green_trace_kernel : ∀ {d : ℕ} {D : Set (NoSlip.NS.Space d)} {u : ↥(NoSlip.NS.Field D)}
  {q : NoSlip.NS.Grad D},
  NoSlip.NS.Dirichlet u q ↔
    ∀ (φ : NoSlip.NS.Space d → ℝ) (h : NoSlip.NS.ScalarTest φ) (i : Fin d) (w : NoSlip.NS.Space d),
      PDEControl.Duality.greenTrace h i w u q = 0
```

## heatPath

Mild heat trajectory for an additive source in physical space.

[PDEControl.Duality.InteriorHeat](PDEControl/Duality/InteriorHeat.lean#L14) · def

```lean
@PDEControl.Duality.heatPath : Papers.arxiv_2008_02094.HeatState →
  (ℝ → Papers.arxiv_2008_02094.HeatState) → ℝ → Papers.arxiv_2008_02094.HeatState
```

## heatRate

Eigenvalue for the (n+1)-st Dirichlet wave on (0,π).

[PDEControl.Duality.HeatMoments](PDEControl/Duality/HeatMoments.lean#L11) · def

```lean
@PDEControl.Duality.heatRate : ℕ → ℝ
```

## heatSensor

Observation in L² of a compact sensor set with a finite measure.

[PDEControl.Duality.LocalHeat](PDEControl/Duality/LocalHeat.lean#L23) · def

```lean
@PDEControl.Duality.heatSensor : {Ω : Type u_1} →
  [inst : TopologicalSpace Ω] →
    [CompactSpace Ω] →
      [inst_2 : MeasurableSpace Ω] →
        [BorelSpace Ω] →
          (μ : MeasureTheory.Measure Ω) →
            [MeasureTheory.IsFiniteMeasure μ] →
              C(Ω, ℝ) → C(Ω, ℝ) → (N : ℕ) → EuclideanSpace ℝ (Fin N) →L[ℝ] ↥(MeasureTheory.Lp ℝ 2 μ)
```

## heatTrace

Finite Dirichlet heat observation at position x and elapsed adjoint time t.

[PDEControl.Duality.LocalHeat](PDEControl/Duality/LocalHeat.lean#L16) · def

```lean
@PDEControl.Duality.heatTrace : {Ω : Type u_1} →
  [inst : TopologicalSpace Ω] → C(Ω, ℝ) → C(Ω, ℝ) → (N : ℕ) → EuclideanSpace ℝ (Fin N) →ₗ[ℝ] C(Ω, ℝ)
```

## heatWeight

Heat multiplier, with identity extension for negative times.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L15) · def

```lean
@PDEControl.Duality.heatWeight : ℝ → ℕ → ℝ
```

## heat_carleman_sum

A time Carleman estimate for any finite spectral truncation, independent of the cutoff.

[PDEControl.Duality.Carleman](PDEControl/Duality/Carleman.lean#L77) · theorem

```lean
@PDEControl.Duality.heat_carleman_sum : ∀ {ι : Type u_1} (I : Finset ι) {a b : ℝ},
  a ≤ b →
    ∀ (lam : ι → ℝ) (s : ℝ) (u v : ι → ℝ → ℝ),
      (∀ i ∈ I, ∀ t ∈ Set.Icc a b, HasDerivAt (u i) (v i t) t) →
        (∀ i ∈ I, ContinuousOn (v i) (Set.Icc a b)) →
          (∀ i ∈ I, u i a = 0) →
            (∀ i ∈ I, u i b = 0) →
              ∑ i ∈ I, ∫ (t : ℝ) in a..b, 2 * s * (Real.exp (s * t ^ 2) * u i t) ^ 2 ≤
                ∑ i ∈ I, ∫ (t : ℝ) in a..b, (Real.exp (s * t ^ 2) * (v i t + lam i * u i t)) ^ 2
```

## heat_change_time

Affine time change with a waiting interval for a causal function.

[PDEControl.Duality.HeatMoments](PDEControl/Duality/HeatMoments.lean#L14) · theorem

```lean
@PDEControl.Duality.heat_change_time : ∀ {T p : ℝ},
  0 < T →
    0 < p →
      ∀ (f : ℝ → ℝ),
        Continuous f →
          (∀ t < 0, f t = 0) →
            ∫ (t : ℝ) in Set.Ioc 0 T, f (t / p + -(T / (2 * p))) = p * ∫ (s : ℝ) in Set.Icc 0 (T / (2 * p)), f s
```

## heat_dyadic_cost

An exponential spectral cost fits the dyadic weight when A dominates twice the growth rate plus log 8.

[PDEControl.Duality.LebeauRobbiano](PDEControl/Duality/LebeauRobbiano.lean#L96) · theorem

```lean
@PDEControl.Duality.heat_dyadic_cost : ∀ {A c : ℝ},
  Real.log 8 + 2 * c ≤ A → ∀ (n : ℕ), 8 * Real.exp (c * 2 ^ n) ^ 2 ≤ Real.exp (A * 2 ^ n)
```

## heat_dyadic_gap

A dyadic time mesh and quadratic cutoff growth give the required high frequency exponent.

[PDEControl.Duality.LebeauRobbiano](PDEControl/Duality/LebeauRobbiano.lean#L106) · theorem

```lean
@PDEControl.Duality.heat_dyadic_gap : ∀ {T A r : ℝ},
  0 < T → ∀ (n : ℕ), 2 * A / T * 4 ^ n ≤ r → A * 2 ^ n ≤ T / 2 ^ (n + 1) * r
```

## heat_dyadic_time

Dyadic observation windows exhaust the specified horizon.

[PDEControl.Duality.LebeauRobbiano](PDEControl/Duality/LebeauRobbiano.lean#L114) · theorem

```lean
@PDEControl.Duality.heat_dyadic_time : ∀ (T : ℝ) (N : ℕ), ∑ n ∈ Finset.range N, T / 2 ^ (n + 1) = T - T / 2 ^ N
```

## heat_mode_carleman

Quadratic phase with explicit gain for any real spectral rate.

[PDEControl.Duality.Carleman](PDEControl/Duality/Carleman.lean#L63) · theorem

```lean
@PDEControl.Duality.heat_mode_carleman : ∀ {a b : ℝ},
  a ≤ b →
    ∀ (lam s : ℝ) {u v : ℝ → ℝ},
      (∀ t ∈ Set.Icc a b, HasDerivAt u (v t) t) →
        ContinuousOn v (Set.Icc a b) →
          u a = 0 →
            u b = 0 →
              ∫ (t : ℝ) in a..b, 2 * s * (Real.exp (s * t ^ 2) * u t) ^ 2 ≤
                ∫ (t : ℝ) in a..b, (Real.exp (s * t ^ 2) * (v t + lam * u t)) ^ 2
```

## heat_null_control

Convert spectral bounds for adjoint trajectories into a linear minimum norm null controller.

[PDEControl.Duality.LebeauRobbiano](PDEControl/Duality/LebeauRobbiano.lean#L128) · theorem

```lean
@PDEControl.Duality.heat_null_control : ∀ {H : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] {ι : Type u_3}
  [DecidableEq ι] {X : Type u_4} {U : Type u_5} [inst_5 : NormedAddCommGroup X] [inst_6 : InnerProductSpace ℝ X]
  [inst_7 : CompleteSpace X] [inst_8 : NormedAddCommGroup U] [inst_9 : InnerProductSpace ℝ U]
  [inst_10 : CompleteSpace U] [inst_11 : CompleteSpace H] (S : X →L[ℝ] H) (K : U →L[ℝ] H) (b : HilbertBasis ι ℝ H)
  (I : ℕ → Finset ι) (rate : ι → ℝ) (dt L : ℕ → ℝ) (B : ℕ → H →L[ℝ] Y) {A : ℝ},
  0 < A →
    (∀ (n : ℕ), ‖B n‖ ≤ 1) →
      (∀ (n : ℕ), 1 ≤ L n) →
        (∀ (n : ℕ), 8 * L n ^ 2 ≤ Real.exp (A * 2 ^ n)) →
          (∀ (n : ℕ), ∀ i ∉ I n, A * 2 ^ n ≤ dt n * rate i) →
            (∀ (n : ℕ) (x : H),
                have p := (PDEControl.NS.Cutoff.finiteCut b (fun j => b j) (I n)) x;
                ‖p‖ ≤ L n * ‖(B n) p‖) →
              ∀ (path : H → ℕ → H),
                (∀ (φ : H), ‖(ContinuousLinearMap.adjoint S) φ‖ ≤ ‖path φ 0‖) →
                  (∀ (φ : H), ∃ M, ∀ (n : ℕ), ‖path φ n‖ ^ 2 ≤ M) →
                    (∀ (φ : H) (n : ℕ),
                        ∀ i ∉ I n,
                          Inner.inner ℝ (b i) (path φ n) =
                            Real.exp (-(dt n * rate i)) * Inner.inner ℝ (b i) (path φ (n + 1))) →
                      (∀ (φ : H) (N : ℕ),
                          ∑ n ∈ Finset.range N, ‖(B n) (path φ n)‖ ^ 2 ≤ ‖(ContinuousLinearMap.adjoint K) φ‖ ^ 2) →
                        ∃ F,
                          ‖F‖ ≤ Real.exp (A / 2) ∧
                            ∀ (z : X),
                              S z + K (F z) = 0 ∧ ∀ (v : U), S z + K v = 0 → ‖F z‖ ≤ ‖v‖ ∧ (‖v‖ = ‖F z‖ → v = F z)
```

## heat_null_iff_moments

The terminal state vanishes exactly when every exponential moment cancels.

[PDEControl.Duality.InteriorHeat](PDEControl/Duality/InteriorHeat.lean#L56) · theorem

```lean
@PDEControl.Duality.heat_null_iff_moments : ∀ {T : ℝ},
  0 ≤ T →
    ∀ (x : Papers.arxiv_2008_02094.HeatState) {f : ℝ → Papers.arxiv_2008_02094.HeatState},
      IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T →
        (PDEControl.Duality.heatPath x f T = 0 ↔
          ∀ (n : ℕ),
            ∫ (s : ℝ) in Set.Ioc 0 T,
                Real.exp (PDEControl.Duality.heatRate n * s) *
                  Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (f s) =
              -Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x)
```

## heat_observation

Dyadic Lebeau–Robbiano observability from spectral inequalities and diagonal heat decay.

[PDEControl.Duality.LebeauRobbiano](PDEControl/Duality/LebeauRobbiano.lean#L78) · theorem

```lean
@PDEControl.Duality.heat_observation : ∀ {H : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] {ι : Type u_3}
  [DecidableEq ι] (b : HilbertBasis ι ℝ H) (I : ℕ → Finset ι) (rate : ι → ℝ) (dt L : ℕ → ℝ) (B : ℕ → H →L[ℝ] Y) {A : ℝ},
  0 < A →
    (∀ (n : ℕ), ‖B n‖ ≤ 1) →
      (∀ (n : ℕ), 1 ≤ L n) →
        (∀ (n : ℕ), 8 * L n ^ 2 ≤ Real.exp (A * 2 ^ n)) →
          (∀ (n : ℕ), ∀ i ∉ I n, A * 2 ^ n ≤ dt n * rate i) →
            (∀ (n : ℕ) (x : H),
                have p := (PDEControl.NS.Cutoff.finiteCut b (fun j => b j) (I n)) x;
                ‖p‖ ≤ L n * ‖(B n) p‖) →
              ∀ (x : ℕ → H) {M C : ℝ},
                (∀ (n : ℕ), ‖x n‖ ^ 2 ≤ M) →
                  (∀ (n : ℕ),
                      ∀ i ∉ I n,
                        Inner.inner ℝ (b i) (x n) = Real.exp (-(dt n * rate i)) * Inner.inner ℝ (b i) (x (n + 1))) →
                    (∀ (N : ℕ), ∑ n ∈ Finset.range N, ‖(B n) (x n)‖ ^ 2 ≤ C) → ‖x 0‖ ^ 2 ≤ Real.exp A * C
```

## heat_path_continuous

Continuity up to both endpoints for the full heat trajectory.

[PDEControl.Duality.InteriorHeat](PDEControl/Duality/InteriorHeat.lean#L26) · theorem

```lean
@PDEControl.Duality.heat_path_continuous : ∀ {T : ℝ},
  0 ≤ T →
    ∀ (x : Papers.arxiv_2008_02094.HeatState) {f : ℝ → Papers.arxiv_2008_02094.HeatState},
      IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T →
        ContinuousOn (PDEControl.Duality.heatPath x f) (Set.Icc 0 T)
```

## heat_source_integrable

Bochner integrability of the propagated forcing on every time interval.

[PDEControl.Duality.InteriorHeat](PDEControl/Duality/InteriorHeat.lean#L18) · theorem

```lean
@PDEControl.Duality.heat_source_integrable : ∀ {f : ℝ → Papers.arxiv_2008_02094.HeatState} {a b : ℝ},
  IntervalIntegrable f MeasureTheory.MeasureSpace.volume a b →
    ∀ (t : ℝ),
      IntervalIntegrable (fun s => PDEControl.Duality.sineHeat (t - s) (f s)) MeasureTheory.MeasureSpace.volume a b
```

## heat_tail

Exponential high-mode dissipation from a diagonal heat evolution over one time window.

[PDEControl.Duality.SpectralObservation](PDEControl/Duality/SpectralObservation.lean#L69) · theorem

```lean
@PDEControl.Duality.heat_tail : ∀ {ι : Type u_1} {H : Type u_2} [DecidableEq ι] [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (I : Finset ι) (x y : H) (rate : ι → ℝ) {dt A : ℝ},
  (∀ i ∉ I, A ≤ dt * rate i) →
    (∀ i ∉ I, Inner.inner ℝ (b i) x = Real.exp (-(dt * rate i)) * Inner.inner ℝ (b i) y) →
      ‖x - (PDEControl.NS.Cutoff.finiteCut b (fun j => b j) I) x‖ ^ 2 ≤ Real.exp (-2 * A) * ‖y‖ ^ 2
```

## heat_time_duals

Biorthogonal time functions for growing heat exponentials with summable L² costs.

[PDEControl.Duality.HeatMoments](PDEControl/Duality/HeatMoments.lean#L53) · theorem

```lean
@PDEControl.Duality.heat_time_duals : ∀ {T : ℝ},
  0 < T →
    ∃ q,
      (∀ (n : ℕ), Continuous (q n)) ∧
        (∀ (m n : ℕ),
            ∫ (t : ℝ) in Set.Ioc 0 T, q n t * Real.exp (PDEControl.Duality.heatRate m * t) = if m = n then 1 else 0) ∧
          Summable fun n => √(∫ (t : ℝ) in Set.Ioc 0 T, q n t ^ 2)
```

## heat_weak_iff

Equivalence of the spectral mild solution and the integrated Dirichlet weak solution.

[PDEControl.Duality.HeatWeak](PDEControl/Duality/HeatWeak.lean#L14) · theorem

```lean
@PDEControl.Duality.heat_weak_iff : ∀ {T : ℝ} {x : Papers.arxiv_2008_02094.HeatState}
  {y f : ℝ → Papers.arxiv_2008_02094.HeatState},
  0 ≤ T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      (PDEControl.Duality.RodWeak T x f y ↔ Set.EqOn y (PDEControl.Duality.heatPath x f) (Set.Icc 0 T))
```

## heat_weight_bounds

The scalar multiplier is positive and contractive.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L22) · theorem

```lean
@PDEControl.Duality.heat_weight_bounds : ∀ (t : ℝ) (n : ℕ), PDEControl.Duality.heatWeight t n ∈ Set.Icc 0 1
```

## PDEControl.Duality.homogeneous_bound

Extend a unit ball bound for a positively homogeneous function to every vector.

[PDEControl.Duality.CompactRows](PDEControl/Duality/CompactRows.lean#L96) · theorem

```lean
@PDEControl.Duality.homogeneous_bound : ∀ {X : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X]
  (f : X → ℝ),
  (∀ (a : ℝ), 0 ≤ a → ∀ (u : X), f (a • u) = a * f u) →
    ∀ {η : ℝ}, (∀ (u : X), ‖u‖ ≤ 1 → f u ≤ η) → ∀ (u : X), f u ≤ η * ‖u‖
```

## humControl

HUM control operator. Use the inverse formula under the observability hypothesis.

[PDEControl.Duality.HUM](PDEControl/Duality/HUM.lean#L38) · def

```lean
@PDEControl.Duality.humControl : {X : Type u_1} →
  {U : Type u_2} →
    [inst : NormedAddCommGroup X] →
      [inst_1 : InnerProductSpace ℝ X] →
        [CompleteSpace X] →
          [inst_3 : NormedAddCommGroup U] →
            [inst_4 : InnerProductSpace ℝ U] → [CompleteSpace U] → (U →L[ℝ] X) → X →L[ℝ] U
```

## humGramian

Controllability Gramian on the target space.

[PDEControl.Duality.HUM](PDEControl/Duality/HUM.lean#L16) · def

```lean
@PDEControl.Duality.humGramian : {X : Type u_1} →
  {U : Type u_2} →
    [inst : NormedAddCommGroup X] →
      [inst_1 : InnerProductSpace ℝ X] →
        [CompleteSpace X] →
          [inst_3 : NormedAddCommGroup U] →
            [inst_4 : InnerProductSpace ℝ U] → [CompleteSpace U] → (U →L[ℝ] X) → X →L[ℝ] X
```

## hum_cost

The observation constant bounds the operator norm of the HUM selection.

[PDEControl.Duality.HUM](PDEControl/Duality/HUM.lean#L54) · theorem

```lean
@PDEControl.Duality.hum_cost : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) {C : ℝ},
  0 < C → (∀ (x : X), ‖x‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) x‖) → ‖PDEControl.Duality.humControl K‖ ≤ C
```

## hum_excess

The difference from any other feasible control accounts for the exact excess cost.

[PDEControl.Duality.HUM](PDEControl/Duality/HUM.lean#L47) · theorem

```lean
@PDEControl.Duality.hum_excess : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) {C : ℝ},
  0 < C →
    (∀ (x : X), ‖x‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) x‖) →
      ∀ {z : X} {u : U},
        K u = z → ‖u‖ ^ 2 = ‖(PDEControl.Duality.humControl K) z‖ ^ 2 + ‖u - (PDEControl.Duality.humControl K) z‖ ^ 2
```

## hum_invertible

Exact observability makes the unregularized Gramian invertible by coercivity.

[PDEControl.Duality.HUM](PDEControl/Duality/HUM.lean#L23) · theorem

```lean
@PDEControl.Duality.hum_invertible : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) {C : ℝ},
  0 < C → (∀ (x : X), ‖x‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) x‖) → (PDEControl.Duality.humGramian K).IsInvertible
```

## hum_pair

The Gramian bilinear form pairs two adjoint observations.

[PDEControl.Duality.HUM](PDEControl/Duality/HUM.lean#L19) · theorem

```lean
@PDEControl.Duality.hum_pair : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) (x y : X),
  Inner.inner ℝ ((PDEControl.Duality.humGramian K) x) y =
    Inner.inner ℝ ((ContinuousLinearMap.adjoint K) x) ((ContinuousLinearMap.adjoint K) y)
```

## hum_reaches

The HUM control reaches each prescribed target.

[PDEControl.Duality.HUM](PDEControl/Duality/HUM.lean#L41) · theorem

```lean
@PDEControl.Duality.hum_reaches : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) {C : ℝ},
  0 < C →
    (∀ (x : X), ‖x‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) x‖) → ∀ (z : X), K ((PDEControl.Duality.humControl K) z) = z
```

## PDEControl.Duality.imPart

Imaginary part as a bounded real linear operator.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L74) · def

```lean
@PDEControl.Duality.imPart : (L : ℝ) → ↥(PDEControl.Duality.IntervalCL2 L) →L[ℝ] ↥(PDEControl.KdV.IntervalL2 L)
```

## PDEControl.Duality.independent_gain_centered

Centered independent noise has zero conditional mean after multiplication by a past gain.

[PDEControl.Duality.IndependentMoments](PDEControl/Duality/IndependentMoments.lean#L26) · theorem

```lean
@PDEControl.Duality.independent_gain_centered : ∀ {Ω : Type u_1} {E : Type u_2} {m n m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E]
  (hm : m ≤ m₀),
  n ≤ m₀ →
    ∀ [MeasureTheory.SigmaFinite (μ.trim hm)],
      ProbabilityTheory.Indep n m μ →
        ∀ {X : Ω → ℝ} {Z : Ω → E},
          AEStronglyMeasurable[m] X μ →
            StronglyMeasurable[n] Z →
              MeasureTheory.Integrable Z μ →
                MeasureTheory.Integrable (X • Z) μ → ∫ (u : Ω), Z u ∂μ = 0 → μ[X • Z | m] =ᵐ[μ] fun x => 0
```

## PDEControl.Duality.independent_gain_cross

Scalar mixed second moments with two past gains. The two future variables may be correlated.

[PDEControl.Duality.IndependentMoments](PDEControl/Duality/IndependentMoments.lean#L44) · theorem

```lean
@PDEControl.Duality.independent_gain_cross : ∀ {Ω : Type u_1} {m n m₀ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω}
  (hm : m ≤ m₀),
  n ≤ m₀ →
    ∀ [MeasureTheory.SigmaFinite (μ.trim hm)],
      ProbabilityTheory.Indep n m μ →
        ∀ {X Y Z W : Ω → ℝ},
          AEStronglyMeasurable[m] X μ →
            AEStronglyMeasurable[m] Y μ →
              StronglyMeasurable[n] Z →
                StronglyMeasurable[n] W →
                  MeasureTheory.Integrable (Z * W) μ →
                    MeasureTheory.Integrable (X * Y * (Z * W)) μ →
                      μ[X * Z * (Y * W) | m] =ᵐ[μ] fun ω => X ω * Y ω * ∫ (u : Ω), Z u * W u ∂μ
```

## PDEControl.Duality.independent_gain_energy

A past scalar gain scales the conditional energy of independent noise by its square.

[PDEControl.Duality.Innovation](PDEControl/Duality/Innovation.lean#L35) · theorem

```lean
@PDEControl.Duality.independent_gain_energy : ∀ {Ω : Type u_1} {H : Type u_2} {m n m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {Z : Ω → H}
  (hm : m ≤ m₀),
  n ≤ m₀ →
    ∀ [MeasureTheory.SigmaFinite (μ.trim hm)],
      ProbabilityTheory.Indep n m μ →
        ∀ {X : Ω → ℝ},
          AEStronglyMeasurable[m] X μ →
            StronglyMeasurable[n] Z →
              MeasureTheory.MemLp Z 2 μ →
                MeasureTheory.MemLp (X • Z) 2 μ →
                  PDEControl.Duality.conditionalEnergy μ m (X • Z) =ᵐ[μ] fun ω => X ω ^ 2 * ∫ (u : Ω), ‖Z u‖ ^ 2 ∂μ
```

## PDEControl.Duality.independent_gain_mean

A past scalar gain acting on independent Banach-valued noise factors out of the conditional mean.

[PDEControl.Duality.IndependentMoments](PDEControl/Duality/IndependentMoments.lean#L18) · theorem

```lean
@PDEControl.Duality.independent_gain_mean : ∀ {Ω : Type u_1} {E : Type u_2} {m n m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E]
  (hm : m ≤ m₀),
  n ≤ m₀ →
    ∀ [MeasureTheory.SigmaFinite (μ.trim hm)],
      ProbabilityTheory.Indep n m μ →
        ∀ {X : Ω → ℝ} {Z : Ω → E},
          AEStronglyMeasurable[m] X μ →
            StronglyMeasurable[n] Z →
              MeasureTheory.Integrable Z μ →
                MeasureTheory.Integrable (X • Z) μ → μ[X • Z | m] =ᵐ[μ] fun ω => X ω • ∫ (u : Ω), Z u ∂μ
```

## PDEControl.Duality.independent_gain_orthogonal

Orthogonality of future scalar inputs persists after predictable scaling.

[PDEControl.Duality.IndependentMoments](PDEControl/Duality/IndependentMoments.lean#L62) · theorem

```lean
@PDEControl.Duality.independent_gain_orthogonal : ∀ {Ω : Type u_1} {m n m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} (hm : m ≤ m₀),
  n ≤ m₀ →
    ∀ [MeasureTheory.SigmaFinite (μ.trim hm)],
      ProbabilityTheory.Indep n m μ →
        ∀ {X Y Z W : Ω → ℝ},
          AEStronglyMeasurable[m] X μ →
            AEStronglyMeasurable[m] Y μ →
              StronglyMeasurable[n] Z →
                StronglyMeasurable[n] W →
                  MeasureTheory.Integrable (Z * W) μ →
                    MeasureTheory.Integrable (X * Y * (Z * W)) μ →
                      ∫ (u : Ω), Z u * W u ∂μ = 0 → μ[X * Z * (Y * W) | m] =ᵐ[μ] fun x => 0
```

## PDEControl.Duality.independent_gain_second

The conditional second moment of a scaled scalar innovation uses its raw second moment.

[PDEControl.Duality.IndependentMoments](PDEControl/Duality/IndependentMoments.lean#L54) · theorem

```lean
@PDEControl.Duality.independent_gain_second : ∀ {Ω : Type u_1} {m n m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} (hm : m ≤ m₀),
  n ≤ m₀ →
    ∀ [MeasureTheory.SigmaFinite (μ.trim hm)],
      ProbabilityTheory.Indep n m μ →
        ∀ {X Z : Ω → ℝ} {v : ℝ},
          AEStronglyMeasurable[m] X μ →
            StronglyMeasurable[n] Z →
              MeasureTheory.Integrable (Z * Z) μ →
                MeasureTheory.Integrable (X * X * (Z * Z)) μ →
                  ∫ (u : Ω), Z u * Z u ∂μ = v → μ[(X * Z) ^ 2 | m] =ᵐ[μ] fun ω => X ω ^ 2 * v
```

## PDEControl.Duality.independent_update_energy

One-step conditional energy balance for an adapted Hilbert state driven by centered independent noise.

[PDEControl.Duality.Innovation](PDEControl/Duality/Innovation.lean#L53) · theorem

```lean
@PDEControl.Duality.independent_update_energy : ∀ {Ω : Type u_1} {H : Type u_2} {m n m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H]
  {U Z : Ω → H} [MeasureTheory.IsProbabilityMeasure μ],
  m ≤ m₀ →
    n ≤ m₀ →
      ProbabilityTheory.Indep n m μ →
        ∀ {X : Ω → ℝ},
          AEStronglyMeasurable[m] X μ →
            MeasureTheory.MemLp U 2 μ →
              StronglyMeasurable[m] U →
                StronglyMeasurable[n] Z →
                  MeasureTheory.MemLp Z 2 μ →
                    MeasureTheory.MemLp (X • Z) 2 μ →
                      ∫ (ω : Ω), Z ω ∂μ = 0 →
                        PDEControl.Duality.conditionalEnergy μ m (U + X • Z) =ᵐ[μ] fun ω =>
                          ‖U ω‖ ^ 2 + X ω ^ 2 * ∫ (u : Ω), ‖Z u‖ ^ 2 ∂μ
```

## PDEControl.Duality.independent_update_mean

A centered innovation leaves the conditional mean of an adapted state unchanged.

[PDEControl.Duality.IndependentMoments](PDEControl/Duality/IndependentMoments.lean#L33) · theorem

```lean
@PDEControl.Duality.independent_update_mean : ∀ {Ω : Type u_1} {E : Type u_2} {m n m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [CompleteSpace E]
  (hm : m ≤ m₀),
  n ≤ m₀ →
    ∀ [MeasureTheory.SigmaFinite (μ.trim hm)],
      ProbabilityTheory.Indep n m μ →
        ∀ {X : Ω → ℝ} {Z U : Ω → E},
          StronglyMeasurable[m] U →
            MeasureTheory.Integrable U μ →
              AEStronglyMeasurable[m] X μ →
                StronglyMeasurable[n] Z →
                  MeasureTheory.Integrable Z μ →
                    MeasureTheory.Integrable (X • Z) μ → ∫ (u : Ω), Z u ∂μ = 0 → μ[U + X • Z | m] =ᵐ[μ] U
```

## PDEControl.Duality.innovation_energy

The conditional energy of a state plus a centered increment splits without an independence assumption.

[PDEControl.Duality.Innovation](PDEControl/Duality/Innovation.lean#L27) · theorem

```lean
@PDEControl.Duality.innovation_energy : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H]
  {U Z : Ω → H} [MeasureTheory.IsFiniteMeasure μ],
  MeasureTheory.MemLp U 2 μ →
    MeasureTheory.MemLp Z 2 μ →
      AEStronglyMeasurable[m] U μ →
        μ[Z | m] =ᵐ[μ] 0 →
          PDEControl.Duality.conditionalEnergy μ m (U + Z) =ᵐ[μ]
            PDEControl.Duality.conditionalEnergy μ m U + PDEControl.Duality.conditionalEnergy μ m Z
```

## PDEControl.Duality.innovation_orthogonal

Conditional centering implies orthogonality to every square-integrable past state.

[PDEControl.Duality.Innovation](PDEControl/Duality/Innovation.lean#L14) · theorem

```lean
@PDEControl.Duality.innovation_orthogonal : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H]
  {U Z : Ω → H} [MeasureTheory.IsFiniteMeasure μ],
  MeasureTheory.MemLp U 2 μ →
    MeasureTheory.MemLp Z 2 μ →
      AEStronglyMeasurable[m] U μ → μ[Z | m] =ᵐ[μ] 0 → PDEControl.Duality.conditionalPairing μ m U Z =ᵐ[μ] 0
```

## input_integrable

Every L¹ input representative is integrable over its horizon.

[PDEControl.Duality.InputMap](PDEControl/Duality/InputMap.lean#L19) · theorem

```lean
@PDEControl.Duality.input_integrable : ∀ {U : Type u_1} [inst : NormedAddCommGroup U] {T : ℝ},
  0 ≤ T → ∀ (u : ↥(PDEControl.Duality.Inputs U T)), IntervalIntegrable (↑↑u) MeasureTheory.MeasureSpace.volume 0 T
```

## integrable_action

Applying a jointly continuous contraction to an integrable source preserves integrability.

[PDEControl.Duality.Bochner](PDEControl/Duality/Bochner.lean#L13) · theorem

```lean
@PDEControl.Duality.integrable_action : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] (K : ℝ → E → E),
  (Continuous fun z => K z.1 z.2) →
    (∀ (τ : ℝ) (y : E), ‖K τ y‖ ≤ ‖y‖) →
      ∀ {f : ℝ → E} {μ : MeasureTheory.Measure ℝ},
        MeasureTheory.Integrable f μ → ∀ {b : ℝ → ℝ}, Continuous b → MeasureTheory.Integrable (fun r => K (b r) (f r)) μ
```

## PDEControl.Duality.integralAt

Linear functional integrating from zero to a segment point.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L104) · def

```lean
@PDEControl.Duality.integralAt : {L : ℝ} → ↑(Set.Icc 0 L) → ↥(PDEControl.KdV.IntervalL2 L) →L[ℝ] ℝ
```

## PDEControl.Duality.integralAt_eq

Evaluate the integral functional on L² data.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L108) · theorem

```lean
@PDEControl.Duality.integralAt_eq : ∀ {L : ℝ} (x : ↑(Set.Icc 0 L)) (g : ↥(PDEControl.KdV.IntervalL2 L)),
  (PDEControl.Duality.integralAt x) g = ∫ (t : ℝ) in 0..↑x, ↑↑g t
```

## PDEControl.Duality.integratedGradient_derivative

A continuous representative of the gradient integrand differentiates the time primitive within the interval.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L156) · theorem

```lean
@PDEControl.Duality.integratedGradient_derivative : ∀ {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T}
  (v : ↥(PDEControl.Duality.EnergyBanach hL hT)) (p₀ : ↥(PDEControl.KdV.IntervalL2 L))
  (p : ℝ → ↥(PDEControl.KdV.IntervalL2 L)),
  ContinuousOn p (Set.Icc 0 T) →
    ↑↑(↑v).2 =ᵐ[PDEControl.KdV.intervalMeasure T] p →
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (PDEControl.Duality.timeIntegratedGradient v p₀) (p t) (Set.Icc 0 T) t
```

## interior_heat_cost

Uniform L² cost of null control from any nonempty open subregion at a fixed positive time.

[PDEControl.Duality.HeatCost](PDEControl/Duality/HeatCost.lean#L103) · theorem

```lean
@PDEControl.Duality.interior_heat_cost : ∀ {T : ℝ},
  0 < T →
    ∀ {ω : Set ℝ},
      IsOpen ω →
        ω.Nonempty →
          ω ⊆ Set.Ioo 0 Real.pi →
            ∃ C,
              0 ≤ C ∧
                ∀ (x : Papers.arxiv_2008_02094.HeatState),
                  ∃ f,
                    ∃ (hf : MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T))),
                      ‖MeasureTheory.MemLp.toLp f hf‖ ≤ C * ‖x‖ ∧
                        (∀ (t : ℝ),
                            ∀ᵐ (z : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioo 0 Real.pi),
                              z ∉ ω → ↑↑(f t) z = 0) ∧
                          ContinuousOn (PDEControl.Duality.heatPath x f) (Set.Icc 0 T) ∧
                            PDEControl.Duality.heatPath x f 0 = x ∧ PDEControl.Duality.heatPath x f T = 0
```

## interior_heat_null

Internal null controllability from every nonempty open subregion of (0,π), at every positive time.

[PDEControl.Duality.InteriorHeat](PDEControl/Duality/InteriorHeat.lean#L113) · theorem

```lean
@PDEControl.Duality.interior_heat_null : ∀ {T : ℝ},
  0 < T →
    ∀ {ω : Set ℝ},
      IsOpen ω →
        ω.Nonempty →
          ω ⊆ Set.Ioo 0 Real.pi →
            ∀ (x : Papers.arxiv_2008_02094.HeatState),
              ∃ f,
                MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) ∧
                  (∀ (t : ℝ),
                      ∀ᵐ (z : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioo 0 Real.pi),
                        z ∉ ω → ↑↑(f t) z = 0) ∧
                    ContinuousOn (PDEControl.Duality.heatPath x f) (Set.Icc 0 T) ∧
                      PDEControl.Duality.heatPath x f 0 = x ∧ PDEControl.Duality.heatPath x f T = 0
```

## interior_heat_weak_cost

The same localized control drives every weak solution to zero at linear cost.

[PDEControl.Duality.HeatWeak](PDEControl/Duality/HeatWeak.lean#L56) · theorem

```lean
@PDEControl.Duality.interior_heat_weak_cost : ∀ {T : ℝ},
  0 < T →
    ∀ {ω : Set ℝ},
      IsOpen ω →
        ω.Nonempty →
          ω ⊆ Set.Ioo 0 Real.pi →
            ∃ C,
              0 ≤ C ∧
                ∀ (x : Papers.arxiv_2008_02094.HeatState),
                  ∃ f,
                    ∃ (hf : MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T))),
                      ‖MeasureTheory.MemLp.toLp f hf‖ ≤ C * ‖x‖ ∧
                        (∀ (t : ℝ),
                            ∀ᵐ (z : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioo 0 Real.pi),
                              z ∉ ω → ↑↑(f t) z = 0) ∧
                          PDEControl.Duality.RodWeak T x f (PDEControl.Duality.heatPath x f) ∧
                            ∀ (y : ℝ → Papers.arxiv_2008_02094.HeatState), PDEControl.Duality.RodWeak T x f y → y T = 0
```

## intervalFamily

A bounded Sobolev family of continuous representatives on the closed interval.

[PDEControl.Duality.IntervalTrace](PDEControl/Duality/IntervalTrace.lean#L59) · def

```lean
@PDEControl.Duality.intervalFamily : (L : ℝ) → ℝ → Set (BoundedContinuousFunction ↑(Set.Icc 0 L) ℝ)
```

## intervalMass

Squared L² norm on the interval.

[PDEControl.Duality.IntervalTrace](PDEControl/Duality/IntervalTrace.lean#L12) · def

```lean
@PDEControl.Duality.intervalMass : ℝ → (ℝ → ℝ) → ℝ
```

## interval_compact

Compact embedding of bounded one-dimensional H¹ families into the uniform topology.

[PDEControl.Duality.IntervalTrace](PDEControl/Duality/IntervalTrace.lean#L64) · theorem

```lean
@PDEControl.Duality.interval_compact : ∀ {L M : ℝ},
  0 < L → 0 ≤ M → IsCompact (closure (PDEControl.Duality.intervalFamily L M))
```

## interval_family_member

Every distributional class with both masses bounded has a representative in the compact family.

[PDEControl.Duality.IntervalTrace](PDEControl/Duality/IntervalTrace.lean#L91) · theorem

```lean
@PDEControl.Duality.interval_family_member : ∀ {L M : ℝ} {u v : ℝ → ℝ},
  0 < L →
    PDEControl.Duality.IntervalH1 L u v →
      PDEControl.Duality.intervalMass L u ≤ M →
        PDEControl.Duality.intervalMass L v ≤ M →
          ∃ f ∈ PDEControl.Duality.intervalFamily L M,
            ∃ z,
              u =ᵐ[PDEControl.KdV.intervalMeasure L] z ∧
                ContinuousOn z (Set.Icc 0 L) ∧ ∀ (t : ↑(Set.Icc 0 L)), f t = z ↑t
```

## interval_h1_iff

On continuous representatives the distributional and absolutely continuous definitions agree.

[PDEControl.Duality.IntervalSobolev](PDEControl/Duality/IntervalSobolev.lean#L30) · theorem

```lean
@PDEControl.Duality.interval_h1_iff : ∀ {L : ℝ} {u v : ℝ → ℝ},
  0 < L →
    ContinuousOn u (Set.Icc 0 L) →
      MeasureTheory.MemLp v 2 (PDEControl.KdV.intervalMeasure L) →
        (PDEControl.Duality.IntervalH1 L u v ↔ PDEControl.Duality.RodAC L u v)
```

## interval_heat_cost

One finite cost constant for every initial datum controlled from an interior interval.

[PDEControl.Duality.HeatCost](PDEControl/Duality/HeatCost.lean#L64) · theorem

```lean
@PDEControl.Duality.interval_heat_cost : ∀ {T : ℝ},
  0 < T →
    ∀ {a b : ℝ},
      0 ≤ a →
        a < b →
          b ≤ Real.pi →
            ∃ C,
              0 ≤ C ∧
                ∀ (x : Papers.arxiv_2008_02094.HeatState),
                  ∃ f,
                    ∃ (hf : MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T))),
                      ‖MeasureTheory.MemLp.toLp f hf‖ ≤ C * ‖x‖ ∧
                        (∀ (t : ℝ),
                            ∀ᵐ (z : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioo 0 Real.pi),
                              z ∉ Set.Ioo a b → ↑↑(f t) z = 0) ∧
                          ContinuousOn (PDEControl.Duality.heatPath x f) (Set.Icc 0 T) ∧
                            PDEControl.Duality.heatPath x f 0 = x ∧ PDEControl.Duality.heatPath x f T = 0
```

## interval_heat_null

L² null control for arbitrary initial data on (0,π) from an interior interval.

[PDEControl.Duality.InteriorHeat](PDEControl/Duality/InteriorHeat.lean#L82) · theorem

```lean
@PDEControl.Duality.interval_heat_null : ∀ {T : ℝ},
  0 < T →
    ∀ {a b : ℝ},
      0 ≤ a →
        a < b →
          b ≤ Real.pi →
            ∀ (x : Papers.arxiv_2008_02094.HeatState),
              ∃ f,
                MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) ∧
                  (∀ (t : ℝ),
                      ∀ᵐ (z : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioo 0 Real.pi),
                        z ∉ Set.Ioo a b → ↑↑(f t) z = 0) ∧
                    ContinuousOn (PDEControl.Duality.heatPath x f) (Set.Icc 0 T) ∧
                      PDEControl.Duality.heatPath x f 0 = x ∧ PDEControl.Duality.heatPath x f T = 0
```

## interval_increment

Sharp one-dimensional increment bound for continuous Sobolev representatives.

[PDEControl.Duality.IntervalTrace](PDEControl/Duality/IntervalTrace.lean#L15) · theorem

```lean
@PDEControl.Duality.interval_increment : ∀ {L : ℝ} {u v : ℝ → ℝ},
  0 < L →
    ContinuousOn u (Set.Icc 0 L) →
      PDEControl.Duality.IntervalH1 L u v →
        ∀ {a b : ℝ}, a ∈ Set.Icc 0 L → b ∈ Set.Icc 0 L → (u b - u a) ^ 2 ≤ |b - a| * PDEControl.Duality.intervalMass L v
```

## PDEControl.Duality.interval_integral_congr_from_ae

Almost everywhere equality on the time interval implies equality of integrals up to any intermediate time.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L93) · theorem

```lean
@PDEControl.Duality.interval_integral_congr_from_ae : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {T t : ℝ} {a b : ℝ → E},
  t ∈ Set.Icc 0 T → a =ᵐ[PDEControl.KdV.intervalMeasure T] b → ∫ (s : ℝ) in 0..t, a s = ∫ (s : ℝ) in 0..t, b s
```

## interval_integral_sq

Cauchy-Schwarz for a square integrable derivative on a subinterval.

[PDEControl.Duality.IntervalSobolev](PDEControl/Duality/IntervalSobolev.lean#L47) · theorem

```lean
@PDEControl.Duality.interval_integral_sq : ∀ {v : ℝ → ℝ} {a b : ℝ},
  a ≤ b →
    MeasureTheory.MemLp v 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b)) →
      (∫ (t : ℝ) in a..b, v t) ^ 2 ≤ (b - a) * ∫ (t : ℝ) in a..b, v t ^ 2
```

## interval_representative

Every Sobolev class has an absolutely continuous representative.

[PDEControl.Duality.IntervalSobolev](PDEControl/Duality/IntervalSobolev.lean#L16) · theorem

```lean
@PDEControl.Duality.interval_representative : ∀ {L : ℝ} {u v : ℝ → ℝ},
  0 < L →
    PDEControl.Duality.IntervalH1 L u v → ∃ z, u =ᵐ[PDEControl.KdV.intervalMeasure L] z ∧ PDEControl.Duality.RodAC L z v
```

## interval_spectral

L² spectral inequality on every nondegenerate subinterval for each finite cutoff.

[PDEControl.Duality.LocalHeat](PDEControl/Duality/LocalHeat.lean#L53) · theorem

```lean
@PDEControl.Duality.interval_spectral : ∀ (N : ℕ) {a b : ℝ},
  a < b →
    ∀ (ν : MeasureTheory.Measure ↑(Set.Icc a b)) [inst : MeasureTheory.IsFiniteMeasure ν] [ν.IsOpenPosMeasure],
      ∃ C,
        0 ≤ C ∧
          ∀ (c : EuclideanSpace ℝ (Fin N)),
            ‖c‖ ≤
              C *
                ‖(PDEControl.Duality.heatSensor ν { toFun := Subtype.val, continuous_toFun := continuous_subtypeVal } 0
                      N)
                    c‖
```

## interval_trace

Uniform trace inequality, including both endpoints, without a zero boundary hypothesis.

[PDEControl.Duality.IntervalTrace](PDEControl/Duality/IntervalTrace.lean#L41) · theorem

```lean
@PDEControl.Duality.interval_trace : ∀ {L : ℝ} {u v : ℝ → ℝ},
  0 < L →
    ContinuousOn u (Set.Icc 0 L) →
      PDEControl.Duality.IntervalH1 L u v →
        ∀ {x : ℝ},
          x ∈ Set.Icc 0 L →
            u x ^ 2 ≤ 2 * (PDEControl.Duality.intervalMass L u / L + L * PDEControl.Duality.intervalMass L v)
```

## interval_trace_unique

Almost everywhere equality determines both traces of continuous representatives.

[PDEControl.Duality.IntervalSobolev](PDEControl/Duality/IntervalSobolev.lean#L23) · theorem

```lean
@PDEControl.Duality.interval_trace_unique : ∀ {L : ℝ} {u v : ℝ → ℝ},
  0 < L →
    ContinuousOn u (Set.Icc 0 L) →
      ContinuousOn v (Set.Icc 0 L) → u =ᵐ[PDEControl.KdV.intervalMeasure L] v → Set.EqOn u v (Set.Icc 0 L)
```

## interval_visibility

Uniform visibility of the entire sine basis from any interior observation interval.

[PDEControl.Duality.LocalMass](PDEControl/Duality/LocalMass.lean#L41) · theorem

```lean
@PDEControl.Duality.interval_visibility : ∀ {a b : ℝ},
  0 ≤ a →
    a < b →
      b ≤ Real.pi →
        ∃ δ,
          0 < δ ∧
            ∀ (n : ℕ),
              δ ≤
                ‖(Papers.arxiv_2008_02094.controlOp (Set.Ioo a b) measurableSet_Ioo)
                    (Papers.arxiv_2008_02094.sineBasis n)‖
```

## PDEControl.Duality.isOpen_surjective_mulVec

Surjectivity of a continuous finite matrix family is open. A right inverse at a full-rank parameter gives a square determinant that stays nonzero nearby.

[PDEControl.Duality.RankOpen](PDEControl/Duality/RankOpen.lean#L39) · theorem

```lean
@PDEControl.Duality.isOpen_surjective_mulVec : ∀ {X : Type u_1} [inst : TopologicalSpace X] {r d : ℕ}
  (A : X → Matrix (Fin r) (Fin d) ℝ), Continuous A → IsOpen {x | Function.Surjective (A x).mulVec}
```

## ker_le_of_observability

An observability inequality forces every vector invisible to B to lie in the kernel of A.

[PDEControl.Duality.RangeFactor](PDEControl/Duality/RangeFactor.lean#L21) · theorem

```lean
@PDEControl.Duality.ker_le_of_observability : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3} [inst : AddCommGroup E]
  [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [inst_4 : NormedAddCommGroup U]
  [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ),
  (∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) → B.ker ≤ A.ker
```

## linear_null_control

Observability supplies a bounded linear null control in the closure of the adjoint range.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L56) · theorem

```lean
@PDEControl.Duality.linear_null_control : ∀ {H : Type u_1} {X : Type u_2} {U : Type u_3} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : CompleteSpace H] [inst_3 : NormedAddCommGroup X]
  [inst_4 : InnerProductSpace ℝ X] [inst_5 : CompleteSpace X] [inst_6 : NormedAddCommGroup U]
  [inst_7 : InnerProductSpace ℝ U] [inst_8 : CompleteSpace U] (S : H →L[ℝ] X) (K : U →L[ℝ] X) {C : ℝ},
  0 ≤ C →
    (∀ (φ : X), ‖(ContinuousLinearMap.adjoint S) φ‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) φ‖) →
      ∃ L,
        ‖L‖ ≤ C ∧
          (∀ (z : H), S z + K (L z) = 0) ∧ ∀ (z : H), L z ∈ (↑(ContinuousLinearMap.adjoint K)).range.topologicalClosure
```

## linear_observation

Select controls by one bounded linear operator with values in the closure of the observation range.

[PDEControl.Duality.Selection](PDEControl/Duality/Selection.lean#L45) · theorem

```lean
@PDEControl.Duality.linear_observation : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3} [inst : AddCommGroup E]
  [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [inst_4 : NormedAddCommGroup U]
  [inst_5 : InnerProductSpace ℝ U] [CompleteSpace U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) {K : ℝ},
  0 ≤ K →
    (∀ (φ : E), ‖A φ‖ ≤ K * ‖B φ‖) →
      ∃ L,
        ‖L‖ ≤ K ∧
          (∀ (z : H) (φ : E), Inner.inner ℝ (L z) (B φ) = -Inner.inner ℝ z (A φ)) ∧
            ∀ (z : H), L z ∈ B.range.topologicalClosure
```

## lions_magenes

Lions–Magenes with simultaneous pivot continuity, dual evolution and energy balance. The hypotheses only involve L² data and scalar distributional tests.

[PDEControl.Duality.LionsMagenes](PDEControl/Duality/LionsMagenes.lean#L51) · theorem

```lean
@PDEControl.Duality.lions_magenes : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [CompleteSpace V] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] {T : ℝ}
  {G : PDEControl.Duality.GelfandTriple V H} {u : ℝ → V} {d : ℝ → StrongDual ℝ V} [CompleteSpace H],
  PDEControl.Duality.EnergyEvolution G T u d →
    ∃ w,
      ContinuousOn w (Set.Icc 0 T) ∧
        (fun t => G.J (u t)) =ᵐ[PDEControl.KdV.intervalMeasure T] w ∧
          PDEControl.Duality.WeakEvolution T (fun t => (PDEControl.Duality.pivot G) (w t)) d ∧
            ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ (r : ℝ) in s..t, (d r) (u r)
```

## lions_magenes_bound

Uniform bound by the mean square pivot norm and the integral of absolute dual work.

[PDEControl.Duality.LionsMagenes](PDEControl/Duality/LionsMagenes.lean#L35) · theorem

```lean
@PDEControl.Duality.lions_magenes_bound : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [CompleteSpace V] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] {T : ℝ}
  {G : PDEControl.Duality.GelfandTriple V H} {u : ℝ → V} {d : ℝ → StrongDual ℝ V},
  PDEControl.Duality.EnergyEvolution G T u d →
    0 < T →
      ∀ {w : ℝ → H},
        ContinuousOn w (Set.Icc 0 T) →
          (fun t => G.J (u t)) =ᵐ[PDEControl.KdV.intervalMeasure T] w →
            ∀ {t : ℝ},
              t ∈ Set.Icc 0 T →
                ‖w t‖ ^ 2 ≤ (⨍ (s : ℝ) in Set.Ioo 0 T, ‖G.J (u s)‖ ^ 2) + 2 * ∫ (s : ℝ) in Set.Ioo 0 T, |(d s) (u s)|
```

## lions_magenes_energy

The energy increment holds between any two closed interval times for any continuous pivot representative of the energy class.

[PDEControl.Duality.LionsMagenes](PDEControl/Duality/LionsMagenes.lean#L16) · theorem

```lean
@PDEControl.Duality.lions_magenes_energy : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [CompleteSpace V] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] {T : ℝ}
  {G : PDEControl.Duality.GelfandTriple V H} {u : ℝ → V} {d : ℝ → StrongDual ℝ V},
  PDEControl.Duality.EnergyEvolution G T u d →
    ∀ {w : ℝ → H},
      ContinuousOn w (Set.Icc 0 T) →
        (fun t => G.J (u t)) =ᵐ[PDEControl.KdV.intervalMeasure T] w →
          ∀ {s t : ℝ}, s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ (r : ℝ) in s..t, (d r) (u r)
```

## lions_magenes_pair

Integration by parts for two energy class trajectories, including endpoint times.

[PDEControl.Duality.LionsMagenes](PDEControl/Duality/LionsMagenes.lean#L24) · theorem

```lean
@PDEControl.Duality.lions_magenes_pair : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [CompleteSpace V] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] {T : ℝ}
  {G : PDEControl.Duality.GelfandTriple V H} {u : ℝ → V} {d : ℝ → StrongDual ℝ V},
  PDEControl.Duality.EnergyEvolution G T u d →
    ∀ {z : ℝ → V} {e : ℝ → StrongDual ℝ V},
      PDEControl.Duality.EnergyEvolution G T z e →
        ∀ {w q : ℝ → H},
          ContinuousOn w (Set.Icc 0 T) →
            ContinuousOn q (Set.Icc 0 T) →
              (fun t => G.J (u t)) =ᵐ[PDEControl.KdV.intervalMeasure T] w →
                (fun t => G.J (z t)) =ᵐ[PDEControl.KdV.intervalMeasure T] q →
                  ∀ {s t : ℝ},
                    s ∈ Set.Icc 0 T →
                      t ∈ Set.Icc 0 T →
                        Inner.inner ℝ (w t) (q t) - Inner.inner ℝ (w s) (q s) =
                          ∫ (r : ℝ) in s..t, (d r) (z r) + (e r) (u r)
```

## local_heat_null

Linear null control for finite heat bands from a local space-time observation.

[PDEControl.Duality.LocalHeat](PDEControl/Duality/LocalHeat.lean#L61) · theorem

```lean
@PDEControl.Duality.local_heat_null : ∀ {N : ℕ} {Ω : Type u_1} [inst : TopologicalSpace Ω] [inst_1 : CompactSpace Ω]
  [inst_2 : MeasurableSpace Ω] [inst_3 : BorelSpace Ω] (μ : MeasureTheory.Measure Ω)
  [inst_4 : MeasureTheory.IsFiniteMeasure μ] (x t : C(Ω, ℝ)) [μ.IsOpenPosMeasure] {a b : ℝ},
  a < b →
    (∀ y ∈ Set.Ioo a b, ∃ z, x z = y ∧ t z = 0) →
      ∀ (S : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)),
        ∃ L,
          ∀ (c : EuclideanSpace ℝ (Fin N)),
            S c + (ContinuousLinearMap.adjoint (PDEControl.Duality.heatSensor μ x t N)) (L c) = 0
```

## lr_observation

A dyadic exponential weight removes a bounded high frequency remainder.

[PDEControl.Duality.LebeauRobbiano](PDEControl/Duality/LebeauRobbiano.lean#L55) · theorem

```lean
@PDEControl.Duality.lr_observation : ∀ {A M C : ℝ},
  0 < A →
    ∀ (E O : ℕ → ℝ),
      (∀ (n : ℕ), E n ≤ M) →
        (∀ (N : ℕ), ∑ n ∈ Finset.range N, O n ≤ C) →
          (∀ (n : ℕ), Real.exp (-(A * 2 ^ n)) * E n ≤ O n + Real.exp (-(2 * (A * 2 ^ n))) * E (n + 1)) →
            E 0 ≤ Real.exp A * C
```

## lr_step

One Lebeau–Robbiano step after compensating observation growth by high frequency decay.

[PDEControl.Duality.LebeauRobbiano](PDEControl/Duality/LebeauRobbiano.lean#L33) · theorem

```lean
@PDEControl.Duality.lr_step : ∀ {H : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] (B : H →L[ℝ] Y),
  ‖B‖ ≤ 1 →
    ∀ (x p : H) {L R E : ℝ},
      1 ≤ L →
        ‖p‖ ≤ L * ‖B p‖ →
          8 * L ^ 2 ≤ Real.exp R →
            ‖x - p‖ ^ 2 ≤ Real.exp (-2 * R) * E → Real.exp (-R) * ‖x‖ ^ 2 ≤ ‖B x‖ ^ 2 + Real.exp (-(2 * R)) * E
```

## lr_telescope

Finite telescoping with the unobserved remainder still visible.

[PDEControl.Duality.LebeauRobbiano](PDEControl/Duality/LebeauRobbiano.lean#L45) · theorem

```lean
@PDEControl.Duality.lr_telescope : ∀ (w E O : ℕ → ℝ),
  (∀ (n : ℕ), w n * E n ≤ O n + w (n + 1) * E (n + 1)) → ∀ (N : ℕ), w 0 * E 0 ≤ ∑ n ∈ Finset.range N, O n + w N * E N
```

## PDEControl.Duality.materialDerivative

Derivative of a space-time test along the velocity field, with time in the last coordinate.

[PDEControl.Duality.WeakTransport](PDEControl/Duality/WeakTransport.lean#L14) · def

```lean
@PDEControl.Duality.materialDerivative : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → (E × ℝ → E) → (E × ℝ → ℝ) → E × ℝ → ℝ
```

## PDEControl.Duality.material_continuous

Continuity of the material derivative for continuous velocity and C¹ tests.

[PDEControl.Duality.Characteristic](PDEControl/Duality/Characteristic.lean#L12) · theorem

```lean
@PDEControl.Duality.material_continuous : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {V : E × ℝ → E},
  Continuous V → ∀ {φ : E × ℝ → ℝ}, ContDiff ℝ 1 φ → Continuous (PDEControl.Duality.materialDerivative V φ)
```

## PDEControl.Duality.material_product

Product rule along the space-time velocity.

[PDEControl.Duality.WeakTransport](PDEControl/Duality/WeakTransport.lean#L18) · theorem

```lean
@PDEControl.Duality.material_product : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (V : E × ℝ → E) {q φ : E × ℝ → ℝ},
  ContDiff ℝ 1 q →
    ContDiff ℝ 1 φ →
      ∀ (z : E × ℝ),
        PDEControl.Duality.materialDerivative V (q * φ) z =
          q z * PDEControl.Duality.materialDerivative V φ z + φ z * PDEControl.Duality.materialDerivative V q z
```

## PDEControl.Duality.material_time

Spatial motion does not contribute to the derivative of a time weight.

[PDEControl.Duality.WeakTransport](PDEControl/Duality/WeakTransport.lean#L27) · theorem

```lean
@PDEControl.Duality.material_time : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (V : E × ℝ → E) {χ : ℝ → ℝ},
  ContDiff ℝ 1 χ → ∀ (z : E × ℝ), PDEControl.Duality.materialDerivative V (χ ∘ Prod.snd) z = deriv χ z.2
```

## PDEControl.Duality.matrix_surjective_iff_right_minor

Surjectivity is equivalent to an invertible square product with a right factor.

[PDEControl.Duality.RankOpen](PDEControl/Duality/RankOpen.lean#L15) · theorem

```lean
@PDEControl.Duality.matrix_surjective_iff_right_minor : ∀ {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ),
  Function.Surjective A.mulVec ↔ ∃ B, (A * B).det ≠ 0
```

## PDEControl.Duality.midpoint_mesh

A sample lies strictly inside the unit interval and has error at most half a cell.

[PDEControl.Duality.MidpointSampling](PDEControl/Duality/MidpointSampling.lean#L17) · theorem

```lean
@PDEControl.Duality.midpoint_mesh : ∀ (n : ℕ) {x : ℝ},
  x ∈ Set.Ioo 0 1 →
    have k := ⌊x * (↑n + 1)⌋₊;
    k ≤ n ∧
      PDEControl.Duality.cellMidpoint n k ∈ Set.Ioo 0 1 ∧
        Dist.dist (PDEControl.Duality.cellMidpoint n k) x ≤ 1 / 2 / (↑n + 1)
```

## moment_synthesis

Synthesize a summable family of biorthogonal vectors with prescribed moments.

[PDEControl.Duality.MomentMethod](PDEControl/Duality/MomentMethod.lean#L15) · theorem

```lean
@PDEControl.Duality.moment_synthesis : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  [CompleteSpace H] (v w : ℕ → H) (a : ℕ → ℝ),
  (∀ (m n : ℕ), Inner.inner ℝ (v m) (w n) = if m = n then 1 else 0) →
    (Summable fun n => |a n| * ‖w n‖) → ∃ u, (∀ (m : ℕ), Inner.inner ℝ (v m) u = a m) ∧ ‖u‖ ≤ ∑' (n : ℕ), |a n| * ‖w n‖
```

## PDEControl.Duality.nested_interval_measure

Restrict the larger interval measure to the smaller open interval.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L14) · theorem

```lean
@PDEControl.Duality.nested_interval_measure : ∀ {T S : ℝ},
  T ≤ S → (PDEControl.KdV.intervalMeasure S).restrict (Set.Ioo 0 T) = PDEControl.KdV.intervalMeasure T
```

## PDEControl.Duality.norm_zeroExtend

Zero extension is isometric in L².

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L27) · theorem

```lean
@PDEControl.Duality.norm_zeroExtend : ∀ {T S : ℝ} (h : T ≤ S) (u : ↥(PDEControl.KdV.IntervalL2 T)),
  ‖PDEControl.Duality.zeroExtend h u‖ = ‖u‖
```

## null_control_iff_observability

Null controllability with cost C is equivalent to observability with that same constant.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L40) · theorem

```lean
@PDEControl.Duality.null_control_iff_observability : ∀ {H : Type u_1} {X : Type u_2} {U : Type u_3}
  [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] [inst_2 : CompleteSpace H]
  [inst_3 : NormedAddCommGroup X] [inst_4 : InnerProductSpace ℝ X] [inst_5 : CompleteSpace X]
  [inst_6 : NormedAddCommGroup U] [inst_7 : InnerProductSpace ℝ U] [inst_8 : CompleteSpace U] (S : H →L[ℝ] X)
  (K : U →L[ℝ] X) {C : ℝ},
  0 ≤ C →
    ((∀ (z : H), ∃ u, ‖u‖ ≤ C * ‖z‖ ∧ S z + K u = 0) ↔
      ∀ (φ : X), ‖(ContinuousLinearMap.adjoint S) φ‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) φ‖)
```

## observability_iff_control

Equivalence of observability and the existence of controls with the same nonnegative cost constant.

[PDEControl.Duality.Duality](PDEControl/Duality/Duality.lean#L123) · theorem

```lean
@PDEControl.Duality.observability_iff_control : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3} [inst : AddCommGroup E]
  [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [inst_4 : NormedAddCommGroup U]
  [inst_5 : InnerProductSpace ℝ U] [CompleteSpace U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ),
  0 ≤ C →
    ((∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) ↔
      ∀ (z : H), ∃ g, ‖g‖ ≤ C * ‖z‖ ∧ ∀ (φ : E), Inner.inner ℝ g (B φ) = -Inner.inner ℝ z (A φ))
```

## observability_implies_control

Use Riesz representation to obtain a control for each datum with the given cost bound.

[PDEControl.Duality.Duality](PDEControl/Duality/Duality.lean#L25) · theorem

```lean
@PDEControl.Duality.observability_implies_control : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3}
  [inst : AddCommGroup E] [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  [inst_4 : NormedAddCommGroup U] [inst_5 : InnerProductSpace ℝ U] [CompleteSpace U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U)
  (C : ℝ),
  0 ≤ C →
    (∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) →
      ∀ (z : H), ∃ g, ‖g‖ ≤ C * ‖z‖ ∧ ∀ (φ : E), Inner.inner ℝ g (B φ) = -Inner.inner ℝ z (A φ)
```

## observationFunctional

Pair the range factor with the negative of the initial datum.

[PDEControl.Duality.ObservationFunctional](PDEControl/Duality/ObservationFunctional.lean#L23) · def

```lean
@PDEControl.Duality.observationFunctional : {E : Type u_1} →
  {H : Type u_2} →
    {U : Type u_3} →
      [inst : AddCommGroup E] →
        [inst_1 : Module ℝ E] →
          [inst_2 : NormedAddCommGroup H] →
            [inst_3 : InnerProductSpace ℝ H] →
              [inst_4 : NormedAddCommGroup U] →
                [inst_5 : InnerProductSpace ℝ U] →
                  (A : E →ₗ[ℝ] H) → (B : E →ₗ[ℝ] U) → (C : ℝ) → (∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) → H → ↥B.range →L[ℝ] ℝ
```

## observationFunctional_apply

Expand the observation functional on an arbitrary range element.

[PDEControl.Duality.ObservationFunctional](PDEControl/Duality/ObservationFunctional.lean#L34) · theorem

```lean
@PDEControl.Duality.observationFunctional_apply : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3} [inst : AddCommGroup E]
  [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [inst_4 : NormedAddCommGroup U]
  [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ) (hobs : ∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) (z : H)
  (u : ↥B.range),
  (PDEControl.Duality.observationFunctional A B C hobs z) u =
    -Inner.inner ℝ z ((PDEControl.Duality.continuousRangeFactor A B C hobs) u)
```

## observationFunctional_bound

Bound the functional pointwise by C times the norms of the datum and the range element.

[PDEControl.Duality.ObservationFunctional](PDEControl/Duality/ObservationFunctional.lean#L66) · theorem

```lean
@PDEControl.Duality.observationFunctional_bound : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3} [inst : AddCommGroup E]
  [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [inst_4 : NormedAddCommGroup U]
  [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ) (hobs : ∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) (z : H)
  (u : ↥B.range), ‖(PDEControl.Duality.observationFunctional A B C hobs z) u‖ ≤ C * ‖z‖ * ‖u‖
```

## observationFunctional_norm_le

Bound the norm of the observation functional by C times the norm of the datum.

[PDEControl.Duality.ObservationFunctional](PDEControl/Duality/ObservationFunctional.lean#L99) · theorem

```lean
@PDEControl.Duality.observationFunctional_norm_le : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3}
  [inst : AddCommGroup E] [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  [inst_4 : NormedAddCommGroup U] [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ),
  0 ≤ C →
    ∀ (hobs : ∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) (z : H), ‖PDEControl.Duality.observationFunctional A B C hobs z‖ ≤ C * ‖z‖
```

## observationFunctional_on_image

Recover the signed duality pairing on observed test vectors.

[PDEControl.Duality.ObservationFunctional](PDEControl/Duality/ObservationFunctional.lean#L51) · theorem

```lean
@PDEControl.Duality.observationFunctional_on_image : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3}
  [inst : AddCommGroup E] [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  [inst_4 : NormedAddCommGroup U] [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ)
  (hobs : ∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) (z : H) (φ : E),
  (PDEControl.Duality.observationFunctional A B C hobs z) (B.rangeRestrict φ) = -Inner.inner ℝ z (A φ)
```

## ofBiSub

Bundle a jointly bounded map preserving differences in each argument as a continuous bilinear map.

[PDEControl.Duality.Selection](PDEControl/Duality/Selection.lean#L30) · def

```lean
@PDEControl.Duality.ofBiSub : {E : Type u_1} →
  {F : Type u_2} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℝ E] →
        [inst_2 : NormedAddCommGroup F] →
          [inst_3 : NormedSpace ℝ F] →
            {G : Type u_3} →
              [inst_4 : NormedAddCommGroup G] →
                [inst_5 : NormedSpace ℝ G] →
                  (f : E → F → G) →
                    (∀ (x y : E) (z : F), f (x - y) z = f x z - f y z) →
                      (∀ (x : E) (y z : F), f x (y - z) = f x y - f x z) →
                        (K : ℝ) → 0 ≤ K → (∀ (x : E) (y : F), ‖f x y‖ ≤ K * ‖x‖ * ‖y‖) → E →L[ℝ] F →L[ℝ] G
```

## ofSub

Turn a difference-preserving map with a linear growth bound into a bounded real linear map.

[PDEControl.Duality.Selection](PDEControl/Duality/Selection.lean#L15) · def

```lean
@PDEControl.Duality.ofSub : {E : Type u_1} →
  {F : Type u_2} →
    [inst : NormedAddCommGroup E] →
      [inst_1 : NormedSpace ℝ E] →
        [inst_2 : NormedAddCommGroup F] →
          [inst_3 : NormedSpace ℝ F] →
            (f : E → F) → (∀ (x y : E), f (x - y) = f x - f y) → (K : ℝ) → (∀ (x : E), ‖f x‖ ≤ K * ‖x‖) → E →L[ℝ] F
```

## pivot

The pivot embedding sends h to the functional v ↦ ⟪h,Jv⟫.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L22) · def

```lean
@PDEControl.Duality.pivot : {V : Type u_1} →
  {H : Type u_2} →
    [inst : NormedAddCommGroup V] →
      [inst_1 : NormedSpace ℝ V] →
        [inst_2 : NormedAddCommGroup H] →
          [inst_3 : InnerProductSpace ℝ H] → PDEControl.Duality.GelfandTriple V H → H →L[ℝ] StrongDual ℝ V
```

## pivot_apply

Evaluate the pivot embedding on a test vector.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L25) · theorem

```lean
@PDEControl.Duality.pivot_apply : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  (G : PDEControl.Duality.GelfandTriple V H) (h : H) (v : V),
  ((PDEControl.Duality.pivot G) h) v = Inner.inner ℝ h (G.J v)
```

## pivot_comp_injective

Injectivity of the composite into the energy dual.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L36) · theorem

```lean
@PDEControl.Duality.pivot_comp_injective : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  (G : PDEControl.Duality.GelfandTriple V H), Function.Injective ⇑(PDEControl.Duality.pivot G ∘SL G.J)
```

## pivot_injective

Density of the energy space makes the pivot embedding injective.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L32) · theorem

```lean
@PDEControl.Duality.pivot_injective : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  (G : PDEControl.Duality.GelfandTriple V H), Function.Injective ⇑(PDEControl.Duality.pivot G)
```

## pivot_norm

The pivot embedding has the same operator norm as the inclusion.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L29) · theorem

```lean
@PDEControl.Duality.pivot_norm : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  (G : PDEControl.Duality.GelfandTriple V H), ‖PDEControl.Duality.pivot G‖ = ‖G.J‖
```

## pivot_primitive

The continuous representative satisfies the dual Bochner primitive identity at every time.

[PDEControl.Duality.LionsMagenes](PDEControl/Duality/LionsMagenes.lean#L63) · theorem

```lean
@PDEControl.Duality.pivot_primitive : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [CompleteSpace V] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] {T : ℝ}
  {G : PDEControl.Duality.GelfandTriple V H} {u : ℝ → V} {d : ℝ → StrongDual ℝ V} [CompleteSpace H],
  0 < T →
    PDEControl.Duality.EnergyEvolution G T u d →
      ∃ w,
        ContinuousOn w (Set.Icc 0 T) ∧
          (fun t => G.J (u t)) =ᵐ[PDEControl.KdV.intervalMeasure T] w ∧
            ∀ t ∈ Set.Icc 0 T,
              (PDEControl.Duality.pivot G) (w t) = (PDEControl.Duality.pivot G) (w 0) + ∫ (r : ℝ) in 0..t, d r
```

## pivot_representative_unique

The Lions–Magenes representative is unique on the closed interval for positive time.

[PDEControl.Duality.LionsMagenes](PDEControl/Duality/LionsMagenes.lean#L42) · theorem

```lean
@PDEControl.Duality.pivot_representative_unique : ∀ {T : ℝ} {Y : Type u_1} [inst : MetricSpace Y],
  0 < T →
    ∀ {w z : ℝ → Y},
      ContinuousOn w (Set.Icc 0 T) →
        ContinuousOn z (Set.Icc 0 T) → w =ᵐ[PDEControl.KdV.intervalMeasure T] z → Set.EqOn w z (Set.Icc 0 T)
```

## pivot_shift_coercive

A Gårding estimate yields coercivity after shifting the form by the pivot pairing.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L40) · theorem

```lean
@PDEControl.Duality.pivot_shift_coercive : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  (G : PDEControl.Duality.GelfandTriple V H) {A : V →L[ℝ] StrongDual ℝ V} {α β : ℝ},
  0 < α → (∀ (x : V), α * ‖x‖ ^ 2 - β * ‖G.J x‖ ^ 2 ≤ (A x) x) → IsCoercive (A + β • PDEControl.Duality.pivot G ∘SL G.J)
```

## pivot_weak_evolution

A continuous representative in the pivot space satisfies the existing weak dual evolution.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L53) · theorem

```lean
@PDEControl.Duality.pivot_weak_evolution : ∀ {V : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H]
  {G : PDEControl.Duality.GelfandTriple V H} {T : ℝ} {u : ℝ → V} {d : ℝ → StrongDual ℝ V},
  PDEControl.Duality.EnergyEvolution G T u d →
    ∀ {w : ℝ → H},
      ContinuousOn w (Set.Icc 0 T) →
        (fun t => G.J (u t)) =ᵐ[PDEControl.KdV.intervalMeasure T] w →
          PDEControl.Duality.WeakEvolution T (fun t => (PDEControl.Duality.pivot G) (w t)) d
```

## positive_tail_bound

A positive sequence bounded below on a tail is bounded away from zero.

[PDEControl.Duality.LocalMass](PDEControl/Duality/LocalMass.lean#L28) · theorem

```lean
@PDEControl.Duality.positive_tail_bound : ∀ (f : ℕ → ℝ),
  (∀ (n : ℕ), 0 < f n) → ∀ (N : ℕ) {c : ℝ}, 0 < c → (∀ n ≥ N, c ≤ f n) → ∃ δ, 0 < δ ∧ ∀ (n : ℕ), δ ≤ f n
```

## PDEControl.Duality.primitiveCLM

Primitive as a bounded linear operator on L².

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L136) · def

```lean
@PDEControl.Duality.primitiveCLM : {L : ℝ} → 0 ≤ L → ↥(PDEControl.KdV.IntervalL2 L) →L[ℝ] ↥(PDEControl.KdV.IntervalL2 L)
```

## PDEControl.Duality.primitiveCLM_ae

Represent the L² primitive almost everywhere by interval integration.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L146) · theorem

```lean
@PDEControl.Duality.primitiveCLM_ae : ∀ {L : ℝ} (h : 0 ≤ L) (g : ↥(PDEControl.KdV.IntervalL2 L)),
  ↑↑((PDEControl.Duality.primitiveCLM h) g) =ᵐ[PDEControl.KdV.intervalMeasure L] fun x => ∫ (t : ℝ) in 0..x, ↑↑g t
```

## PDEControl.Duality.primitiveProfileCLM

Bounded linear primitive with continuous values.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L117) · def

```lean
@PDEControl.Duality.primitiveProfileCLM : {L : ℝ} →
  0 ≤ L → ↥(PDEControl.KdV.IntervalL2 L) →L[ℝ] PDEControl.Duality.OnSegment L ℝ
```

## PDEControl.Duality.primitive_l2_bound

Bound a primitive by the square root of the interval length times the L² norm.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L44) · theorem

```lean
@PDEControl.Duality.primitive_l2_bound : ∀ {L x : ℝ},
  x ∈ Set.Icc 0 L → ∀ (v : ↥(PDEControl.KdV.IntervalL2 L)), |∫ (s : ℝ) in 0..x, ↑↑v s| ≤ √L * ‖v‖
```

## PDEControl.Duality.probability_energy_event

Conditional energy integrates to the unconditional second moment on each past event.

[PDEControl.Duality.ProbabilityMoments](PDEControl/Duality/ProbabilityMoments.lean#L27) · theorem

```lean
@PDEControl.Duality.probability_energy_event : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] {X : Ω → H} [MeasureTheory.IsProbabilityMeasure μ],
  m ≤ m₀ →
    MeasureTheory.MemLp X 2 μ →
      ∀ {s : Set Ω},
        MeasurableSet[m] s → ∫ (ω : Ω) in s, PDEControl.Duality.conditionalEnergy μ m X ω ∂μ = ∫ (ω : Ω) in s, ‖X ω‖ ^ 2 ∂μ
```

## PDEControl.Duality.probability_mean_iff_events

An adapted Banach-valued candidate equals the conditional mean iff it agrees on every past event.

[PDEControl.Duality.ProbabilityMoments](PDEControl/Duality/ProbabilityMoments.lean#L63) · theorem

```lean
@PDEControl.Duality.probability_mean_iff_events : ∀ {Ω : Type u_1} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} {E : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [CompleteSpace E] [MeasureTheory.IsProbabilityMeasure μ],
  m ≤ m₀ →
    ∀ {U W : Ω → E},
      MeasureTheory.Integrable U μ →
        MeasureTheory.Integrable W μ →
          AEStronglyMeasurable[m] W μ →
            (W =ᵐ[μ] μ[U | m] ↔ ∀ (s : Set Ω), MeasurableSet[m] s → ∫ (ω : Ω) in s, W ω ∂μ = ∫ (ω : Ω) in s, U ω ∂μ)
```

## PDEControl.Duality.probability_orthogonal_iff_events

Conditional orthogonality is equivalent to zero integrated inner product on all past events.

[PDEControl.Duality.ProbabilityMoments](PDEControl/Duality/ProbabilityMoments.lean#L42) · theorem

```lean
@PDEControl.Duality.probability_orthogonal_iff_events : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H}
  [MeasureTheory.IsProbabilityMeasure μ] [CompleteSpace H],
  m ≤ m₀ →
    MeasureTheory.MemLp X 2 μ →
      MeasureTheory.MemLp Y 2 μ →
        (PDEControl.Duality.conditionalPairing μ m X Y =ᵐ[μ] 0 ↔
          ∀ (s : Set Ω), MeasurableSet[m] s → ∫ (ω : Ω) in s, Inner.inner ℝ (X ω) (Y ω) ∂μ = 0)
```

## PDEControl.Duality.probability_pairing_event

The conditional pairing represents the inner product on every past event.

[PDEControl.Duality.ProbabilityMoments](PDEControl/Duality/ProbabilityMoments.lean#L33) · theorem

```lean
@PDEControl.Duality.probability_pairing_event : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H}
  [MeasureTheory.IsProbabilityMeasure μ] [CompleteSpace H],
  m ≤ m₀ →
    MeasureTheory.MemLp X 2 μ →
      MeasureTheory.MemLp Y 2 μ →
        ∀ {s : Set Ω},
          MeasurableSet[m] s →
            ∫ (ω : Ω) in s, PDEControl.Duality.conditionalPairing μ m X Y ω ∂μ =
              ∫ (ω : Ω) in s, Inner.inner ℝ (X ω) (Y ω) ∂μ
```

## PDEControl.Duality.probability_polarization

Conditional polarization on a probability space with a subordinate information field.

[PDEControl.Duality.ProbabilityMoments](PDEControl/Duality/ProbabilityMoments.lean#L12) · theorem

```lean
@PDEControl.Duality.probability_polarization : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H}
  [MeasureTheory.IsProbabilityMeasure μ],
  m ≤ m₀ →
    MeasureTheory.MemLp X 2 μ →
      MeasureTheory.MemLp Y 2 μ →
        PDEControl.Duality.conditionalPairing μ m X Y =ᵐ[μ] fun ω =>
          (PDEControl.Duality.conditionalEnergy μ m (X + Y) ω - PDEControl.Duality.conditionalEnergy μ m X ω -
              PDEControl.Duality.conditionalEnergy μ m Y ω) /
            2
```

## PDEControl.Duality.probability_pythagoras_iff

Conditional Pythagoras for square-integrable random vectors given a sub-sigma-algebra.

[PDEControl.Duality.ProbabilityMoments](PDEControl/Duality/ProbabilityMoments.lean#L19) · theorem

```lean
@PDEControl.Duality.probability_pythagoras_iff : ∀ {Ω : Type u_1} {H : Type u_2} {m m₀ : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] {X Y : Ω → H}
  [MeasureTheory.IsProbabilityMeasure μ],
  m ≤ m₀ →
    MeasureTheory.MemLp X 2 μ →
      MeasureTheory.MemLp Y 2 μ →
        (PDEControl.Duality.conditionalEnergy μ m (X + Y) =ᵐ[μ]
            PDEControl.Duality.conditionalEnergy μ m X + PDEControl.Duality.conditionalEnergy μ m Y ↔
          PDEControl.Duality.conditionalPairing μ m X Y =ᵐ[μ] 0)
```

## PDEControl.Duality.profileToLp

Bounded linear map from continuous profiles to L².

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L84) · def

```lean
@PDEControl.Duality.profileToLp : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {L : ℝ} →
        0 ≤ L → PDEControl.Duality.OnSegment L E →L[ℝ] ↥(MeasureTheory.Lp E 2 (PDEControl.KdV.intervalMeasure L))
```

## PDEControl.Duality.profileToLp_ae

The L² image agrees almost everywhere with the clamped profile.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L142) · theorem

```lean
@PDEControl.Duality.profileToLp_ae : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {b : ℝ}
  (h : 0 ≤ b) (f : PDEControl.Duality.OnSegment b E),
  ↑↑((PDEControl.Duality.profileToLp h) f) =ᵐ[PDEControl.KdV.intervalMeasure b] PDEControl.Duality.flattenProfile h f
```

## profile_memLp

A continuous time profile times a fixed direction defines a square-integrable input.

[PDEControl.Duality.MomentMethod](PDEControl/Duality/MomentMethod.lean#L27) · theorem

```lean
@PDEControl.Duality.profile_memLp : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  {T : ℝ} {q : ℝ → ℝ},
  Continuous q →
    ∀ (v : H), MeasureTheory.MemLp (fun t => q t • v) 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T))
```

## profile_norm

Exact L² cost of a separated time and space profile.

[PDEControl.Duality.MomentMethod](PDEControl/Duality/MomentMethod.lean#L35) · theorem

```lean
@PDEControl.Duality.profile_norm : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  {T : ℝ} {q : ℝ → ℝ} (h : Continuous q) (v : H),
  ‖MeasureTheory.MemLp.toLp (fun t => q t • v) (PDEControl.Duality.profile_memLp h v)‖ =
    √(∫ (t : ℝ) in Set.Ioc 0 T, q t ^ 2) * ‖v‖
```

## quadratic_reachability

Reach a target under a quadratic perturbation of an observable linear endpoint map.

[PDEControl.Duality.QuadraticControl](PDEControl/Duality/QuadraticControl.lean#L20) · theorem

```lean
@PDEControl.Duality.quadratic_reachability : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) (Q : U →L[ℝ] U →L[ℝ] X) {C R : ℝ},
  0 ≤ C →
    (∀ (φ : X), ‖φ‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) φ‖) →
      0 ≤ R → C * ‖Q‖ * R ≤ 1 / 4 → ∀ (z : X), C * ‖z‖ ≤ R / 2 → ∃ u, ‖u‖ ≤ R ∧ K u + (Q u) u = z
```

## rangeFactor

Factor A through the algebraic range of B using kernel inclusion.

[PDEControl.Duality.RangeFactor](PDEControl/Duality/RangeFactor.lean#L63) · def

```lean
@PDEControl.Duality.rangeFactor : {E : Type u_1} →
  {H : Type u_2} →
    {U : Type u_3} →
      [inst : AddCommGroup E] →
        [inst_1 : Module ℝ E] →
          [inst_2 : NormedAddCommGroup H] →
            [inst_3 : InnerProductSpace ℝ H] →
              [inst_4 : NormedAddCommGroup U] →
                [inst_5 : InnerProductSpace ℝ U] → (A : E →ₗ[ℝ] H) → (B : E →ₗ[ℝ] U) → B.ker ≤ A.ker → ↥B.range →ₗ[ℝ] H
```

## rangeFactor_bound

Transfer the observability estimate to every element of the range of B.

[PDEControl.Duality.RangeFactor](PDEControl/Duality/RangeFactor.lean#L90) · theorem

```lean
@PDEControl.Duality.rangeFactor_bound : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3} [inst : AddCommGroup E]
  [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [inst_4 : NormedAddCommGroup U]
  [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ),
  (∀ (φ : E), ‖A φ‖ ≤ C * ‖B φ‖) →
    ∀ (hker : B.ker ≤ A.ker) (u : ↥B.range), ‖(PDEControl.Duality.rangeFactor A B hker) u‖ ≤ C * ‖u‖
```

## rangeFactor_on_image

Evaluate the range factor on an observed vector.

[PDEControl.Duality.RangeFactor](PDEControl/Duality/RangeFactor.lean#L73) · theorem

```lean
@PDEControl.Duality.rangeFactor_on_image : ∀ {E : Type u_1} {H : Type u_2} {U : Type u_3} [inst : AddCommGroup E]
  [inst_1 : Module ℝ E] [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [inst_4 : NormedAddCommGroup U]
  [inst_5 : InnerProductSpace ℝ U] (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (hker : B.ker ≤ A.ker) (φ : E),
  (PDEControl.Duality.rangeFactor A B hker) (B.rangeRestrict φ) = A φ
```

## PDEControl.Duality.rePart

Real part as a bounded real linear operator.

[PDEControl.Duality.ComplexJets](PDEControl/Duality/ComplexJets.lean#L73) · def

```lean
@PDEControl.Duality.rePart : (L : ℝ) → ↥(PDEControl.Duality.IntervalCL2 L) →L[ℝ] ↥(PDEControl.KdV.IntervalL2 L)
```

## real_heat_moment

Real moments obtained by taking the real part of the complex biorthogonal system.

[PDEControl.Duality.HeatMoments](PDEControl/Duality/HeatMoments.lean#L31) · theorem

```lean
@PDEControl.Duality.real_heat_moment : ∀ {a : ℝ} {w : ℝ → ℂ},
  Continuous w →
    ∀ (m n : ℕ),
      (∫ (s : ℝ) in Set.Icc 0 a, Star.star (w s) * Fourier.heatExponential m s = if m = n then 1 else 0) →
        ∫ (s : ℝ) in Set.Icc 0 a, (w s).re * Real.exp (PDEControl.Duality.heatRate m * Real.pi ^ 2 * s) =
          if m = n then 1 else 0
```

## rectangle_heat_null

Local null control on the space-time rectangle for every finite Dirichlet heat truncation.

[PDEControl.Duality.LocalHeat](PDEControl/Duality/LocalHeat.lean#L84) · theorem

```lean
@PDEControl.Duality.rectangle_heat_null : ∀ (N : ℕ) {a b T : ℝ},
  a < b →
    0 < T →
      ∀ (ν : MeasureTheory.Measure (↑(Set.Icc a b) × ↑(Set.Icc 0 T))) [inst : MeasureTheory.IsFiniteMeasure ν]
        [ν.IsOpenPosMeasure],
        ∃ L,
          ∀ (c : EuclideanSpace ℝ (Fin N)),
            (PDEControl.Duality.dirichletFlow N T) c +
                (ContinuousLinearMap.adjoint
                    (PDEControl.Duality.heatSensor ν
                      { toFun := fun z => ↑z.1, continuous_toFun := PDEControl.Duality.rectangle_heat_null._proof_1 }
                      { toFun := fun z => T - ↑z.2,
                        continuous_toFun := PDEControl.Duality.rectangle_heat_null._proof_2 }
                      N))
                  (L c) =
              0
```

## PDEControl.Duality.rightTraceCLM

Evaluate the primitive at the right endpoint.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L139) · def

```lean
@PDEControl.Duality.rightTraceCLM : {L : ℝ} → 0 ≤ L → ↥(PDEControl.KdV.IntervalL2 L) →L[ℝ] ℝ
```

## right_inverse_of_observability

A lower observation bound supplies a bounded linear right inverse with the same cost.

[PDEControl.Duality.QuadraticControl](PDEControl/Duality/QuadraticControl.lean#L12) · theorem

```lean
@PDEControl.Duality.right_inverse_of_observability : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) {C : ℝ},
  0 ≤ C → (∀ (φ : X), ‖φ‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) φ‖) → ∃ L, ‖L‖ ≤ C ∧ ∀ (z : X), K (L z) = z
```

## rodClass

Restrict a continuous function to the rod as an L² class.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L12) · def

```lean
@PDEControl.Duality.rodClass : (u : ℝ → ℝ) → Continuous u → Papers.arxiv_2008_02094.HeatState
```

## rodCos

Normalized cosine companion of the Dirichlet wave.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L71) · def

```lean
@PDEControl.Duality.rodCos : ℕ → Papers.arxiv_2008_02094.HeatState
```

## rodEmbed

Embed a state into the dual of the Sobolev graph.

[PDEControl.Duality.HeatTime](PDEControl/Duality/HeatTime.lean#L12) · def

```lean
@PDEControl.Duality.rodEmbed : Papers.arxiv_2008_02094.HeatState →L[ℝ] ↥PDEControl.Duality.rodSpace →L[ℝ] ℝ
```

## rodFlux

Pair the gradient with the derivative of a Sobolev test.

[PDEControl.Duality.HeatTime](PDEControl/Duality/HeatTime.lean#L17) · def

```lean
@PDEControl.Duality.rodFlux : Papers.arxiv_2008_02094.HeatState →L[ℝ] ↥PDEControl.Duality.rodSpace →L[ℝ] ℝ
```

## rodFreq

Positive Dirichlet wave number.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L68) · def

```lean
@PDEControl.Duality.rodFreq : ℕ → ℝ
```

## rodSeries

Fourier synthesis of the spatial derivative.

[PDEControl.Duality.HeatGraph](PDEControl/Duality/HeatGraph.lean#L13) · def

```lean
@PDEControl.Duality.rodSeries : Papers.arxiv_2008_02094.HeatState → Papers.arxiv_2008_02094.HeatState
```

## rodSpace

Sobolev space H₀¹ represented by the graph of the distributional derivative of the zero extension.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L23) · def

```lean
@PDEControl.Duality.rodSpace : Submodule ℝ (Papers.arxiv_2008_02094.HeatState × Papers.arxiv_2008_02094.HeatState)
```

## rod_ac_congr

The closed interval values determine the scalar evolution.

[PDEControl.Duality.HeatScalar](PDEControl/Duality/HeatScalar.lean#L19) · theorem

```lean
@PDEControl.Duality.rod_ac_congr : ∀ {T : ℝ} {u d v : ℝ → ℝ},
  0 ≤ T → PDEControl.Duality.RodAC T u d → Set.EqOn u v (Set.Icc 0 T) → PDEControl.Duality.RodAC T v d
```

## rod_balance

Bochner balance is the time primitive of the scalar variational equation.

[PDEControl.Duality.HeatBalance](PDEControl/Duality/HeatBalance.lean#L36) · theorem

```lean
@PDEControl.Duality.rod_balance : ∀ {T : ℝ} {x : Papers.arxiv_2008_02094.HeatState}
  {y f g : ℝ → Papers.arxiv_2008_02094.HeatState},
  MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
    MeasureTheory.MemLp g 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      ∀ (v w : Papers.arxiv_2008_02094.HeatState) {t : ℝ},
        t ∈ Set.Icc 0 T →
          (Inner.inner ℝ v (y t - x - ∫ (s : ℝ) in Set.Ioc 0 t, f s) + Inner.inner ℝ w (∫ (s : ℝ) in Set.Ioc 0 t, g s) =
              0 ↔
            Inner.inner ℝ v (y t) =
              Inner.inner ℝ v x + ∫ (s : ℝ) in 0..t, Inner.inner ℝ v (f s) - Inner.inner ℝ w (g s))
```

## rod_closed

Closedness of the Dirichlet graph in L² × L².

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L35) · theorem

```lean
@PDEControl.Duality.rod_closed : IsClosed ↑PDEControl.Duality.rodSpace
```

## rod_coeff

Green identity for an arbitrary weak Dirichlet state against one Fourier mode.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L100) · theorem

```lean
@PDEControl.Duality.rod_coeff : ∀ {y g : Papers.arxiv_2008_02094.HeatState},
  PDEControl.Duality.RodGradient y g →
    ∀ (n : ℕ),
      Inner.inner ℝ (PDEControl.Duality.rodCos n) g =
        PDEControl.Duality.rodFreq n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) y
```

## rod_cos_orthonormal

Orthogonality of the cosine gradients follows from the weak Green identity.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L114) · theorem

```lean
@PDEControl.Duality.rod_cos_orthonormal : Orthonormal ℝ PDEControl.Duality.rodCos
```

## rod_density

Extend an identity from individual modes to the full Sobolev test space.

[PDEControl.Duality.HeatBalance](PDEControl/Duality/HeatBalance.lean#L21) · theorem

```lean
@PDEControl.Duality.rod_density : ∀ (a b : Papers.arxiv_2008_02094.HeatState),
  (∀ (n : ℕ),
      Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) a +
          Inner.inner ℝ (PDEControl.Duality.rodFreq n • PDEControl.Duality.rodCos n) b =
        0) →
    ∀ (v w : Papers.arxiv_2008_02094.HeatState),
      PDEControl.Duality.RodGradient v w → Inner.inner ℝ v a + Inner.inner ℝ w b = 0
```

## rod_dissipation

Scalar dissipation estimate for one forced mode.

[PDEControl.Duality.HeatScalar](PDEControl/Duality/HeatScalar.lean#L84) · theorem

```lean
@PDEControl.Duality.rod_dissipation : ∀ {T : ℝ} {u d : ℝ → ℝ},
  0 ≤ T →
    ∀ {r : ℝ},
      1 ≤ r →
        (PDEControl.Duality.RodAC T u fun s => d s - r * u s) →
          MeasureTheory.IntegrableOn (fun s => d s ^ 2) (Set.Ioc 0 T) MeasureTheory.MeasureSpace.volume →
            ∫ (s : ℝ) in Set.Ioc 0 T, r * u s ^ 2 ≤ u 0 ^ 2 + ∫ (s : ℝ) in Set.Ioc 0 T, d s ^ 2
```

## rod_energy

Total integrated gradient energy is finite for general square integrable sources.

[PDEControl.Duality.HeatEnergy](PDEControl/Duality/HeatEnergy.lean#L47) · theorem

```lean
@PDEControl.Duality.rod_energy : ∀ {T : ℝ} {x : Papers.arxiv_2008_02094.HeatState}
  {y f : ℝ → Papers.arxiv_2008_02094.HeatState},
  0 ≤ T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      Set.EqOn y (PDEControl.Duality.heatPath x f) (Set.Icc 0 T) →
        Summable fun n =>
          ∫ (t : ℝ) in Set.Ioc 0 T,
            (PDEControl.Duality.rodFreq n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (y t)) ^ 2
```

## rod_forcing

Space-time Bessel bound for the forcing.

[PDEControl.Duality.HeatEnergy](PDEControl/Duality/HeatEnergy.lean#L32) · theorem

```lean
@PDEControl.Duality.rod_forcing : ∀ {T : ℝ} {f : ℝ → Papers.arxiv_2008_02094.HeatState},
  MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
    Summable fun n => ∫ (t : ℝ) in Set.Ioc 0 T, Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (f t) ^ 2
```

## rod_increment

Recover every increment by integrating the prescribed derivative.

[PDEControl.Duality.HeatScalar](PDEControl/Duality/HeatScalar.lean#L37) · theorem

```lean
@PDEControl.Duality.rod_increment : ∀ {T : ℝ} {u d : ℝ → ℝ},
  0 ≤ T → PDEControl.Duality.RodAC T u d → ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∫ (s : ℝ) in 0..t, d s = u t - u 0
```

## rod_inner

Physical inner product of two continuous representatives.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L43) · theorem

```lean
@PDEControl.Duality.rod_inner : ∀ {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v),
  Inner.inner ℝ (PDEControl.Duality.rodClass u hu) (PDEControl.Duality.rodClass v hv) =
    ∫ (z : ℝ) in 0..Real.pi, u z * v z
```

## rod_modal_balance

A Sobolev solution satisfies the mode balance with its actual weak derivative.

[PDEControl.Duality.HeatBalance](PDEControl/Duality/HeatBalance.lean#L51) · theorem

```lean
@PDEControl.Duality.rod_modal_balance : ∀ {T : ℝ} {x : Papers.arxiv_2008_02094.HeatState}
  {y f g : ℝ → Papers.arxiv_2008_02094.HeatState},
  MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
    MeasureTheory.MemLp g 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T),
          PDEControl.Duality.RodGradient (y s) (g s)) →
        ∀ (n : ℕ) {t : ℝ},
          t ∈ Set.Icc 0 T →
            (Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (y t - x - ∫ (s : ℝ) in Set.Ioc 0 t, f s) +
                  Inner.inner ℝ (PDEControl.Duality.rodFreq n • PDEControl.Duality.rodCos n)
                    (∫ (s : ℝ) in Set.Ioc 0 t, g s) =
                0 ↔
              Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (y t) =
                Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x +
                  ∫ (s : ℝ) in 0..t,
                    Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (f s) -
                      PDEControl.Duality.heatRate n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (y s))
```

## rod_mode_iff

Variation of constants for a single heat mode, in both directions.

[PDEControl.Duality.HeatScalar](PDEControl/Duality/HeatScalar.lean#L49) · theorem

```lean
@PDEControl.Duality.rod_mode_iff : ∀ {T : ℝ} {u d : ℝ → ℝ},
  0 ≤ T →
    ∀ (r a : ℝ),
      IntervalIntegrable d MeasureTheory.MeasureSpace.volume 0 T →
        ((u 0 = a ∧ PDEControl.Duality.RodAC T u fun s => d s - r * u s) ↔
          ∀ t ∈ Set.Icc 0 T, u t = Real.exp (-r * t) * (a + ∫ (s : ℝ) in 0..t, Real.exp (r * s) * d s))
```

## rod_modes

Sine mode equations with no extra regularity assumed on the trajectory.

[PDEControl.Duality.HeatModes](PDEControl/Duality/HeatModes.lean#L37) · theorem

```lean
@PDEControl.Duality.rod_modes : ∀ {T : ℝ} {x : Papers.arxiv_2008_02094.HeatState}
  {y f : ℝ → Papers.arxiv_2008_02094.HeatState},
  0 ≤ T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      (Set.EqOn y (PDEControl.Duality.heatPath x f) (Set.Icc 0 T) ↔
        y 0 = x ∧
          ∀ (n : ℕ),
            PDEControl.Duality.RodAC T (fun t => Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (y t)) fun s =>
              Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (f s) -
                PDEControl.Duality.heatRate n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (y s))
```

## rod_path

Scalar variation of constants for the Bochner trajectory.

[PDEControl.Duality.HeatModes](PDEControl/Duality/HeatModes.lean#L19) · theorem

```lean
@PDEControl.Duality.rod_path : ∀ {T : ℝ} {f : ℝ → Papers.arxiv_2008_02094.HeatState},
  MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
    ∀ (x : Papers.arxiv_2008_02094.HeatState) (n : ℕ) {t : ℝ},
      t ∈ Set.Icc 0 T →
        Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (PDEControl.Duality.heatPath x f t) =
          Real.exp (-PDEControl.Duality.heatRate n * t) *
            (Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x +
              ∫ (s : ℝ) in 0..t,
                Real.exp (PDEControl.Duality.heatRate n * s) *
                  Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) (f s))
```

## rod_primitive

Scalar integrated balance and its almost everywhere differential form.

[PDEControl.Duality.HeatScalar](PDEControl/Duality/HeatScalar.lean#L27) · theorem

```lean
@PDEControl.Duality.rod_primitive : ∀ {T : ℝ} {d : ℝ → ℝ} (a : ℝ),
  IntervalIntegrable d MeasureTheory.MeasureSpace.volume 0 T →
    PDEControl.Duality.RodAC T (fun t => a + ∫ (s : ℝ) in 0..t, d s) d
```

## rod_scale

Scalar multiplication commutes with restriction to the rod.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L81) · theorem

```lean
@PDEControl.Duality.rod_scale : ∀ (r : ℝ) {u : ℝ → ℝ} (h : Continuous u),
  r • PDEControl.Duality.rodClass u h =
    PDEControl.Duality.rodClass (fun z => r * u z) (Continuous.mul continuous_const h)
```

## rod_series

Convergence in the graph of the Dirichlet derivative.

[PDEControl.Duality.HeatGraph](PDEControl/Duality/HeatGraph.lean#L22) · theorem

```lean
@PDEControl.Duality.rod_series : ∀ {x : Papers.arxiv_2008_02094.HeatState},
  (Summable fun n => (PDEControl.Duality.rodFreq n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x) ^ 2) →
    HasSum
        (fun n =>
          (PDEControl.Duality.rodFreq n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x) •
            PDEControl.Duality.rodCos n)
        (PDEControl.Duality.rodSeries x) ∧
      PDEControl.Duality.RodGradient x (PDEControl.Duality.rodSeries x) ∧
        ‖PDEControl.Duality.rodSeries x‖ ^ 2 =
          ∑' (n : ℕ), (PDEControl.Duality.rodFreq n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x) ^ 2
```

## rod_sine

Normalized sines have their classical spatial representatives.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L74) · theorem

```lean
@PDEControl.Duality.rod_sine : ∀ (n : ℕ),
  Papers.arxiv_2008_02094.sineBasis n =
    PDEControl.Duality.rodClass (fun z => √(2 / Real.pi) * Real.sin (PDEControl.Duality.rodFreq n * z))
      (PDEControl.Duality.rod_sine._proof_1 n)
```

## rod_smooth

Classical integration by parts places smooth zero-trace data in the weak graph.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L57) · theorem

```lean
@PDEControl.Duality.rod_smooth : ∀ {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v),
  (∀ (z : ℝ), HasDerivAt u (v z) z) →
    u 0 = 0 →
      u Real.pi = 0 →
        PDEControl.Duality.RodGradient (PDEControl.Duality.rodClass u hu) (PDEControl.Duality.rodClass v hv)
```

## rod_source

Integrable source projected onto a mode.

[PDEControl.Duality.HeatModes](PDEControl/Duality/HeatModes.lean#L14) · theorem

```lean
@PDEControl.Duality.rod_source : ∀ {T : ℝ} {f : ℝ → Papers.arxiv_2008_02094.HeatState},
  MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
    ∀ (v : Papers.arxiv_2008_02094.HeatState),
      MeasureTheory.IntegrableOn (fun s => Inner.inner ℝ v (f s)) (Set.Ioc 0 T) MeasureTheory.MeasureSpace.volume
```

## rod_state_sum

Parseval expansion of the state.

[PDEControl.Duality.HeatGraph](PDEControl/Duality/HeatGraph.lean#L17) · theorem

```lean
@PDEControl.Duality.rod_state_sum : ∀ (x : Papers.arxiv_2008_02094.HeatState),
  HasSum (fun n => Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x • Papers.arxiv_2008_02094.sineBasis n) x
```

## rod_test_sum

Every Sobolev test can be approximated simultaneously with its derivative.

[PDEControl.Duality.HeatGraph](PDEControl/Duality/HeatGraph.lean#L63) · theorem

```lean
@PDEControl.Duality.rod_test_sum : ∀ {x w : Papers.arxiv_2008_02094.HeatState},
  PDEControl.Duality.RodGradient x w →
    HasSum
      (fun n =>
        (PDEControl.Duality.rodFreq n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x) •
          PDEControl.Duality.rodCos n)
      w
```

## rod_time_derivative

The distributional time derivative is one square integrable dual-valued function.

[PDEControl.Duality.HeatTime](PDEControl/Duality/HeatTime.lean#L22) · theorem

```lean
@PDEControl.Duality.rod_time_derivative : ∀ {T : ℝ} {x : Papers.arxiv_2008_02094.HeatState}
  {y f : ℝ → Papers.arxiv_2008_02094.HeatState},
  0 ≤ T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      PDEControl.Duality.RodWeak T x f y →
        ∃ g,
          MeasureTheory.MemLp g 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) ∧
            (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T),
                PDEControl.Duality.RodGradient (y s) (g s)) ∧
              MeasureTheory.MemLp (fun t => PDEControl.Duality.rodEmbed (f t) - PDEControl.Duality.rodFlux (g t)) 2
                  (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) ∧
                ∀ (v : ↥PDEControl.Duality.rodSpace),
                  PDEControl.Duality.RodAC T (fun t => (PDEControl.Duality.rodEmbed (y t)) v) fun t =>
                    (PDEControl.Duality.rodEmbed (f t) - PDEControl.Duality.rodFlux (g t)) v
```

## rod_tonelli

Tonelli for nonnegative summable energies, including pointwise finiteness.

[PDEControl.Duality.HeatEnergy](PDEControl/Duality/HeatEnergy.lean#L13) · theorem

```lean
@PDEControl.Duality.rod_tonelli : ∀ {μ : MeasureTheory.Measure ℝ} {F : ℕ → ℝ → ℝ},
  (∀ (n : ℕ) (t : ℝ), 0 ≤ F n t) →
    (∀ (n : ℕ), MeasureTheory.Integrable (F n) μ) →
      (Summable fun n => ∫ (t : ℝ), F n t ∂μ) →
        (∀ᵐ (t : ℝ) ∂μ, Summable fun n => F n t) ∧ MeasureTheory.Integrable (fun t => ∑' (n : ℕ), F n t) μ
```

## rod_unique

The distributional derivative is unique, using sine tests with free normal derivative.

[PDEControl.Duality.HeatGraph](PDEControl/Duality/HeatGraph.lean#L48) · theorem

```lean
@PDEControl.Duality.rod_unique : ∀ {x a b : Papers.arxiv_2008_02094.HeatState},
  PDEControl.Duality.RodGradient x a → PDEControl.Duality.RodGradient x b → a = b
```

## rod_wave

Sine eigenfunctions and their derivatives are admissible variational tests.

[PDEControl.Duality.HeatSpace](PDEControl/Duality/HeatSpace.lean#L90) · theorem

```lean
@PDEControl.Duality.rod_wave : ∀ (n : ℕ),
  PDEControl.Duality.RodGradient (Papers.arxiv_2008_02094.sineBasis n)
    (PDEControl.Duality.rodFreq n • PDEControl.Duality.rodCos n)
```

## rod_weak_evolution

A Dirichlet heat solution satisfies the distributional evolution equation in H⁻¹.

[PDEControl.Duality.DualEvolution](PDEControl/Duality/DualEvolution.lean#L64) · theorem

```lean
@PDEControl.Duality.rod_weak_evolution : ∀ {T : ℝ},
  0 < T →
    ∀ {f u : ℝ → Papers.arxiv_2008_02094.HeatState} {x : Papers.arxiv_2008_02094.HeatState},
      MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
        PDEControl.Duality.RodWeak T x f u →
          ∃ g,
            MeasureTheory.MemLp g 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) ∧
              (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T),
                  PDEControl.Duality.RodGradient (u s) (g s)) ∧
                PDEControl.Duality.WeakEvolution T (fun t => PDEControl.Duality.rodEmbed (u t)) fun t =>
                  PDEControl.Duality.rodEmbed (f t) - PDEControl.Duality.rodFlux (g t)
```

## PDEControl.Duality.segmentProfile_memLp

A continuous segment profile defines square integrable data.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L78) · theorem

```lean
@PDEControl.Duality.segmentProfile_memLp : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] {L : ℝ} (h : 0 ≤ L)
  (f : PDEControl.Duality.OnSegment L E),
  MeasureTheory.MemLp (PDEControl.Duality.flattenProfile h f) 2 (PDEControl.KdV.intervalMeasure L)
```

## sensor_injective

A full-support measure detects every mode when the zero-time section covers an interval.

[PDEControl.Duality.LocalHeat](PDEControl/Duality/LocalHeat.lean#L27) · theorem

```lean
@PDEControl.Duality.sensor_injective : ∀ {N : ℕ} {Ω : Type u_1} [inst : TopologicalSpace Ω] [inst_1 : CompactSpace Ω]
  [inst_2 : MeasurableSpace Ω] [inst_3 : BorelSpace Ω] (μ : MeasureTheory.Measure Ω)
  [inst_4 : MeasureTheory.IsFiniteMeasure μ] (x t : C(Ω, ℝ)) [μ.IsOpenPosMeasure] {a b : ℝ},
  a < b → (∀ y ∈ Set.Ioo a b, ∃ z, x z = y ∧ t z = 0) → Function.Injective ⇑(PDEControl.Duality.heatSensor μ x t N)
```

## shifts_exist

Construct all positive shifts from an injective accretive inverse with dense range.

[PDEControl.Duality.Generator](PDEControl/Duality/Generator.lean#L34) · theorem

```lean
@PDEControl.Duality.shifts_exist : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  [CompleteSpace H] (G : H →L[ℝ] H),
  Function.Injective ⇑G → DenseRange ⇑G → (∀ (x : H), 0 ≤ Inner.inner ℝ (G x) x) → ∃ R, R.G = G
```

## sineBand

Finite Dirichlet expansion in unnormalized sine functions.

[PDEControl.Duality.IntervalSpectrum](PDEControl/Duality/IntervalSpectrum.lean#L18) · def

```lean
@PDEControl.Duality.sineBand : {N : ℕ} → EuclideanSpace ℝ (Fin N) → ℝ → ℝ
```

## sineHeat

Dirichlet heat evolution on the entire real L² space of (0,π).

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L18) · def

```lean
@PDEControl.Duality.sineHeat : ℝ → Papers.arxiv_2008_02094.HeatState → Papers.arxiv_2008_02094.HeatState
```

## sine_ext

Equality in the state space follows from equality of all sine moments.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L53) · theorem

```lean
@PDEControl.Duality.sine_ext : ∀ {x y : Papers.arxiv_2008_02094.HeatState},
  (∀ (n : ℕ),
      Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x = Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) y) →
    x = y
```

## sine_heat_add

Semigroup law on nonnegative times.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L65) · theorem

```lean
@PDEControl.Duality.sine_heat_add : ∀ {t s : ℝ},
  0 ≤ t →
    0 ≤ s →
      ∀ (x : Papers.arxiv_2008_02094.HeatState),
        PDEControl.Duality.sineHeat (t + s) x = PDEControl.Duality.sineHeat t (PDEControl.Duality.sineHeat s x)
```

## sine_heat_bound

Energy contraction at all times.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L73) · theorem

```lean
@PDEControl.Duality.sine_heat_bound : ∀ (t : ℝ) (x : Papers.arxiv_2008_02094.HeatState),
  ‖PDEControl.Duality.sineHeat t x‖ ≤ ‖x‖
```

## sine_heat_coeff

Fourier coefficient of the heat flow, adapted from the Google heat semigroup proof.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L38) · theorem

```lean
@PDEControl.Duality.sine_heat_coeff : ∀ (t : ℝ) (x : Papers.arxiv_2008_02094.HeatState) (k : ℕ),
  Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis k) (PDEControl.Duality.sineHeat t x) =
    PDEControl.Duality.heatWeight t k * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis k) x
```

## sine_heat_continuous

Strong continuity follows by dominated convergence of the squared coefficients.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L84) · theorem

```lean
@PDEControl.Duality.sine_heat_continuous : ∀ (x : Papers.arxiv_2008_02094.HeatState),
  Continuous fun t => PDEControl.Duality.sineHeat t x
```

## sine_heat_eigenvector

The heat propagator acts on every Dirichlet eigenfunction by its exact decay factor.

[PDEControl.Duality.HeatEigenfunctions](PDEControl/Duality/HeatEigenfunctions.lean#L30) · theorem

```lean
@PDEControl.Duality.sine_heat_eigenvector : ∀ {t : ℝ},
  0 ≤ t →
    ∀ (n : ℕ),
      PDEControl.Duality.sineHeat t (Papers.arxiv_2008_02094.sineBasis n) =
        Real.exp (-PDEControl.Duality.heatRate n * t) • Papers.arxiv_2008_02094.sineBasis n
```

## sine_heat_initial

No evolution takes place before time zero in the extended flow.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L59) · theorem

```lean
@PDEControl.Duality.sine_heat_initial : ∀ {t : ℝ},
  t ≤ 0 → ∀ (x : Papers.arxiv_2008_02094.HeatState), PDEControl.Duality.sineHeat t x = x
```

## sine_heat_joint

Joint continuity of the heat flow in time and L² state.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L105) · theorem

```lean
@PDEControl.Duality.sine_heat_joint : Continuous fun z => PDEControl.Duality.sineHeat z.1 z.2
```

## sine_heat_sum

Strong convergence of the sine series for arbitrary L² data.

[PDEControl.Duality.SineHeat](PDEControl/Duality/SineHeat.lean#L27) · theorem

```lean
@PDEControl.Duality.sine_heat_sum : ∀ (t : ℝ) (x : Papers.arxiv_2008_02094.HeatState),
  HasSum
    (fun n =>
      (PDEControl.Duality.heatWeight t n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) x) •
        Papers.arxiv_2008_02094.sineBasis n)
    (PDEControl.Duality.sineHeat t x)
```

## sine_mass_lower

High Dirichlet frequencies have a uniform amount of mass on an interval.

[PDEControl.Duality.LocalMass](PDEControl/Duality/LocalMass.lean#L10) · theorem

```lean
@PDEControl.Duality.sine_mass_lower : ∀ {a b k : ℝ},
  a < b → 0 < k → 2 / (b - a) ≤ k → (b - a) / 4 ≤ ∫ (x : ℝ) in a..b, Real.sin (k * x) ^ 2
```

## sine_moment

Recover each Fourier coefficient by integration over the full interval.

[PDEControl.Duality.IntervalSpectrum](PDEControl/Duality/IntervalSpectrum.lean#L56) · theorem

```lean
@PDEControl.Duality.sine_moment : ∀ {N : ℕ} (c : EuclideanSpace ℝ (Fin N)) (j : Fin N),
  ∫ (x : ℝ) in 0..Real.pi, PDEControl.Duality.sineBand c x * PDEControl.Duality.dirichletWave j x =
    c.ofLp j * (Real.pi / 2)
```

## sine_unique

Observation on any open subinterval determines every Dirichlet coefficient.

[PDEControl.Duality.IntervalSpectrum](PDEControl/Duality/IntervalSpectrum.lean#L67) · theorem

```lean
@PDEControl.Duality.sine_unique : ∀ {N : ℕ} {a b : ℝ},
  a < b → ∀ (c : EuclideanSpace ℝ (Fin N)), (∀ x ∈ Set.Ioo a b, PDEControl.Duality.sineBand c x = 0) → c = 0
```

## PDEControl.Duality.smoothControl

The L² class of a smooth compactly supported control on the open time interval.

[PDEControl.Duality.SmoothControls](PDEControl/Duality/SmoothControls.lean#L14) · def

```lean
@PDEControl.Duality.smoothControl : {T : ℝ} → PDEControl.KdV.SmoothInput T → ↥(PDEControl.KdV.IntervalL2 T)
```

## PDEControl.Duality.smooth_approximate_iff

Approximate controllability by smooth controls is equivalent to adjoint injectivity.

[PDEControl.Duality.SmoothControls](PDEControl/Duality/SmoothControls.lean#L66) · theorem

```lean
@PDEControl.Duality.smooth_approximate_iff : ∀ {T : ℝ} {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : CompleteSpace H] (K : ↥(PDEControl.KdV.IntervalL2 T) →L[ℝ] H),
  Dense (⇑K '' ↑(PDEControl.KdV.smoothSubspace T)) ↔ Function.Injective ⇑(ContinuousLinearMap.adjoint K)
```

## PDEControl.Duality.smooth_control_approx

Every L² input can be approximated to any positive tolerance by a smooth control.

[PDEControl.Duality.SmoothControls](PDEControl/Duality/SmoothControls.lean#L49) · theorem

```lean
@PDEControl.Duality.smooth_control_approx : ∀ {T : ℝ} (x : ↥(PDEControl.KdV.IntervalL2 T)) {ε : ℝ},
  0 < ε → ∃ g, Dist.dist x (PDEControl.Duality.smoothControl g) < ε
```

## PDEControl.Duality.smooth_control_pair

Evaluation of a smooth test against an L² signal.

[PDEControl.Duality.SmoothControls](PDEControl/Duality/SmoothControls.lean#L17) · theorem

```lean
@PDEControl.Duality.smooth_control_pair : ∀ {T : ℝ} (g : PDEControl.KdV.SmoothInput T)
  (x : ↥(PDEControl.KdV.IntervalL2 T)),
  Inner.inner ℝ (PDEControl.Duality.smoothControl g) x = ∫ (t : ℝ), g t * ↑↑x t ∂PDEControl.KdV.intervalMeasure T
```

## PDEControl.Duality.smooth_control_rod

On the heat rod, compactly supported controls and continuous restrictions represent the same L² class.

[PDEControl.Duality.RodDirichlet](PDEControl/Duality/RodDirichlet.lean#L11) · theorem

```lean
@PDEControl.Duality.smooth_control_rod : ∀ (φ : PDEControl.KdV.SmoothInput Real.pi),
  PDEControl.Duality.smoothControl φ = PDEControl.Duality.rodClass (⇑φ) (ContDiff.continuous (TestFunction.contDiff φ))
```

## PDEControl.Duality.smooth_control_separates

Smooth compactly supported time tests separate real L² signals.

[PDEControl.Duality.SmoothControls](PDEControl/Duality/SmoothControls.lean#L26) · theorem

```lean
@PDEControl.Duality.smooth_control_separates : ∀ {T : ℝ} {x : ↥(PDEControl.KdV.IntervalL2 T)},
  (∀ (g : PDEControl.KdV.SmoothInput T), Inner.inner ℝ (PDEControl.Duality.smoothControl g) x = 0) → x = 0
```

## PDEControl.Duality.smooth_control_weak_derivative

Every smooth test pair has the indicated distributional derivative.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L41) · theorem

```lean
@PDEControl.Duality.smooth_control_weak_derivative : ∀ {L : ℝ},
  0 < L →
    ∀ (φ : PDEControl.KdV.SmoothInput L),
      PDEControl.KdV.HasIntervalWeakDeriv L ↑↑(PDEControl.Duality.smoothControl φ)
        ↑↑(PDEControl.Duality.smoothControl (PDEControl.KdV.testDerivative φ))
```

## PDEControl.Duality.smooth_controls_dense

Smooth controls supported away from both endpoints are dense in real L².

[PDEControl.Duality.SmoothControls](PDEControl/Duality/SmoothControls.lean#L40) · theorem

```lean
@PDEControl.Duality.smooth_controls_dense : ∀ (T : ℝ), Dense ↑(PDEControl.KdV.smoothSubspace T)
```

## PDEControl.Duality.smooth_reachable_closure

Smooth controls and L² controls give the same closed reachable set.

[PDEControl.Duality.SmoothControls](PDEControl/Duality/SmoothControls.lean#L59) · theorem

```lean
@PDEControl.Duality.smooth_reachable_closure : ∀ {T : ℝ} {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (K : ↥(PDEControl.KdV.IntervalL2 T) →L[ℝ] H),
  closure (⇑K '' ↑(PDEControl.KdV.smoothSubspace T)) = closure (Set.range ⇑K)
```

## PDEControl.Duality.sobolevProfile

Reconstruct a continuous profile from a value and derivative using a mean correction.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L171) · def

```lean
@PDEControl.Duality.sobolevProfile : {L : ℝ} →
  0 ≤ L → ↥(PDEControl.KdV.IntervalL2 L) × ↥(PDEControl.KdV.IntervalL2 L) →L[ℝ] PDEControl.Duality.OnSegment L ℝ
```

## PDEControl.Duality.sobolevProfile_ae

On the weak derivative graph the reconstructed profile agrees with the value almost everywhere.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L184) · theorem

```lean
@PDEControl.Duality.sobolevProfile_ae : ∀ {L : ℝ} (hL : 0 < L) (a b : ↥(PDEControl.KdV.IntervalL2 L)),
  PDEControl.KdV.HasIntervalWeakDeriv L ↑↑a ↑↑b →
    ↑↑a =ᵐ[PDEControl.KdV.intervalMeasure L]
      PDEControl.Duality.flattenProfile (LT.lt.le hL) ((PDEControl.Duality.sobolevProfile (LT.lt.le hL)) (a, b))
```

## PDEControl.Duality.sobolevProfile_joint

Continuous parameter curves for the value and gradient yield a jointly continuous reconstruction.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L203) · theorem

```lean
@PDEControl.Duality.sobolevProfile_joint : ∀ {L T : ℝ} (hL : 0 ≤ L) (a b : ℝ → ↥(PDEControl.KdV.IntervalL2 L)),
  ContinuousOn a (Set.Icc 0 T) →
    ContinuousOn b (Set.Icc 0 T) →
      ContinuousOn
        (fun p => PDEControl.Duality.flattenProfile hL ((PDEControl.Duality.sobolevProfile hL) (a p.1, b p.1)) p.2)
        (Set.Icc 0 T ×ˢ Set.Icc 0 L)
```

## PDEControl.Duality.sobolevProfile_time

Differentiate the reconstructed profile at a fixed spatial point along differentiable data.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L212) · theorem

```lean
@PDEControl.Duality.sobolevProfile_time : ∀ {L T t : ℝ} (hL : 0 ≤ L) (a b : ℝ → ↥(PDEControl.KdV.IntervalL2 L))
  (a' b' : ↥(PDEControl.KdV.IntervalL2 L)),
  HasDerivWithinAt a a' (Set.Icc 0 T) t →
    HasDerivWithinAt b b' (Set.Icc 0 T) t →
      ∀ (x : ℝ),
        HasDerivWithinAt
          (fun s => PDEControl.Duality.flattenProfile hL ((PDEControl.Duality.sobolevProfile hL) (a s, b s)) x)
          (PDEControl.Duality.flattenProfile hL ((PDEControl.Duality.sobolevProfile hL) (a', b')) x) (Set.Icc 0 T) t
```

## PDEControl.Duality.sobolevResidual

Bounded linear residual measuring agreement with Sobolev reconstruction.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L221) · def

```lean
@PDEControl.Duality.sobolevResidual : {L : ℝ} →
  0 ≤ L → ↥(PDEControl.KdV.IntervalL2 L) × ↥(PDEControl.KdV.IntervalL2 L) →L[ℝ] ↥(PDEControl.KdV.IntervalL2 L)
```

## spatial_carleman

Spatial Carleman estimate for the factored operator (∂ + r)(∂ + l) on clamped tests.

[PDEControl.Duality.SpatialCarleman](PDEControl/Duality/SpatialCarleman.lean#L10) · theorem

```lean
@PDEControl.Duality.spatial_carleman : ∀ {a b s : ℝ},
  a ≤ b →
    0 ≤ s →
      ∀ (l r : ℝ) {u v w : ℝ → ℝ},
        (∀ x ∈ Set.Icc a b, HasDerivAt u (v x) x) →
          (∀ x ∈ Set.Icc a b, HasDerivAt v (w x) x) →
            ContinuousOn w (Set.Icc a b) →
              u a = 0 →
                u b = 0 →
                  v a = 0 →
                    v b = 0 →
                      (2 * s) ^ 2 * ∫ (x : ℝ) in a..b, (Real.exp (s * x ^ 2) * u x) ^ 2 ≤
                        ∫ (x : ℝ) in a..b, (Real.exp (s * x ^ 2) * (w x + l * v x + r * (v x + l * u x))) ^ 2
```

## PDEControl.Duality.spatial_gronwall

Continuous scalar integral inequality with a nonnegative variable coefficient.

[PDEControl.Duality.TrajectoryComparison](PDEControl/Duality/TrajectoryComparison.lean#L13) · theorem

```lean
@PDEControl.Duality.spatial_gronwall : ∀ {a x d : ℝ} {f g : ℝ → ℝ},
  a ≤ x →
    Continuous f →
      Continuous g →
        (∀ t ∈ Set.Icc a x, 0 ≤ g t) →
          (∀ t ∈ Set.Icc a x, f t ≤ d + ∫ (y : ℝ) in a..t, f y * g y) → f x ≤ d * Real.exp (∫ (t : ℝ) in a..x, g t)
```

## spatial_laplacian_carleman

Weighted estimate for the one-dimensional Laplacian minus a nonnegative potential k².

[PDEControl.Duality.SpatialCarleman](PDEControl/Duality/SpatialCarleman.lean#L26) · theorem

```lean
@PDEControl.Duality.spatial_laplacian_carleman : ∀ {a b s : ℝ},
  a ≤ b →
    0 ≤ s →
      ∀ (k : ℝ) {u v w : ℝ → ℝ},
        (∀ x ∈ Set.Icc a b, HasDerivAt u (v x) x) →
          (∀ x ∈ Set.Icc a b, HasDerivAt v (w x) x) →
            ContinuousOn w (Set.Icc a b) →
              u a = 0 →
                u b = 0 →
                  v a = 0 →
                    v b = 0 →
                      (2 * s) ^ 2 * ∫ (x : ℝ) in a..b, (Real.exp (s * x ^ 2) * u x) ^ 2 ≤
                        ∫ (x : ℝ) in a..b, (Real.exp (s * x ^ 2) * (w x - k ^ 2 * u x)) ^ 2
```

## spectral_biorthogonal

A finite family biorthogonal to the observed basis yields a spectral inequality with explicit cost.

[PDEControl.Duality.SpectralObservation](PDEControl/Duality/SpectralObservation.lean#L18) · theorem

```lean
@PDEControl.Duality.spectral_biorthogonal : ∀ {ι : Type u_1} {H : Type u_2} {Y : Type u_3} [inst : DecidableEq ι]
  [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] [inst_3 : NormedAddCommGroup Y]
  [inst_4 : NormedSpace ℝ Y] (b : HilbertBasis ι ℝ H) (I : Finset ι) (B : H →L[ℝ] Y) (d : ι → Y →L[ℝ] ℝ),
  (∀ i ∈ I, ∀ j ∈ I, (d i) (B (b j)) = if i = j then 1 else 0) →
    ∀ (x : H),
      ‖(PDEControl.NS.Cutoff.finiteCut b (fun j => b j) I) x‖ ≤
        (∑ i ∈ I, ‖d i‖) * ‖B ((PDEControl.NS.Cutoff.finiteCut b (fun j => b j) I) x)‖
```

## spectral_of_reconstruction

A bounded reconstruction on a low frequency space gives its spectral inequality.

[PDEControl.Duality.SpectralObservation](PDEControl/Duality/SpectralObservation.lean#L13) · theorem

```lean
@PDEControl.Duality.spectral_of_reconstruction : ∀ {H : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] (B : H →L[ℝ] Y)
  (D : Y →L[ℝ] H) (x : H), D (B x) = x → ‖x‖ ≤ ‖D‖ * ‖B x‖
```

## spectral_projection

A finite spectral cutoff is idempotent.

[PDEControl.Duality.SpectralObservation](PDEControl/Duality/SpectralObservation.lean#L40) · theorem

```lean
@PDEControl.Duality.spectral_projection : ∀ {ι : Type u_1} {H : Type u_2} [DecidableEq ι] [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (I : Finset ι) (x : H),
  have P := PDEControl.NS.Cutoff.finiteCut b (fun j => b j) I;
  P (P x) = P x
```

## spectral_split

Transfer observation on a low frequency component to the whole state, retaining the tail.

[PDEControl.Duality.LebeauRobbiano](PDEControl/Duality/LebeauRobbiano.lean#L14) · theorem

```lean
@PDEControl.Duality.spectral_split : ∀ {H : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] (B : H →L[ℝ] Y),
  ‖B‖ ≤ 1 → ∀ (x p : H) {L : ℝ}, 1 ≤ L → ‖p‖ ≤ L * ‖B p‖ → ‖x‖ ^ 2 ≤ 8 * L ^ 2 * (‖B x‖ ^ 2 + ‖x - p‖ ^ 2)
```

## spectral_tail

Parseval transfers coefficient decay outside the observed band to a Hilbert tail estimate.

[PDEControl.Duality.SpectralObservation](PDEControl/Duality/SpectralObservation.lean#L51) · theorem

```lean
@PDEControl.Duality.spectral_tail : ∀ {ι : Type u_1} {H : Type u_2} [DecidableEq ι] [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (I : Finset ι) (x y : H) {r : ℝ},
  0 ≤ r →
    (∀ i ∉ I, PDEControl.NS.Cutoff.spectralEnergy b x i ≤ r * PDEControl.NS.Cutoff.spectralEnergy b y i) →
      ‖x - (PDEControl.NS.Cutoff.finiteCut b (fun j => b j) I) x‖ ^ 2 ≤ r * ‖y‖ ^ 2
```

## stokes_aubin_lions

Strong L² compactness on the Stokes pivot space from energy and dual derivative bounds.

[PDEControl.Duality.AubinLions](PDEControl/Duality/AubinLions.lean#L43) · theorem

```lean
@PDEControl.Duality.stokes_aubin_lions : ∀ {T : ℝ} {M N : NNReal} {k : ℕ} [inst : NeZero k]
  {D : Set (NoSlip.NS.Space k)} (hr : NoSlip.NS.Regular D) {v : ℕ → ℝ → NoSlip.Form.Energy D}
  {f : ℕ → ℝ → StrongDual ℝ (NoSlip.Form.Energy D)}
  (h : ∀ (n : ℕ), PDEControl.Duality.EnergyEvolution (PDEControl.Duality.stokes_triple hr) T (v n) (f n)),
  (∀ (n : ℕ), MeasureTheory.eLpNorm (v n) 2 (PDEControl.KdV.intervalMeasure T) ≤ ↑M) →
    (∀ (n : ℕ), MeasureTheory.eLpNorm (f n) 2 (PDEControl.KdV.intervalMeasure T) ≤ ↑N) →
      ∃ φ,
        StrictMono φ ∧
          ∃ g,
            Filter.Tendsto
              (fun n => (NoSlip.Form.inclusion hr).compLp (MeasureTheory.MemLp.toLp (v (φ n)) (h (φ n)).left))
              Filter.atTop (nhds g)
```

## stokes_dense

Every spectral vector is in the range of the variational inverse.

[PDEControl.Duality.StokesEvolution](PDEControl/Duality/StokesEvolution.lean#L13) · theorem

```lean
@PDEControl.Duality.stokes_dense : ∀ {d : ℕ} [inst : NeZero d] {D : Set (NoSlip.NS.Space d)} (hd : NoSlip.NS.Regular D),
  DenseRange ⇑(NoSlip.Form.inverse hd)
```

## stokes_distributed_null

Full-state null control for the Stokes heat equation with a pointwise cost estimate.

[PDEControl.Duality.StokesEvolution](PDEControl/Duality/StokesEvolution.lean#L97) · theorem

```lean
@PDEControl.Duality.stokes_distributed_null : ∀ {d : ℕ} [NeZero d] {D : Set (NoSlip.NS.Space d)} {T : ℝ},
  NoSlip.NS.Regular D →
    ∀ (s : NoSlip.Form.Spectrum D),
      0 < T →
        ∀ (x : NoSlip.NS.State D),
          ∃ f,
            IntervalIntegrable f MeasureTheory.MeasureSpace.volume 0 T ∧
              (∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ T⁻¹ * ‖x‖) ∧ (s.heat T) x + ∫ (r : ℝ) in 0..T, (s.heat (T - r)) (f r) = 0
```

## stokes_duhamel

The abstract mild trajectory agrees with the Stokes Duhamel formula on the time window.

[PDEControl.Duality.StokesEvolution](PDEControl/Duality/StokesEvolution.lean#L84) · theorem

```lean
@PDEControl.Duality.stokes_duhamel : ∀ {d : ℕ} [inst : NeZero d] {D : Set (NoSlip.NS.Space d)} {T : ℝ}
  (hd : NoSlip.NS.Regular D) (s : NoSlip.Form.Spectrum D) (R : PDEControl.Duality.ShiftFamily (NoSlip.NS.State D)),
  R.G = NoSlip.Form.inverse hd →
    ∀ (ht : 0 ≤ T) (x : NoSlip.NS.State D) (f : ℝ → NoSlip.NS.State D) {t : ℝ},
      t ∈ Set.Icc 0 T → R.mild ht x f t = (s.heat t) x + ∫ (r : ℝ) in 0..t, (s.heat (t - r)) (f r)
```

## PDEControl.Duality.stokes_ehrling

Bound the squared state norm by a small energy term and finitely many weighted Stokes coefficients.

[PDEControl.Duality.StokesEhrling](PDEControl/Duality/StokesEhrling.lean#L12) · theorem

```lean
@PDEControl.Duality.stokes_ehrling : ∀ {d : ℕ} [inst : NeZero d] {D : Set (NoSlip.NS.Space d)}
  (hd : NoSlip.NS.Regular D) (s : NoSlip.Form.Spectrum D) (ε : ℝ),
  0 < ε →
    ∃ F,
      ∀ (u : NoSlip.Form.Energy D),
        ‖(NoSlip.Form.inclusion hd) u‖ ^ 2 ≤
          ε * ‖u‖ ^ 2 + ∑ p ∈ F, ↑p.2 * ‖Inner.inner ℝ (s.basis p.1) ((NoSlip.Form.inclusion hd) u)‖ ^ 2
```

## PDEControl.Duality.stokes_ehrling_L2

Lift the finite Stokes observation bound to Bochner L² over an arbitrary measure.

[PDEControl.Duality.StokesEhrling](PDEControl/Duality/StokesEhrling.lean#L26) · theorem

```lean
@PDEControl.Duality.stokes_ehrling_L2 : ∀ {d : ℕ} [inst : NeZero d] {D : Set (NoSlip.NS.Space d)} {X : Type u_1}
  [inst_1 : MeasurableSpace X] (μ : MeasureTheory.Measure X) (hd : NoSlip.NS.Regular D) (s : NoSlip.Form.Spectrum D)
  (ε : ℝ),
  0 < ε →
    ∃ F,
      ∀ (f : ↥(MeasureTheory.Lp (NoSlip.Form.Energy D) 2 μ)),
        ‖(NoSlip.Form.inclusion hd).compLp f‖ ^ 2 ≤
          ε * ‖f‖ ^ 2 + ∑ p ∈ F, ↑p.2 * ‖((innerSL ℝ) (s.basis p.1)).compLp ((NoSlip.Form.inclusion hd).compLp f)‖ ^ 2
```

## stokes_generator

The negative generator of the spectral orbit has exactly the variational Stokes graph.

[PDEControl.Duality.StokesEvolution](PDEControl/Duality/StokesEvolution.lean#L74) · theorem

```lean
@PDEControl.Duality.stokes_generator : ∀ {d : ℕ} [NeZero d] {D : Set (NoSlip.NS.Space d)},
  NoSlip.NS.Regular D →
    ∀ (s : NoSlip.Form.Spectrum D) (x f : NoSlip.NS.State D),
      NoSlip.Form.Stokes x f ↔ HasDerivWithinAt (fun t => (s.heat t) x) (-f) (Set.Icc 0 1) 0
```

## stokes_heat_eq

Equality of the spectral Stokes semigroup and the abstract contraction evolution.

[PDEControl.Duality.StokesEvolution](PDEControl/Duality/StokesEvolution.lean#L27) · theorem

```lean
@PDEControl.Duality.stokes_heat_eq : ∀ {d : ℕ} [inst : NeZero d] {D : Set (NoSlip.NS.Space d)} {T : ℝ}
  (hd : NoSlip.NS.Regular D) (s : NoSlip.Form.Spectrum D) (R : PDEControl.Duality.ShiftFamily (NoSlip.NS.State D)),
  R.G = NoSlip.Form.inverse hd → 0 ≤ T → ∀ (x : NoSlip.NS.State D), R.homogeneous T x = (s.heat T) x
```

## stokes_heat_unique

Independence of the spectral representation for nonnegative time.

[PDEControl.Duality.StokesEvolution](PDEControl/Duality/StokesEvolution.lean#L66) · theorem

```lean
@PDEControl.Duality.stokes_heat_unique : ∀ {d : ℕ} [NeZero d] {D : Set (NoSlip.NS.Space d)} {T : ℝ},
  NoSlip.NS.Regular D → ∀ (s b : NoSlip.Form.Spectrum D), 0 ≤ T → s.heat T = b.heat T
```

## stokes_lions_magenes

The Stokes energy class has a continuous solenoidal representative and a work identity.

[PDEControl.Duality.LionsMagenes](PDEControl/Duality/LionsMagenes.lean#L71) · theorem

```lean
@PDEControl.Duality.stokes_lions_magenes : ∀ {T : ℝ} {n : ℕ} [inst : NeZero n] {D : Set (NoSlip.NS.Space n)}
  (hd : NoSlip.NS.Regular D) {v : ℝ → NoSlip.Form.Energy D} {f : ℝ → StrongDual ℝ (NoSlip.Form.Energy D)},
  PDEControl.Duality.EnergyEvolution (PDEControl.Duality.stokes_triple hd) T v f →
    ∃ w,
      ContinuousOn w (Set.Icc 0 T) ∧
        (fun t => (NoSlip.Form.inclusion hd) (v t)) =ᵐ[PDEControl.KdV.intervalMeasure T] w ∧
          ∀ t ∈ Set.Icc 0 T, ‖w t‖ ^ 2 - ‖w 0‖ ^ 2 = 2 * ∫ (r : ℝ) in 0..t, (f r) (v r)
```

## stokes_shifts

The Stokes inverse satisfies the hypotheses of the abstract Yosida construction.

[PDEControl.Duality.StokesEvolution](PDEControl/Duality/StokesEvolution.lean#L23) · theorem

```lean
@PDEControl.Duality.stokes_shifts : ∀ {d : ℕ} [inst : NeZero d] {D : Set (NoSlip.NS.Space d)}
  (hd : NoSlip.NS.Regular D), ∃ R, R.G = NoSlip.Form.inverse hd
```

## stokes_triple

The Stokes energy space embeds densely into the solenoidal state space.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L68) · def

```lean
@PDEControl.Duality.stokes_triple : {n : ℕ} →
  [NeZero n] →
    {D : Set (NoSlip.NS.Space n)} →
      NoSlip.NS.Regular D → PDEControl.Duality.GelfandTriple (NoSlip.Form.Energy D) (NoSlip.NS.State D)
```

## stokes_triple_compact

Rellich compactness of the Stokes triple on a regular domain.

[PDEControl.Duality.Gelfand](PDEControl/Duality/Gelfand.lean#L72) · theorem

```lean
@PDEControl.Duality.stokes_triple_compact : ∀ {n : ℕ} [inst : NeZero n] {D : Set (NoSlip.NS.Space n)}
  (hd : NoSlip.NS.Regular D), IsCompactOperator ⇑(PDEControl.Duality.stokes_triple hd).J
```

## PDEControl.Duality.switch_cost

Switching a bounded forcing costs at most its uniform bound in L1.

[PDEControl.Duality.TimeCutoff](PDEControl/Duality/TimeCutoff.lean#L53) · theorem

```lean
@PDEControl.Duality.switch_cost : ∀ {a b : ℝ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {χ : ℝ → ℝ},
  ContDiff ℝ 1 χ →
    Antitone χ →
      a ≤ b →
        χ a = 1 →
          χ b = 0 →
            ∀ {F : ℝ → E},
              ContinuousOn F (Set.Icc a b) →
                ∀ {M : ℝ}, (∀ t ∈ Set.Icc a b, ‖F t‖ ≤ M) → ∫ (t : ℝ) in Set.Icc a b, ‖deriv χ t • F t‖ ≤ M
```

## PDEControl.Duality.switch_mass

Exact L1 derivative mass for any decreasing C1 switch on a covering interval.

[PDEControl.Duality.TimeCutoff](PDEControl/Duality/TimeCutoff.lean#L41) · theorem

```lean
@PDEControl.Duality.switch_mass : ∀ {a b : ℝ} {χ : ℝ → ℝ},
  ContDiff ℝ 1 χ → Antitone χ → a ≤ b → χ a = 1 → χ b = 0 → ∫ (t : ℝ) in Set.Icc a b, |deriv χ t| = 1
```

## terminal_duality

Terminal control and observation are paired by the Hilbert adjoint.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L14) · theorem

```lean
@PDEControl.Duality.terminal_duality : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X) (u : U) (x : X),
  Inner.inner ℝ (K u) x = Inner.inner ℝ u ((ContinuousLinearMap.adjoint K) x)
```

## terminal_zero_iff

A terminal state vanishes exactly when all signed adjoint pairings cancel.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L30) · theorem

```lean
@PDEControl.Duality.terminal_zero_iff : ∀ {H : Type u_1} {X : Type u_2} {U : Type u_3} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : CompleteSpace H] [inst_3 : NormedAddCommGroup X]
  [inst_4 : InnerProductSpace ℝ X] [inst_5 : CompleteSpace X] [inst_6 : NormedAddCommGroup U]
  [inst_7 : InnerProductSpace ℝ U] [inst_8 : CompleteSpace U] (S : H →L[ℝ] X) (K : U →L[ℝ] X) (z : H) (u : U),
  S z + K u = 0 ↔
    ∀ (φ : X),
      Inner.inner ℝ u ((ContinuousLinearMap.adjoint K) φ) = -Inner.inner ℝ z ((ContinuousLinearMap.adjoint S) φ)
```

## PDEControl.Duality.terminal_zero_of_weighted_memLp

A diverging positive weight and weighted L-infinity control imply a zero endpoint.

[PDEControl.Duality.WeightedEndpoint](PDEControl/Duality/WeightedEndpoint.lean#L36) · theorem

```lean
@PDEControl.Duality.terminal_zero_of_weighted_memLp : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {a b : ℝ} {w : ℝ → E} {ρ : ℝ → ℝ},
  a < b →
    ContinuousWithinAt w (Set.Icc a b) b →
      Filter.Tendsto ρ (nhdsWithin b (Set.Iio b)) Filter.atTop →
        MeasureTheory.MemLp (fun t => ρ t • w t) ⊤ (MeasureTheory.MeasureSpace.volume.restrict (Set.Icc a b)) → w b = 0
```

## test_dual

Represent a functional bounded through a test map by a vector in the closure of its range.

[PDEControl.Duality.TestDual](PDEControl/Duality/TestDual.lean#L15) · theorem

```lean
@PDEControl.Duality.test_dual : ∀ {X : Type u_1} {H : Type u_2} [inst : AddCommGroup X] [inst_1 : Module ℝ X]
  [inst_2 : NormedAddCommGroup H] [inst_3 : InnerProductSpace ℝ H] [CompleteSpace H] (F : X →ₗ[ℝ] ℝ) (T : X →ₗ[ℝ] H)
  {C : ℝ},
  0 ≤ C →
    (∀ (φ : X), |F φ| ≤ C * ‖T φ‖) → ∃ z ∈ closure (Set.range ⇑T), ‖z‖ ≤ C ∧ ∀ (φ : X), F φ = Inner.inner ℝ z (T φ)
```

## PDEControl.Duality.timeCutoff

A smooth switch from one to zero on an arbitrary time window with a < b.

[PDEControl.Duality.TimeCutoff](PDEControl/Duality/TimeCutoff.lean#L16) · def

```lean
@PDEControl.Duality.timeCutoff : ℝ → ℝ → ℝ → ℝ
```

## PDEControl.Duality.timeCutoff_antitone

Later times have smaller cutoff weight.

[PDEControl.Duality.TimeCutoff](PDEControl/Duality/TimeCutoff.lean#L27) · theorem

```lean
@PDEControl.Duality.timeCutoff_antitone : ∀ {a b : ℝ}, a < b → Antitone (PDEControl.Duality.timeCutoff a b)
```

## PDEControl.Duality.timeCutoff_cost

The cost estimate is independent of the position and width of the transition.

[PDEControl.Duality.TimeCutoff](PDEControl/Duality/TimeCutoff.lean#L70) · theorem

```lean
@PDEControl.Duality.timeCutoff_cost : ∀ {a b : ℝ} {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {s t : ℝ},
  s ≤ a →
    a < b →
      b ≤ t →
        ∀ {F : ℝ → E},
          ContinuousOn F (Set.Icc s t) →
            ∀ {M : ℝ},
              (∀ r ∈ Set.Icc s t, ‖F r‖ ≤ M) →
                ∫ (r : ℝ) in Set.Icc s t, ‖deriv (PDEControl.Duality.timeCutoff a b) r • F r‖ ≤ M
```

## PDEControl.Duality.timeCutoff_left

The input is unchanged before the switch.

[PDEControl.Duality.TimeCutoff](PDEControl/Duality/TimeCutoff.lean#L32) · theorem

```lean
@PDEControl.Duality.timeCutoff_left : ∀ {a b : ℝ}, a < b → ∀ {t : ℝ}, t ≤ a → PDEControl.Duality.timeCutoff a b t = 1
```

## PDEControl.Duality.timeCutoff_range

The cutoff is a convex weight.

[PDEControl.Duality.TimeCutoff](PDEControl/Duality/TimeCutoff.lean#L23) · theorem

```lean
@PDEControl.Duality.timeCutoff_range : ∀ (a b t : ℝ), PDEControl.Duality.timeCutoff a b t ∈ Set.Icc 0 1
```

## PDEControl.Duality.timeCutoff_right

The input vanishes after the switch.

[PDEControl.Duality.TimeCutoff](PDEControl/Duality/TimeCutoff.lean#L36) · theorem

```lean
@PDEControl.Duality.timeCutoff_right : ∀ {a b : ℝ}, a < b → ∀ {t : ℝ}, b ≤ t → PDEControl.Duality.timeCutoff a b t = 0
```

## PDEControl.Duality.timeCutoff_smooth

Smoothness of the time cutoff.

[PDEControl.Duality.TimeCutoff](PDEControl/Duality/TimeCutoff.lean#L19) · theorem

```lean
@PDEControl.Duality.timeCutoff_smooth : ∀ (a b : ℝ), ContDiff ℝ (↑⊤) (PDEControl.Duality.timeCutoff a b)
```

## PDEControl.Duality.timeIntegratedGradient

Add the time integral of the derivative gradient to an initial gradient.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L103) · def

```lean
@PDEControl.Duality.timeIntegratedGradient : {L T : ℝ} →
  {hL : 0 ≤ L} →
    {hT : 0 ≤ T} →
      ↥(PDEControl.Duality.EnergyBanach hL hT) → ↥(PDEControl.KdV.IntervalL2 L) → ℝ → ↥(PDEControl.KdV.IntervalL2 L)
```

## PDEControl.Duality.timeIntegratedGradient_cont

The integrated gradient is continuous on the time interval.

[PDEControl.Duality.EnergySlices](PDEControl/Duality/EnergySlices.lean#L106) · theorem

```lean
@PDEControl.Duality.timeIntegratedGradient_cont : ∀ {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T}
  (v : ↥(PDEControl.Duality.EnergyBanach hL hT)) (p₀ : ↥(PDEControl.KdV.IntervalL2 L)),
  ContinuousOn (PDEControl.Duality.timeIntegratedGradient v p₀) (Set.Icc 0 T)
```

## PDEControl.Duality.transport_add

Superposition of two weak solutions at the same velocity.

[PDEControl.Duality.WeakTransport](PDEControl/Duality/WeakTransport.lean#L74) · theorem

```lean
@PDEControl.Duality.transport_add : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [inst_2 : MeasurableSpace E] {μ : MeasureTheory.Measure (E × ℝ)} {D : Set (E × ℝ)} {V : E × ℝ → E}
  {u f v k : E × ℝ → ℝ},
  PDEControl.Duality.WeakTransport μ D V u f →
    PDEControl.Duality.WeakTransport μ D V v k → PDEControl.Duality.WeakTransport μ D V (u + v) (f + k)
```

## PDEControl.Duality.transport_cutoff

A time cutoff gives an explicit source term on the switching window.

[PDEControl.Duality.WeakTransport](PDEControl/Duality/WeakTransport.lean#L66) · theorem

```lean
@PDEControl.Duality.transport_cutoff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [inst_2 : MeasurableSpace E] {μ : MeasureTheory.Measure (E × ℝ)} {D : Set (E × ℝ)} {V : E × ℝ → E} {u f : E × ℝ → ℝ},
  PDEControl.Duality.WeakTransport μ D V u f →
    ∀ (a b : ℝ),
      PDEControl.Duality.WeakTransport μ D V (PDEControl.Duality.timeCutoff a b ∘ Prod.snd * u) fun z =>
        PDEControl.Duality.timeCutoff a b z.2 * f z + u z * deriv (PDEControl.Duality.timeCutoff a b) z.2
```

## PDEControl.Duality.transport_density_iff

The iterated formulation is exactly the Lebesgue weak balance together with local L¹ data.

[PDEControl.Duality.TransportDensity](PDEControl/Duality/TransportDensity.lean#L52) · theorem

```lean
@PDEControl.Duality.transport_density_iff : ∀ {D : Set (ℝ × ℝ)} {V u f : ℝ × ℝ → ℝ},
  PDEControl.Duality.TransportDensity D V u f ↔
    PDEControl.Duality.TransportData D V u f ∧
      PDEControl.Duality.WeakTransport MeasureTheory.MeasureSpace.volume D V u f
```

## PDEControl.Duality.transport_density_of_flux

Classical flux balance gives a locally integrable weak solution for a continuous source.

[PDEControl.Duality.TransportDensity](PDEControl/Duality/TransportDensity.lean#L65) · theorem

```lean
@PDEControl.Duality.transport_density_of_flux : ∀ {D : Set (ℝ × ℝ)} {V u f : ℝ × ℝ → ℝ},
  IsOpen D →
    ContDiff ℝ 1 u →
      ContDiff ℝ 1 (u * V) →
        Continuous f →
          (∀ z ∈ D, f z = (fderiv ℝ u z) (0, 1) + (fderiv ℝ (u * V) z) (1, 0)) →
            PDEControl.Duality.TransportDensity D V u f
```

## PDEControl.Duality.transport_of_flux

A C¹ density and C¹ flux solving the conservative balance law in a region give a Lebesgue weak solution there.

[PDEControl.Duality.TransportFlux](PDEControl/Duality/TransportFlux.lean#L29) · theorem

```lean
@PDEControl.Duality.transport_of_flux : ∀ {V u f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)},
  ContDiff ℝ 1 u →
    ContDiff ℝ 1 (u * V) →
      (∀ z ∈ D, f z = (fderiv ℝ u z) (0, 1) + (fderiv ℝ (u * V) z) (1, 0)) →
        PDEControl.Duality.WeakTransport MeasureTheory.MeasureSpace.volume D V u f
```

## PDEControl.Duality.transport_residual_integrable

Separate local integrability of the three coefficients implies integrability of every tested residual.

[PDEControl.Duality.TransportDensity](PDEControl/Duality/TransportDensity.lean#L29) · theorem

```lean
@PDEControl.Duality.transport_residual_integrable : ∀ {D : Set (ℝ × ℝ)} {V u f φ : ℝ × ℝ → ℝ},
  PDEControl.Duality.TransportData D V u f →
    ContDiff ℝ 1 φ →
      HasCompactSupport φ →
        tsupport φ ⊆ D →
          MeasureTheory.Integrable (fun z => u z * PDEControl.Duality.materialDerivative V φ z + f z * φ z)
            MeasureTheory.MeasureSpace.volume
```

## PDEControl.Duality.transport_residual_zero

A tested residual vanishes off the test support, including the derivative term.

[PDEControl.Duality.TransportDensity](PDEControl/Duality/TransportDensity.lean#L23) · theorem

```lean
@PDEControl.Duality.transport_residual_zero : ∀ (V u f φ : ℝ × ℝ → ℝ) {z : ℝ × ℝ},
  z ∉ tsupport φ → u z * PDEControl.Duality.materialDerivative V φ z + f z * φ z = 0
```

## PDEControl.Duality.transport_restrict

Weak transport is local in the test region.

[PDEControl.Duality.WeakTransport](PDEControl/Duality/WeakTransport.lean#L46) · theorem

```lean
@PDEControl.Duality.transport_restrict : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [inst_2 : MeasurableSpace E] {μ : MeasureTheory.Measure (E × ℝ)} {D : Set (E × ℝ)} {V : E × ℝ → E} {u f : E × ℝ → ℝ},
  PDEControl.Duality.WeakTransport μ D V u f → ∀ {S : Set (E × ℝ)}, S ⊆ D → PDEControl.Duality.WeakTransport μ S V u f
```

## PDEControl.Duality.transport_weight

Multiplication by a C¹ weight adds the material derivative times the transported density.

[PDEControl.Duality.WeakTransport](PDEControl/Duality/WeakTransport.lean#L50) · theorem

```lean
@PDEControl.Duality.transport_weight : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [inst_2 : MeasurableSpace E] {μ : MeasureTheory.Measure (E × ℝ)} {D : Set (E × ℝ)} {V : E × ℝ → E} {u f : E × ℝ → ℝ},
  PDEControl.Duality.WeakTransport μ D V u f →
    ∀ {q : E × ℝ → ℝ},
      ContDiff ℝ 1 q →
        PDEControl.Duality.WeakTransport μ D V (q * u) fun z =>
          q z * f z + u z * PDEControl.Duality.materialDerivative V q z
```

## PDEControl.Duality.trial_gronwall

Compare absolutely continuous trajectories with an integrable mismatch along the second curve and a uniform Lipschitz bound on the first vector field.

[PDEControl.Duality.TrajectoryComparison](PDEControl/Duality/TrajectoryComparison.lean#L74) · theorem

```lean
@PDEControl.Duality.trial_gronwall : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {a b t : ℝ} {u v : ℝ → E} {K : NNReal} {f g : ℝ → E → E},
  t ∈ Set.Icc a b →
    AbsolutelyContinuousOnInterval u a b →
      AbsolutelyContinuousOnInterval v a b →
        (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Icc a b), HasDerivAt u (f s (u s)) s) →
          (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Icc a b), HasDerivAt v (g s (v s)) s) →
            (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Icc a b), LipschitzWith K (f s)) →
              MeasureTheory.IntegrableOn (fun s => ‖f s (v s) - g s (v s)‖) (Set.Icc a b)
                  MeasureTheory.MeasureSpace.volume →
                ‖u t - v t‖ ≤
                  (‖u a - v a‖ + ∫ (s : ℝ) in Set.Icc a b, ‖f s (v s) - g s (v s)‖) * Real.exp ((b - a) * ↑K)
```

## PDEControl.Duality.trial_increment

Bound the endpoint norm of an absolutely continuous curve using an integrable majorant of its derivative norm.

[PDEControl.Duality.TrajectoryComparison](PDEControl/Duality/TrajectoryComparison.lean#L65) · theorem

```lean
@PDEControl.Duality.trial_increment : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {a b : ℝ} {u : ℝ → E} {r : ℝ → ℝ} {d : ℝ → E},
  a ≤ b →
    AbsolutelyContinuousOnInterval u a b →
      IntervalIntegrable r MeasureTheory.MeasureSpace.volume a b →
        (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Icc a b), HasDerivAt u (d s) s ∧ ‖d s‖ ≤ r s) →
          ‖u b‖ ≤ ‖u a‖ + ∫ (s : ℝ) in a..b, r s
```

## unique_minimal_null_control

Observability gives a linear choice of the unique least-norm null control for every datum.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L83) · theorem

```lean
@PDEControl.Duality.unique_minimal_null_control : ∀ {H : Type u_1} {X : Type u_2} {U : Type u_3}
  [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] [inst_2 : CompleteSpace H]
  [inst_3 : NormedAddCommGroup X] [inst_4 : InnerProductSpace ℝ X] [inst_5 : CompleteSpace X]
  [inst_6 : NormedAddCommGroup U] [inst_7 : InnerProductSpace ℝ U] [inst_8 : CompleteSpace U] (S : H →L[ℝ] X)
  (K : U →L[ℝ] X) {C : ℝ},
  0 ≤ C →
    (∀ (φ : X), ‖(ContinuousLinearMap.adjoint S) φ‖ ≤ C * ‖(ContinuousLinearMap.adjoint K) φ‖) →
      ∃ L, ‖L‖ ≤ C ∧ ∀ (z : H), S z + K (L z) = 0 ∧ ∀ (v : U), S z + K v = 0 → ‖L z‖ ≤ ‖v‖ ∧ (‖v‖ = ‖L z‖ → v = L z)
```

## unreachable_eq_observation_kernel

Unreachable directions are precisely the invisible states of the adjoint observation.

[PDEControl.Duality.Terminal](PDEControl/Duality/Terminal.lean#L19) · theorem

```lean
@PDEControl.Duality.unreachable_eq_observation_kernel : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : InnerProductSpace ℝ X] [inst_2 : CompleteSpace X] [inst_3 : NormedAddCommGroup U]
  [inst_4 : InnerProductSpace ℝ U] [inst_5 : CompleteSpace U] (K : U →L[ℝ] X),
  (↑K).rangeᗮ = (↑(ContinuousLinearMap.adjoint K)).ker
```

## vector_moments

Solve vector-valued L² moment equations from scalar duals and uniformly visible modes.

[PDEControl.Duality.MomentMethod](PDEControl/Duality/MomentMethod.lean#L48) · theorem

```lean
@PDEControl.Duality.vector_moments : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  [CompleteSpace H] {T : ℝ} (f q : ℕ → ℝ → ℝ) (v : ℕ → H) (a : ℕ → ℝ),
  (∀ (n : ℕ), Continuous (f n)) →
    (∀ (n : ℕ), Continuous (q n)) →
      (∀ (m n : ℕ), ∫ (t : ℝ) in Set.Ioc 0 T, q n t * f m t = if m = n then 1 else 0) →
        (Summable fun n => √(∫ (t : ℝ) in Set.Ioc 0 T, q n t ^ 2)) →
          ∀ {δ M : ℝ},
            0 < δ →
              (∀ (n : ℕ), δ ≤ ‖v n‖) →
                (∀ (n : ℕ), |a n| ≤ M) →
                  ∃ u, ∀ (m : ℕ), ∫ (t : ℝ) in Set.Ioc 0 T, f m t * Inner.inner ℝ (v m) (↑↑u t) = a m
```

## vector_moments_cost

Moment synthesis with an explicit bound in terms of the time duals and spatial visibility.

[PDEControl.Duality.HeatCost](PDEControl/Duality/HeatCost.lean#L11) · theorem

```lean
@PDEControl.Duality.vector_moments_cost : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (f q : ℕ → ℝ → ℝ) (v : ℕ → H) (a : ℕ → ℝ),
  (∀ (n : ℕ), Continuous (f n)) →
    (∀ (n : ℕ), Continuous (q n)) →
      (∀ (m n : ℕ), ∫ (t : ℝ) in Set.Ioc 0 T, q n t * f m t = if m = n then 1 else 0) →
        (Summable fun n => √(∫ (t : ℝ) in Set.Ioc 0 T, q n t ^ 2)) →
          ∀ {δ M : ℝ},
            0 < δ →
              (∀ (n : ℕ), δ ≤ ‖v n‖) →
                (∀ (n : ℕ), |a n| ≤ M) →
                  ∃ u,
                    ‖u‖ ≤ M / δ * ∑' (n : ℕ), √(∫ (t : ℝ) in Set.Ioc 0 T, q n t ^ 2) ∧
                      ∀ (m : ℕ), ∫ (t : ℝ) in Set.Ioc 0 T, f m t * Inner.inner ℝ (v m) (↑↑u t) = a m
```

## wave_orthogonal

Orthogonality of the Dirichlet waves with their exact normalization.

[PDEControl.Duality.IntervalSpectrum](PDEControl/Duality/IntervalSpectrum.lean#L22) · theorem

```lean
@PDEControl.Duality.wave_orthogonal : ∀ {N : ℕ} (i j : Fin N),
  ∫ (x : ℝ) in 0..Real.pi, PDEControl.Duality.dirichletWave i x * PDEControl.Duality.dirichletWave j x =
    if i = j then Real.pi / 2 else 0
```

## PDEControl.Duality.weakDeriv_curve_derivative

Differentiate a curve in the weak derivative graph within a closed time interval.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L244) · theorem

```lean
@PDEControl.Duality.weakDeriv_curve_derivative : ∀ {L T t : ℝ},
  0 < L →
    0 < T →
      t ∈ Set.Icc 0 T →
        ∀ (a b : ℝ → ↥(PDEControl.KdV.IntervalL2 L)) (da db : ↥(PDEControl.KdV.IntervalL2 L)),
          HasDerivWithinAt a da (Set.Icc 0 T) t →
            HasDerivWithinAt b db (Set.Icc 0 T) t →
              (∀ s ∈ Set.Icc 0 T, PDEControl.KdV.HasIntervalWeakDeriv L ↑↑(a s) ↑↑(b s)) →
                PDEControl.KdV.HasIntervalWeakDeriv L ↑↑da ↑↑db
```

## PDEControl.Duality.weakDeriv_iff_residual

Identify the weak derivative graph with the kernel of the residual on a positive length interval.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L225) · theorem

```lean
@PDEControl.Duality.weakDeriv_iff_residual : ∀ {L : ℝ} (hL : 0 < L) (a b : ↥(PDEControl.KdV.IntervalL2 L)),
  PDEControl.KdV.HasIntervalWeakDeriv L ↑↑a ↑↑b ↔ (PDEControl.Duality.sobolevResidual (LT.lt.le hL)) (a, b) = 0
```

## PDEControl.Duality.weak_derivative_iff_pairings

Distributional differentiation of L² classes expressed through test pairings.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L34) · theorem

```lean
@PDEControl.Duality.weak_derivative_iff_pairings : ∀ {L : ℝ} {u g : ↥(PDEControl.KdV.IntervalL2 L)},
  PDEControl.KdV.HasIntervalWeakDeriv L ↑↑u ↑↑g ↔
    ∀ (φ : PDEControl.KdV.SmoothInput L),
      Inner.inner ℝ (PDEControl.Duality.smoothControl (PDEControl.KdV.testDerivative φ)) u =
        -Inner.inner ℝ (PDEControl.Duality.smoothControl φ) g
```

## weak_evolution_iff

Distributional evolution is equivalent to an identity in the dual space at every time.

[PDEControl.Duality.DualEvolution](PDEControl/Duality/DualEvolution.lean#L23) · theorem

```lean
@PDEControl.Duality.weak_evolution_iff : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {T : ℝ} {y d : ℝ → V →L[ℝ] ℝ},
  0 < T →
    ContinuousOn y (Set.Icc 0 T) →
      MeasureTheory.MemLp d 2 (PDEControl.KdV.intervalMeasure T) →
        (PDEControl.Duality.WeakEvolution T y d ↔ ∀ t ∈ Set.Icc 0 T, y t = y 0 + ∫ (s : ℝ) in 0..t, d s)
```

## weak_evolution_unique

Uniqueness in the continuous dual for prescribed forcing and initial state.

[PDEControl.Duality.DualEvolution](PDEControl/Duality/DualEvolution.lean#L56) · theorem

```lean
@PDEControl.Duality.weak_evolution_unique : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {T : ℝ} {y d : ℝ → V →L[ℝ] ℝ},
  0 < T →
    ∀ {z : ℝ → V →L[ℝ] ℝ},
      PDEControl.Duality.WeakEvolution T y d →
        PDEControl.Duality.WeakEvolution T z d → y 0 = z 0 → Set.EqOn y z (Set.Icc 0 T)
```

## PDEControl.Duality.weak_laplacian_energy

The Laplacian quadratic form is the squared derivative norm.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L82) · theorem

```lean
@PDEControl.Duality.weak_laplacian_energy : ∀ {L : ℝ} {u f : ↥(PDEControl.KdV.IntervalL2 L)},
  PDEControl.Duality.WeakDirichletLaplace u f →
    ∃ g, PDEControl.Duality.DirichletGradient u g ∧ Inner.inner ℝ u f = ‖g‖ ^ 2
```

## PDEControl.Duality.weak_laplacian_iff_second_derivative

The positive Dirichlet operator equals minus the second weak derivative on its energy domain.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L69) · theorem

```lean
@PDEControl.Duality.weak_laplacian_iff_second_derivative : ∀ {L : ℝ} {u f : ↥(PDEControl.KdV.IntervalL2 L)},
  0 < L →
    (PDEControl.Duality.WeakDirichletLaplace u f ↔
      ∃ g,
        PDEControl.Duality.DirichletGradient u g ∧
          PDEControl.KdV.HasIntervalWeakDeriv L ↑↑u ↑↑g ∧ PDEControl.KdV.HasIntervalWeakDeriv L ↑↑g ↑↑(-f))
```

## PDEControl.Duality.weak_laplacian_rod_series

The gradient in the variational Laplacian has the cosine expansion used in the heat equation.

[PDEControl.Duality.RodDirichlet](PDEControl/Duality/RodDirichlet.lean#L30) · theorem

```lean
@PDEControl.Duality.weak_laplacian_rod_series : ∀ {u f : Papers.arxiv_2008_02094.HeatState},
  PDEControl.Duality.WeakDirichletLaplace u f →
    ∃ g,
      Inner.inner ℝ u f = ‖g‖ ^ 2 ∧
        HasSum
          (fun n =>
            (PDEControl.Duality.rodFreq n * Inner.inner ℝ (Papers.arxiv_2008_02094.sineBasis n) u) •
              PDEControl.Duality.rodCos n)
          g
```

## PDEControl.Duality.weak_laplacian_symmetric

Symmetry of the positive weak Dirichlet Laplacian.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L88) · theorem

```lean
@PDEControl.Duality.weak_laplacian_symmetric : ∀ {L : ℝ} {u f v k : ↥(PDEControl.KdV.IntervalL2 L)},
  PDEControl.Duality.WeakDirichletLaplace u f →
    PDEControl.Duality.WeakDirichletLaplace v k → Inner.inner ℝ v f = Inner.inner ℝ u k
```

## PDEControl.Duality.weak_laplacian_unique

The variational Laplacian is single valued.

[PDEControl.Duality.WeakLaplacian](PDEControl/Duality/WeakLaplacian.lean#L104) · theorem

```lean
@PDEControl.Duality.weak_laplacian_unique : ∀ {L : ℝ} {u f : ↥(PDEControl.KdV.IntervalL2 L)},
  0 < L →
    ∀ {k : ↥(PDEControl.KdV.IntervalL2 L)},
      PDEControl.Duality.WeakDirichletLaplace u f → PDEControl.Duality.WeakDirichletLaplace u k → f = k
```

## PDEControl.Duality.weighted_norm_diverges

A nonzero left trace forces the weighted norm to diverge. The weight may change sign.

[PDEControl.Duality.WeightedEndpoint](PDEControl/Duality/WeightedEndpoint.lean#L14) · theorem

```lean
@PDEControl.Duality.weighted_norm_diverges : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {b : ℝ} {w : ℝ → E} {ρ : ℝ → ℝ},
  Filter.Tendsto w (nhdsWithin b (Set.Iio b)) (nhds (w b)) →
    Filter.Tendsto (fun t => |ρ t|) (nhdsWithin b (Set.Iio b)) Filter.atTop →
      w b ≠ 0 → Filter.Tendsto (fun t => ‖ρ t • w t‖) (nhdsWithin b (Set.Iio b)) Filter.atTop
```

## PDEControl.Duality.weighted_trace_zero

An essential bound on the open time window forces a zero terminal trace.

[PDEControl.Duality.WeightedEndpoint](PDEControl/Duality/WeightedEndpoint.lean#L21) · theorem

```lean
@PDEControl.Duality.weighted_trace_zero : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {a b : ℝ} {w : ℝ → E} {ρ : ℝ → ℝ},
  a < b →
    Filter.Tendsto w (nhdsWithin b (Set.Iio b)) (nhds (w b)) →
      Filter.Tendsto (fun t => |ρ t|) (nhdsWithin b (Set.Iio b)) Filter.atTop →
        ∀ {M : ℝ}, (∀ᵐ (t : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioo a b), ‖ρ t • w t‖ ≤ M) → w b = 0
```

## PDEControl.Duality.zeroExtend

Extend real L² data by zero to a larger interval.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L24) · def

```lean
@PDEControl.Duality.zeroExtend : {T S : ℝ} → T ≤ S → ↥(PDEControl.KdV.IntervalL2 T) → ↥(PDEControl.KdV.IntervalL2 S)
```

## PDEControl.Duality.zeroExtend_agrees

Recover the input almost everywhere on the shorter interval.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L33) · theorem

```lean
@PDEControl.Duality.zeroExtend_agrees : ∀ {T S : ℝ} (h : T ≤ S) (u : ↥(PDEControl.KdV.IntervalL2 T)),
  ↑↑(PDEControl.Duality.zeroExtend h u) =ᵐ[PDEControl.KdV.intervalMeasure T] ↑↑u
```

## PDEControl.Duality.zeroExtend_mem

The indicator extension is square integrable on the longer interval.

[PDEControl.Duality.IntervalProfiles](PDEControl/Duality/IntervalProfiles.lean#L19) · theorem

```lean
@PDEControl.Duality.zeroExtend_mem : ∀ {T S : ℝ},
  T ≤ S →
    ∀ (u : ↥(PDEControl.KdV.IntervalL2 T)),
      MeasureTheory.MemLp ((Set.Ioo 0 T).indicator ↑↑u) 2 (PDEControl.KdV.intervalMeasure S)
```

## PDEControl.KdV.BackwardGronwall.backward_gronwall

Backward Gronwall inequality

[PDEControl.KdV.BackwardGronwall](PDEControl/KdV/BackwardGronwall.lean#L15) · theorem

```lean
@PDEControl.KdV.BackwardGronwall.backward_gronwall : ∀ {k z : ℝ → ℝ} {T B : ℝ},
  Continuous k →
    Continuous z →
      (∀ t ∈ Set.Icc 0 T, 0 ≤ k t) →
        (∀ t ∈ Set.Icc 0 T, z t ≤ B + ∫ (s : ℝ) in t..T, k s * z s) →
          ∀ {t : ℝ}, t ∈ Set.Icc 0 T → z t ≤ B * Real.exp (∫ (s : ℝ) in t..T, k s)
```

## PDEControl.KdV.Balance.integral_balance

Integrate a local balance law

[PDEControl.KdV.Balance](PDEControl/KdV/Balance.lean#L39) · theorem

```lean
@PDEControl.KdV.Balance.integral_balance : ∀ (a b t : ℝ) (dens rate : ℝ → ℝ → ℝ) (bulk flux flux₁ err : ℝ → ℝ),
  HasDerivAt (fun s => ∫ (x : ℝ) in a..b, dens s x) (∫ (x : ℝ) in a..b, rate t x) t →
    (∀ x ∈ Set.uIcc a b, HasDerivAt flux (flux₁ x) x) →
      IntervalIntegrable bulk MeasureTheory.MeasureSpace.volume a b →
        IntervalIntegrable flux₁ MeasureTheory.MeasureSpace.volume a b →
          IntervalIntegrable err MeasureTheory.MeasureSpace.volume a b →
            (∀ x ∈ Set.uIcc a b, rate t x = bulk x + flux₁ x + err x) →
              HasDerivAt (fun s => ∫ (x : ℝ) in a..b, dens s x)
                ((∫ (x : ℝ) in a..b, bulk x) + (flux b - flux a) + ∫ (x : ℝ) in a..b, err x) t
```

## PDEControl.KdV.Balance.integral_time_derivative

Differentiate a spatial integral in time

[PDEControl.KdV.Balance](PDEControl/KdV/Balance.lean#L20) · theorem

```lean
@PDEControl.KdV.Balance.integral_time_derivative : ∀ (a b t : ℝ) (dens rate : ℝ → ℝ → ℝ),
  (∀ (s : ℝ), Continuous (dens s)) →
    Continuous (Function.uncurry rate) →
      (∀ x ∈ Set.uIcc a b, ∀ (s : ℝ), HasDerivAt (fun v => dens v x) (rate s x) s) →
        HasDerivAt (fun s => ∫ (x : ℝ) in a..b, dens s x) (∫ (x : ℝ) in a..b, rate t x) t
```

## PDEControl.KdV.Balance.moment_rate

Moment derivative formula

[PDEControl.KdV.Balance](PDEControl/KdV/Balance.lean#L57) · theorem

```lean
@PDEControl.KdV.Balance.moment_rate : ∀ (k w z y z₁ z₃ zt F F₁ F₃ Ft H H₁ H₃ Ht : ℝ),
  Ft + F₁ + F₃ = -(z * y * z₁) →
    Ht + H₁ + H₃ = 0 →
      zt + z₁ + z₃ = -(y * z₁ / 2) →
        Ft * H + F * Ht - (-4 * k * z ^ 2 + 2 * w * z * zt) =
          3 * k * (z ^ 2 + z₁ ^ 2) +
              (k * z ^ 2 + 2 * w * z * z₁ + 2 * w * z * z₃ - 3 * k * z₁ ^ 2 - ((F₁ + F₃) * H + F * (H₁ + H₃))) +
            (w - H) * z * y * z₁
```

## PDEControl.KdV.Boundary.boundaryForm

Binary quadratic boundary form

[PDEControl.KdV.Boundary](PDEControl/KdV/Boundary.lean#L16) · def

```lean
@PDEControl.KdV.Boundary.boundaryForm : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
```

## PDEControl.KdV.Boundary.boundaryForm_pos

Positive definiteness of the boundary form

[PDEControl.KdV.Boundary](PDEControl/KdV/Boundary.lean#L18) · theorem

```lean
@PDEControl.KdV.Boundary.boundaryForm_pos : ∀ {A B C x y : ℝ},
  0 < A → B ^ 2 < A * C → x ≠ 0 ∨ y ≠ 0 → 0 < PDEControl.KdV.Boundary.boundaryForm A B C x y
```

## PDEControl.KdV.Boundary.boundary_short_time

Preserve boundary positivity on a short interval

[PDEControl.KdV.Boundary](PDEControl/KdV/Boundary.lean#L58) · theorem

```lean
@PDEControl.KdV.Boundary.boundary_short_time : ∀ {A B C : ℝ → ℝ},
  ContinuousAt A 0 →
    ContinuousAt B 0 →
      ContinuousAt C 0 →
        0 < A 0 →
          B 0 ^ 2 < A 0 * C 0 →
            ∃ T > 0,
              ∀ t ∈ Set.Icc 0 T,
                ∀ (x y : ℝ), x ≠ 0 ∨ y ≠ 0 → 0 < PDEControl.KdV.Boundary.boundaryForm (A t) (B t) (C t) x y
```

## PDEControl.KdV.Boundary.exists_common_scale

Choose a common scale

[PDEControl.KdV.Boundary](PDEControl/KdV/Boundary.lean#L28) · theorem

```lean
@PDEControl.KdV.Boundary.exists_common_scale : ∀ {L p q m : ℝ},
  0 < L →
    0 < p →
      0 < q →
        0 < m →
          ∃ s,
            0 < s ∧
              (∀ (x y : ℝ),
                  x ≠ 0 ∨ y ≠ 0 → 0 < PDEControl.KdV.Boundary.boundaryForm (2 / 3) (1 / L) (s * p - 2 / 3) x y) ∧
                (∀ (x y : ℝ),
                    x ≠ 0 ∨ y ≠ 0 → 0 < PDEControl.KdV.Boundary.boundaryForm (1 / 3) (-1 / L) (s * q - 1 / 3) x y) ∧
                  L ^ 3 / 36 < s * m
```

## PDEControl.KdV.Endpoint.LocallyExact

Small controls connect small initial and target states

[PDEControl.KdV.EndpointLogic](PDEControl/KdV/EndpointLogic.lean#L18) · def

```lean
@PDEControl.KdV.Endpoint.LocallyExact : {X : Type u_1} →
  {U : Type u_2} → [NormedAddCommGroup X] → [NormedAddCommGroup U] → (X → U → X → Prop) → Prop
```

## PDEControl.KdV.Endpoint.LocallyNull

Small controls steer small data to zero

[PDEControl.KdV.EndpointLogic](PDEControl/KdV/EndpointLogic.lean#L14) · def

```lean
@PDEControl.KdV.Endpoint.LocallyNull : {X : Type u_1} →
  {U : Type u_2} → [NormedAddCommGroup X] → [NormedAddCommGroup U] → (X → U → X → Prop) → Prop
```

## PDEControl.KdV.Endpoint.control_pullback

Transfer a control through a map between control spaces

[PDEControl.KdV.EndpointLogic](PDEControl/KdV/EndpointLogic.lean#L51) · theorem

```lean
@PDEControl.KdV.Endpoint.control_pullback : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] {U : Type u_2}
  [inst_1 : NormedAddCommGroup U] (incl : V → U),
  (∀ (v : V), ‖incl v‖ ≤ ‖v‖) → ∀ {η : ℝ} {P : U → Prop}, (∀ (u : U), ‖u‖ < η → P u) → ∀ (v : V), ‖v‖ < η → P (incl v)
```

## PDEControl.KdV.Endpoint.least_nonnegative_order

Least order for failure at every nonnegative order

[PDEControl.KdV.EndpointLogic](PDEControl/KdV/EndpointLogic.lean#L57) · theorem

```lean
@PDEControl.KdV.Endpoint.least_nonnegative_order : ∀ {fails : ℝ → Prop},
  (∀ (s : ℝ), 0 ≤ s → fails s) → IsLeast {s | 0 ≤ s ∧ fails s} 0
```

## PDEControl.KdV.Endpoint.not_locallyNull_of_ray

A positive terminal lower bound along a ray obstructs local null control

[PDEControl.KdV.EndpointLogic](PDEControl/KdV/EndpointLogic.lean#L30) · theorem

```lean
@PDEControl.KdV.Endpoint.not_locallyNull_of_ray : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup U] {reach : X → U → X → Prop} {η r c : ℝ},
  0 < η →
    0 < r →
      0 < c →
        ∀ (ψ : X),
          (∀ (ρ : ℝ), 0 < ρ → ρ < r → ∀ (u : U), ‖u‖ < η → ∀ (z : X), reach (ρ • ψ) u z → c * ρ ≤ ‖z‖) →
            ¬PDEControl.KdV.Endpoint.LocallyNull reach
```

## PDEControl.KdV.Endpoint.null_of_exact

Local exact control implies local null control

[PDEControl.KdV.EndpointLogic](PDEControl/KdV/EndpointLogic.lean#L23) · theorem

```lean
@PDEControl.KdV.Endpoint.null_of_exact : ∀ {X : Type u_1} {U : Type u_2} [inst : NormedAddCommGroup X]
  [inst_1 : NormedAddCommGroup U] {reach : X → U → X → Prop},
  PDEControl.KdV.Endpoint.LocallyExact reach → PDEControl.KdV.Endpoint.LocallyNull reach
```

## PDEControl.KdV.Estimates.L1_square_le_L2_square

Squared L¹ bound by length times squared L² size

[PDEControl.KdV.IntegralBounds](PDEControl/KdV/IntegralBounds.lean#L37) · theorem

```lean
@PDEControl.KdV.Estimates.L1_square_le_L2_square : ∀ {L : ℝ},
  0 ≤ L → ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.uIcc 0 L) → (∫ (x : ℝ) in 0..L, |f x|) ^ 2 ≤ L * ∫ (x : ℝ) in 0..L, f x ^ 2
```

## PDEControl.KdV.Estimates.absorb_terminal

Absorb a terminal error

[PDEControl.KdV.TerminalBounds](PDEControl/KdV/TerminalBounds.lean#L15) · theorem

```lean
@PDEControl.KdV.Estimates.absorb_terminal : ∀ {K Y Z : ℝ}, 0 ≤ Z → K * Y ≤ 1 / 2 → Z ≤ K * Y * (1 + Z) → Z ≤ 2 * K * Y
```

## PDEControl.KdV.Estimates.affine_perturbation

Coercivity on the affine subspace combined with an error estimate off it. H, E and Z are the three norms of h, z-h and z, respectively.

[PDEControl.KdV.Initial](PDEControl/KdV/Initial.lean#L25) · theorem

```lean
@PDEControl.KdV.Estimates.affine_perturbation : ∀ {c K H E Z Q : ℝ},
  0 < c →
    0 ≤ Z →
      Z ≤ H + E → c * H ^ 2 - 2 * K * H * E - K * E ^ 2 ≤ Q → c / 4 * Z ^ 2 - (c / 2 + K + 2 * K ^ 2 / c) * E ^ 2 ≤ Q
```

## PDEControl.KdV.Estimates.cubic_error

Cubic error estimate from spatial norms

[PDEControl.KdV.Sobolev](PDEControl/KdV/Sobolev.lean#L82) · theorem

```lean
@PDEControl.KdV.Estimates.cubic_error : ∀ {L M : ℝ},
  0 < L →
    ∀ {w z y g : ℝ → ℝ},
      ContinuousOn w (Set.Icc 0 L) →
        ContinuousOn y (Set.Icc 0 L) →
          (∀ x ∈ Set.Icc 0 L, HasDerivAt z (g x) x) →
            ContinuousOn g (Set.Icc 0 L) →
              (∀ x ∈ Set.Icc 0 L, |w x| ≤ M) →
                |∫ (x : ℝ) in 0..L, w x * z x * y x * g x| ≤
                  M * (√L / L + 2 * √L) * PDEControl.KdV.Estimates.spatialL2 L y *
                    PDEControl.KdV.Estimates.spatialH1 L z g ^ 2
```

## PDEControl.KdV.Estimates.curvature_loss

Substitute the spatial equation into the Taylor loss, with all constants explicit.

[PDEControl.KdV.Initial](PDEControl/KdV/Initial.lean#L39) · theorem

```lean
@PDEControl.KdV.Estimates.curvature_loss : ∀ {d B ρ Z D : ℝ},
  0 ≤ d → d ≤ B * ρ * (1 + Z) → 0 ≤ D → D * d ^ 2 ≤ D * B ^ 2 * ρ ^ 2 * (1 + Z) ^ 2
```

## PDEControl.KdV.Estimates.initial_five

Convert a quadratic initial loss into a linear lower bound

[PDEControl.KdV.Initial](PDEControl/KdV/Initial.lean#L59) · theorem

```lean
@PDEControl.KdV.Estimates.initial_five : ∀ {ρ C J : ℝ}, 0 ≤ ρ → C * ρ ≤ 1 → 6 * ρ - C * ρ ^ 2 ≤ J → 5 * ρ ≤ J
```

## PDEControl.KdV.Estimates.initial_moment

The completed-square estimate for J(0), valid without any smallness of Z.

[PDEControl.KdV.Initial](PDEControl/KdV/Initial.lean#L47) · theorem

```lean
@PDEControl.KdV.Estimates.initial_moment : ∀ {c E M ρ Z Q J : ℝ},
  0 < c →
    0 ≤ E →
      2 * E * ρ ^ 2 ≤ c / 2 →
        c * Z ^ 2 - E * ρ ^ 2 * (1 + Z) ^ 2 ≤ Q →
          6 * ρ - M * ρ * Z + Q ≤ J → 6 * ρ - (2 * E + M ^ 2 / (2 * c)) * ρ ^ 2 ≤ J
```

## PDEControl.KdV.Estimates.integral_abs_bound

Bound an absolute integral by the L² size

[PDEControl.KdV.Sobolev](PDEControl/KdV/Sobolev.lean#L31) · theorem

```lean
@PDEControl.KdV.Estimates.integral_abs_bound : ∀ {L : ℝ},
  0 ≤ L →
    ∀ {f : ℝ → ℝ},
      ContinuousOn f (Set.uIcc 0 L) → ∫ (x : ℝ) in 0..L, |f x| ≤ √L * PDEControl.KdV.Estimates.spatialL2 L f
```

## PDEControl.KdV.Estimates.integral_abs_product_bound

Bound an integral of an absolute product

[PDEControl.KdV.Sobolev](PDEControl/KdV/Sobolev.lean#L23) · theorem

```lean
@PDEControl.KdV.Estimates.integral_abs_product_bound : ∀ {L : ℝ},
  0 ≤ L →
    ∀ {u v : ℝ → ℝ},
      ContinuousOn u (Set.uIcc 0 L) →
        ContinuousOn v (Set.uIcc 0 L) →
          ∫ (x : ℝ) in 0..L, |u x| * |v x| ≤
            PDEControl.KdV.Estimates.spatialL2 L u * PDEControl.KdV.Estimates.spatialL2 L v
```

## PDEControl.KdV.Estimates.integral_product_square

Integral Cauchy–Schwarz inequality in squared form

[PDEControl.KdV.IntegralBounds](PDEControl/KdV/IntegralBounds.lean#L16) · theorem

```lean
@PDEControl.KdV.Estimates.integral_product_square : ∀ {L : ℝ},
  0 ≤ L →
    ∀ {u v : ℝ → ℝ},
      ContinuousOn u (Set.uIcc 0 L) →
        ContinuousOn v (Set.uIcc 0 L) →
          (∫ (x : ℝ) in 0..L, u x * v x) ^ 2 ≤ (∫ (x : ℝ) in 0..L, u x ^ 2) * ∫ (x : ℝ) in 0..L, v x ^ 2
```

## PDEControl.KdV.Estimates.moment_derivative_nonneg

Nonnegativity of the moment derivative

[PDEControl.KdV.Monotone](PDEControl/KdV/Monotone.lean#L15) · theorem

```lean
@PDEControl.KdV.Estimates.moment_derivative_nonneg : ∀ {L E B R K Y J' : ℝ},
  0 ≤ E → 0 ≤ B → -(K * Y * E) ≤ R → K * Y ≤ 3 / L → J' = 3 / L * E + B + R → 0 ≤ J'
```

## PDEControl.KdV.Estimates.moment_endpoint

Endpoint comparison for a moment with nonnegative derivative

[PDEControl.KdV.Monotone](PDEControl/KdV/Monotone.lean#L19) · theorem

```lean
@PDEControl.KdV.Estimates.moment_endpoint : ∀ {T : ℝ},
  0 ≤ T →
    ∀ {J D : ℝ → ℝ},
      ContinuousOn J (Set.Icc 0 T) →
        (∀ t ∈ Set.Ioo 0 T, HasDerivAt J (D t) t) → (∀ t ∈ Set.Ioo 0 T, 0 ≤ D t) → J 0 ≤ J T
```

## PDEControl.KdV.Estimates.sobolev_interval

Pointwise H¹ estimate on an interval with explicit length dependence

[PDEControl.KdV.Sobolev](PDEControl/KdV/Sobolev.lean#L39) · theorem

```lean
@PDEControl.KdV.Estimates.sobolev_interval : ∀ {L : ℝ},
  0 < L →
    ∀ {z g : ℝ → ℝ},
      (∀ x ∈ Set.Icc 0 L, HasDerivAt z (g x) x) →
        ContinuousOn g (Set.Icc 0 L) →
          ∀ {x : ℝ}, x ∈ Set.Icc 0 L → |z x| ≤ (√L / L + 2 * √L) * PDEControl.KdV.Estimates.spatialH1 L z g
```

## PDEControl.KdV.Estimates.spatialH1

Spatial H¹ size from a function and derivative

[PDEControl.KdV.Sobolev](PDEControl/KdV/Sobolev.lean#L16) · def

```lean
@PDEControl.KdV.Estimates.spatialH1 : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ
```

## PDEControl.KdV.Estimates.spatialL2

Spatial L² size

[PDEControl.KdV.Sobolev](PDEControl/KdV/Sobolev.lean#L15) · def

```lean
@PDEControl.KdV.Estimates.spatialL2 : ℝ → (ℝ → ℝ) → ℝ
```

## PDEControl.KdV.Estimates.spatialL2_sq

Square of the spatial L² size

[PDEControl.KdV.Sobolev](PDEControl/KdV/Sobolev.lean#L19) · theorem

```lean
@PDEControl.KdV.Estimates.spatialL2_sq : ∀ {L : ℝ},
  0 ≤ L → ∀ (f : ℝ → ℝ), PDEControl.KdV.Estimates.spatialL2 L f ^ 2 = ∫ (x : ℝ) in 0..L, f x ^ 2
```

## PDEControl.KdV.Estimates.taylor_left

Taylor's integral remainder at the left endpoint, for the actual spatial functions.

[PDEControl.KdV.Taylor](PDEControl/KdV/Taylor.lean#L16) · theorem

```lean
@PDEControl.KdV.Estimates.taylor_left : ∀ {f f₁ f₂ : ℝ → ℝ} {L : ℝ},
  (∀ t ∈ Set.Icc 0 L, HasDerivAt f (f₁ t) t) →
    (∀ t ∈ Set.Icc 0 L, HasDerivAt f₁ (f₂ t) t) →
      ContinuousOn f₂ (Set.Icc 0 L) →
        ∀ {x : ℝ}, x ∈ Set.Icc 0 L → f x - (f 0 + x * f₁ 0) = ∫ (t : ℝ) in 0..x, (x - t) * f₂ t
```

## PDEControl.KdV.Estimates.taylor_left_bound

A pointwise bound uniform in x, by the spatial L¹ norm of f''.

[PDEControl.KdV.Taylor](PDEControl/KdV/Taylor.lean#L33) · theorem

```lean
@PDEControl.KdV.Estimates.taylor_left_bound : ∀ {f f₁ f₂ : ℝ → ℝ} {L : ℝ},
  0 ≤ L →
    (∀ t ∈ Set.Icc 0 L, HasDerivAt f (f₁ t) t) →
      (∀ t ∈ Set.Icc 0 L, HasDerivAt f₁ (f₂ t) t) →
        ContinuousOn f₂ (Set.Icc 0 L) →
          ∀ {x : ℝ}, x ∈ Set.Icc 0 L → |f x - (f 0 + x * f₁ 0)| ≤ L * ∫ (t : ℝ) in 0..L, |f₂ t|
```

## PDEControl.KdV.Estimates.terminal_lower_bound

Lower bound from comparison of initial and terminal moments

[PDEControl.KdV.TerminalBounds](PDEControl/KdV/TerminalBounds.lean#L30) · theorem

```lean
@PDEControl.KdV.Estimates.terminal_lower_bound : ∀ {C ρ Y J₀ J₁ : ℝ},
  0 < C → 5 * ρ ≤ J₀ → J₀ ≤ J₁ → J₁ ≤ C * Y → 5 / C * ρ ≤ Y
```

## PDEControl.KdV.Estimates.terminal_moment

Upper bound on the terminal moment

[PDEControl.KdV.TerminalBounds](PDEControl/KdV/TerminalBounds.lean#L19) · theorem

```lean
@PDEControl.KdV.Estimates.terminal_moment : ∀ {K M Y Z J : ℝ},
  0 ≤ M → 0 ≤ Z → K * Y ≤ 1 / 2 → Z ≤ K * Y * (1 + Z) → J ≤ M * (Z + Z ^ 2) → J ≤ 4 * M * K * Y
```

## PDEControl.KdV.Estimates.young_square

A square completion with an explicit loss constant.

[PDEControl.KdV.Initial](PDEControl/KdV/Initial.lean#L16) · theorem

```lean
@PDEControl.KdV.Estimates.young_square : ∀ {a : ℝ}, 0 < a → ∀ (x y : ℝ), x * y ≤ a / 2 * x ^ 2 + y ^ 2 / (2 * a)
```

## PDEControl.KdV.Green.airy_green_integral

Integrated Airy Green identity

[PDEControl.KdV.Green](PDEControl/KdV/Green.lean#L37) · theorem

```lean
@PDEControl.KdV.Green.airy_green_integral : ∀ {a b : ℝ} {f f₁ f₂ f₃ h h₁ h₂ h₃ : ℝ → ℝ},
  (∀ x ∈ Set.uIcc a b,
      HasDerivAt f (f₁ x) x ∧
        HasDerivAt f₁ (f₂ x) x ∧
          HasDerivAt f₂ (f₃ x) x ∧ HasDerivAt h (h₁ x) x ∧ HasDerivAt h₁ (h₂ x) x ∧ HasDerivAt h₂ (h₃ x) x) →
    IntervalIntegrable (fun x => (f₁ x + f₃ x) * h x + f x * (h₁ x + h₃ x)) MeasureTheory.MeasureSpace.volume a b →
      ∫ (x : ℝ) in a..b, (f₁ x + f₃ x) * h x + f x * (h₁ x + h₃ x) =
        PDEControl.KdV.Green.greenFlux f f₁ f₂ h h₁ h₂ b - PDEControl.KdV.Green.greenFlux f f₁ f₂ h h₁ h₂ a
```

## PDEControl.KdV.Green.greenFlux

Airy boundary flux

[PDEControl.KdV.Green](PDEControl/KdV/Green.lean#L15) · def

```lean
@PDEControl.KdV.Green.greenFlux : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.KdV.Green.greenFlux_derivative

Spatial derivative of the Green flux

[PDEControl.KdV.Green](PDEControl/KdV/Green.lean#L18) · theorem

```lean
@PDEControl.KdV.Green.greenFlux_derivative : ∀ {f f₁ f₂ h h₁ h₂ : ℝ → ℝ} {x f₃ h₃ : ℝ},
  HasDerivAt f (f₁ x) x →
    HasDerivAt f₁ (f₂ x) x →
      HasDerivAt f₂ f₃ x →
        HasDerivAt h (h₁ x) x →
          HasDerivAt h₁ (h₂ x) x →
            HasDerivAt h₂ h₃ x →
              HasDerivAt (PDEControl.KdV.Green.greenFlux f f₁ f₂ h h₁ h₂) ((f₁ x + f₃) * h x + f x * (h₁ x + h₃)) x
```

## PDEControl.KdV.Green.greenFlux_endpoint

Reduce endpoint flux to a squared boundary derivative

[PDEControl.KdV.Green](PDEControl/KdV/Green.lean#L28) · theorem

```lean
@PDEControl.KdV.Green.greenFlux_endpoint : ∀ (f f₁ f₂ h h₁ h₂ z₁ : ℝ → ℝ) (e : ℝ),
  h₁ e = 0 → h₂ e = -h e → f₂ e = z₁ e ^ 2 → PDEControl.KdV.Green.greenFlux f f₁ f₂ h h₁ h₂ e = h e * z₁ e ^ 2
```

## PDEControl.KdV.HasH3WeakJet

Three distributional derivatives in L².

[PDEControl.KdV.SobolevDomain](PDEControl/KdV/SobolevDomain.lean#L13) · def

```lean
@PDEControl.KdV.HasH3WeakJet : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop
```

## PDEControl.KdV.HasIntervalWeakDeriv

Distributional derivative on an interval.

[PDEControl.KdV.WeakDerivative](PDEControl/KdV/WeakDerivative.lean#L17) · def

```lean
@PDEControl.KdV.HasIntervalWeakDeriv : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
```

## PDEControl.KdV.IntervalL2

Real square integrable states.

[PDEControl.KdV.Spaces](PDEControl/KdV/Spaces.lean#L18) · def

```lean
@PDEControl.KdV.IntervalL2 : (b : ℝ) → AddSubgroup (ℝ →ₘ[PDEControl.KdV.intervalMeasure b] ℝ)
```

## PDEControl.KdV.Lift.airylift_of_lax

Deduce an Airy identity from two Lax relations

[PDEControl.KdV.Nonlinear](PDEControl/KdV/Nonlinear.lean#L38) · theorem

```lean
@PDEControl.KdV.Lift.airylift_of_lax : ∀ (u y z y₁ z₁ z₃ : ℝ),
  z₃ = (1 - z / 6) * y₁ - z₁ * y / 6 → u + (1 + y / 3) * z₁ + (1 - z / 6) * y₁ = 0 → u + z₁ + z₃ = -(y * z₁ / 2)
```

## PDEControl.KdV.Lift.lifted

Nonlinear lift

[PDEControl.KdV.Nonlinear](PDEControl/KdV/Nonlinear.lean#L11) · def

```lean
@PDEControl.KdV.Lift.lifted : ℝ → ℝ
```

## PDEControl.KdV.Lift.lifted_derivative

First derivative of the lift

[PDEControl.KdV.Nonlinear](PDEControl/KdV/Nonlinear.lean#L13) · theorem

```lean
@PDEControl.KdV.Lift.lifted_derivative : ∀ {z : ℝ → ℝ} {x z₁ : ℝ},
  HasDerivAt z z₁ x → HasDerivAt (fun q => PDEControl.KdV.Lift.lifted (z q)) ((6 + z x) * z₁) x
```

## PDEControl.KdV.Lift.lifted_second

Second derivative of the lift

[PDEControl.KdV.Nonlinear](PDEControl/KdV/Nonlinear.lean#L21) · theorem

```lean
@PDEControl.KdV.Lift.lifted_second : ∀ {z z₁ : ℝ → ℝ} {x z₂ : ℝ},
  HasDerivAt z (z₁ x) x → HasDerivAt z₁ z₂ x → HasDerivAt (fun q => (6 + z q) * z₁ q) ((6 + z x) * z₂ + z₁ x ^ 2) x
```

## PDEControl.KdV.Lift.lifted_third

Third derivative of the lift

[PDEControl.KdV.Nonlinear](PDEControl/KdV/Nonlinear.lean#L28) · theorem

```lean
@PDEControl.KdV.Lift.lifted_third : ∀ {z z₁ z₂ : ℝ → ℝ} {x z₃ : ℝ},
  HasDerivAt z (z₁ x) x →
    HasDerivAt z₁ (z₂ x) x →
      HasDerivAt z₂ z₃ x → HasDerivAt (fun q => (6 + z q) * z₂ q + z₁ q ^ 2) ((6 + z x) * z₃ + 3 * z₁ x * z₂ x) x
```

## PDEControl.KdV.Lift.nonlinear_identity

Algebraic nonlinear identity for the lift

[PDEControl.KdV.Nonlinear](PDEControl/KdV/Nonlinear.lean#L45) · theorem

```lean
@PDEControl.KdV.Lift.nonlinear_identity : ∀ (u y z z₁ z₂ z₃ : ℝ),
  u + z₁ + z₃ = -(y * z₁ / 2) →
    z₂ = (1 - z / 6) * y → (6 + z) * u + (6 + z) * z₁ + ((6 + z) * z₃ + 3 * z₁ * z₂) = -(z * y * z₁)
```

## PDEControl.KdV.Positivity.affine_Q

The exact diagonal formula for Q on affine functions.

[PDEControl.KdV.Affine](PDEControl/KdV/Affine.lean#L64) · theorem

```lean
@PDEControl.KdV.Positivity.affine_Q : ∀ {L : ℝ},
  L ≠ 0 →
    ∀ {θ θ₁ θ₂ : ℝ → ℝ},
      (∀ x ∈ Set.uIcc 0 L, HasDerivAt θ (θ₁ x) x) →
        (∀ x ∈ Set.uIcc 0 L, HasDerivAt θ₁ (θ₂ x) x) →
          ContinuousOn θ₂ (Set.uIcc 0 L) →
            θ 0 = 0 →
              θ L = 0 →
                θ₁ 0 = 0 →
                  θ₁ L = 0 →
                    ∀ (a b : ℝ),
                      ∫ (x : ℝ) in 0..L, (θ₂ x / 2 - (x / L - 2 / 3)) * (a + b * x) ^ 2 =
                        L / 6 * a ^ 2 + ((∫ (x : ℝ) in 0..L, θ x) - L ^ 3 / 36) * b ^ 2
```

## PDEControl.KdV.Positivity.affine_weight_integral

Evaluate the polynomial integral for the affine weight

[PDEControl.KdV.Affine](PDEControl/KdV/Affine.lean#L55) · theorem

```lean
@PDEControl.KdV.Positivity.affine_weight_integral : ∀ {L : ℝ},
  L ≠ 0 → ∀ (a b : ℝ), ∫ (x : ℝ) in 0..L, (2 / 3 - x / L) * (a + b * x) ^ 2 = L / 6 * a ^ 2 - L ^ 3 / 36 * b ^ 2
```

## PDEControl.KdV.Positivity.clamped_ibp_twice

Double integration by parts with clamped data on the factor θ. The differentiability hypotheses are restricted to the closed interval.

[PDEControl.KdV.Affine](PDEControl/KdV/Affine.lean#L22) · theorem

```lean
@PDEControl.KdV.Positivity.clamped_ibp_twice : ∀ {L : ℝ} {θ θ₁ θ₂ v v₁ v₂ : ℝ → ℝ},
  (∀ x ∈ Set.uIcc 0 L, HasDerivAt θ (θ₁ x) x) →
    (∀ x ∈ Set.uIcc 0 L, HasDerivAt θ₁ (θ₂ x) x) →
      (∀ x ∈ Set.uIcc 0 L, HasDerivAt v (v₁ x) x) →
        (∀ x ∈ Set.uIcc 0 L, HasDerivAt v₁ (v₂ x) x) →
          ContinuousOn θ₂ (Set.uIcc 0 L) →
            ContinuousOn v₂ (Set.uIcc 0 L) →
              θ 0 = 0 → θ L = 0 → θ₁ 0 = 0 → θ₁ L = 0 → ∫ (x : ℝ) in 0..L, θ₂ x * v x = ∫ (x : ℝ) in 0..L, θ x * v₂ x
```

## PDEControl.KdV.QuadraticFlow.exists_quadratic_solution

Solve a quadratic fixed point equation in a closed ball

[PDEControl.KdV.QuadraticFlow](PDEControl/KdV/QuadraticFlow.lean#L33) · theorem

```lean
@PDEControl.KdV.QuadraticFlow.exists_quadratic_solution : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E) (d : E) {R : ℝ},
  0 ≤ R → ‖d‖ ≤ R / 2 → ‖B‖ * R ≤ 1 / 4 → ∃ y, ‖y‖ ≤ R ∧ d + (B y) y = y
```

## PDEControl.KdV.QuadraticFlow.quadratic_difference

Lipschitz difference estimate for a quadratic map

[PDEControl.KdV.QuadraticFlow](PDEControl/KdV/QuadraticFlow.lean#L20) · theorem

```lean
@PDEControl.KdV.QuadraticFlow.quadratic_difference : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] E) (x y : E), ‖(B x) x - (B y) y‖ ≤ ‖B‖ * (‖x‖ + ‖y‖) * ‖x - y‖
```

## PDEControl.KdV.QuadraticFlow.stable_quadratic_solution

Stability of small quadratic solutions

[PDEControl.KdV.QuadraticFlow](PDEControl/KdV/QuadraticFlow.lean#L60) · theorem

```lean
@PDEControl.KdV.QuadraticFlow.stable_quadratic_solution : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] E) {x y d e : E},
  x = d + (B x) x → y = e + (B y) y → ‖B‖ * (‖x‖ + ‖y‖) ≤ 1 / 2 → ‖x - y‖ ≤ 2 * ‖d - e‖
```

## PDEControl.KdV.Rotating.absorption_scales

Quantified choice of a second small parameter after fixing T.

[PDEControl.KdV.Absorption](PDEControl/KdV/Absorption.lean#L44) · theorem

```lean
@PDEControl.KdV.Rotating.absorption_scales : ∀ {C T : ℝ},
  0 < C →
    0 < T →
      2 * C * T ≤ 1 / 32 →
        ∃ δ > 0, ∀ ε ∈ Set.Icc 0 δ, ∀ κ ∈ Set.Icc (T / 2) (2 * T), C * (ε + κ) ≤ 1 / 16 ∧ C * ε ≤ κ / 16
```

## PDEControl.KdV.Rotating.boundary_remainder_bound

A single endpoint value of HₓₓₓPb−Hₓₓ(Pb)ₓ. The estimate also applies at the right endpoint, where the primitive itself vanishes.

[PDEControl.KdV.Remainder](PDEControl/KdV/Remainder.lean#L71) · theorem

```lean
@PDEControl.KdV.Rotating.boundary_remainder_bound : ∀ {H₂ H₃ P h b bx K ε r : ℝ},
  0 ≤ K →
    0 ≤ ε →
      0 ≤ r →
        |H₂| ≤ K →
          |H₃| ≤ K →
            |P| ≤ K * r →
              |b| ≤ K * ε * |h| →
                |bx| ≤ K * ε * |h| → |H₃ * P * b - H₂ * (h * b + P * bx)| ≤ (K ^ 2 + K ^ 3) * ε * (r ^ 2 + h ^ 2)
```

## PDEControl.KdV.Rotating.density_comparison

3/8 ≤ b/h² ≤ 5/8 whenever |h| ≤ 1/5 (the inequalities also hold at h=0).

[PDEControl.KdV.Absorption](PDEControl/KdV/Absorption.lean#L13) · theorem

```lean
@PDEControl.KdV.Rotating.density_comparison : ∀ (h : ℝ),
  |h| ≤ 1 / 5 → 3 / 8 * h ^ 2 ≤ h ^ 2 / (2 * (1 + h)) ∧ h ^ 2 / (2 * (1 + h)) ≤ 5 / 8 * h ^ 2
```

## PDEControl.KdV.Rotating.gradient_boundary_nonnegative

Nonnegative boundary gradient contribution

[PDEControl.KdV.Absorption](PDEControl/KdV/Absorption.lean#L23) · theorem

```lean
@PDEControl.KdV.Rotating.gradient_boundary_nonnegative : ∀ (κ H₀ HL v₀ vL : ℝ),
  κ ≤ H₀ → HL ≤ κ → 0 ≤ 2 * (κ - HL) * vL ^ 2 - 2 * (κ - H₀) * v₀ ^ 2
```

## PDEControl.KdV.Rotating.integral_majorant

Integral comparison used for both bulk remainders.

[PDEControl.KdV.Remainder](PDEControl/KdV/Remainder.lean#L14) · theorem

```lean
@PDEControl.KdV.Rotating.integral_majorant : ∀ {L A B D : ℝ},
  0 ≤ L →
    ∀ {g q h : ℝ → ℝ},
      Continuous g →
        Continuous q →
          Continuous h →
            (∀ x ∈ Set.Icc 0 L, |g x| ≤ A * q x + B * h x ^ 2 + D) →
              |∫ (x : ℝ) in 0..L, g x| ≤ ((A * ∫ (x : ℝ) in 0..L, q x) + B * ∫ (x : ℝ) in 0..L, h x ^ 2) + D * L
```

## PDEControl.KdV.Rotating.mode_bulk_bound

The contribution of Hₓₓ(Pq(1+b)+3hbₓ)−Hₓh(L)b is O(ε∥h∥₂²). The q input is an L¹ bound; there is no pointwise smallness assumption on q.

[PDEControl.KdV.Remainder](PDEControl/KdV/Remainder.lean#L31) · theorem

```lean
@PDEControl.KdV.Rotating.mode_bulk_bound : ∀ {L K ε r : ℝ},
  0 ≤ L →
    0 ≤ K →
      0 ≤ ε →
        0 ≤ r →
          ∀ {H₁ H₂ P q h b bx : ℝ → ℝ},
            (Continuous fun x => H₂ x * (P x * q x * (1 + b x) + 3 * h x * bx x) - H₁ x * h L * b x) →
              Continuous q →
                Continuous h →
                  (∀ x ∈ Set.Icc 0 L,
                      |H₁ x| ≤ K ∧
                        |H₂ x| ≤ K ∧
                          |P x| ≤ K * r ∧ 0 ≤ q x ∧ |b x| ≤ 1 ∧ |b x| ≤ K * h x ^ 2 ∧ |bx x| ≤ K * ε * |h x|) →
                    |h L| ≤ K * ε →
                      ∫ (x : ℝ) in 0..L, q x ≤ K * ε * r →
                        ∫ (x : ℝ) in 0..L, h x ^ 2 = r ^ 2 →
                          |∫ (x : ℝ) in 0..L, H₂ x * (P x * q x * (1 + b x) + 3 * h x * bx x) - H₁ x * h L * b x| ≤
                            (3 * K ^ 3 + 3 * K ^ 2) * ε * r ^ 2
```

## PDEControl.KdV.Rotating.moment_absorption

The paper's remainder budget implies its two-sided coercive estimate. E=∫h², A=h(0)², B=h(L)², W=∫wP², U=∫b, G is the gradient boundary trace.

[PDEControl.KdV.Absorption](PDEControl/KdV/Absorption.lean#L31) · theorem

```lean
@PDEControl.KdV.Rotating.moment_absorption : ∀ {κ κ' E A B W U G b₀ bL R : ℝ},
  0 ≤ κ →
    1 / 2 ≤ κ' →
      0 ≤ E →
        0 ≤ A →
          0 ≤ B →
            0 ≤ W →
              0 ≤ G →
                3 / 8 * E ≤ U →
                  3 / 8 * A ≤ b₀ →
                    bL ≤ 5 / 8 * B →
                      |R| ≤ E / 16 + κ * (A + B) / 16 + κ * B / 8 →
                        E / 8 + κ * (A + B) / 8 ≤ κ' * (U + W) + G + κ * (B - bL + b₀) + R
```

## PDEControl.KdV.Rotating.right_source_absorption

The boundary Young inequality used for the primitive source h(L).

[PDEControl.KdV.Remainder](PDEControl/KdV/Remainder.lean#L64) · theorem

```lean
@PDEControl.KdV.Rotating.right_source_absorption : ∀ {κ B r v : ℝ},
  0 ≤ κ → 2 * κ * B * r * |v| ≤ κ * v ^ 2 / 8 + 8 * κ * B ^ 2 * r ^ 2
```

## PDEControl.KdV.Rotating.weight_bulk_bound

The cubic-weight bulk remainder, including the right-endpoint source, is controlled by O(κ r²)+κ h(L)²/8. Here r² is the actual integral of h².

[PDEControl.KdV.Remainder](PDEControl/KdV/Remainder.lean#L91) · theorem

```lean
@PDEControl.KdV.Rotating.weight_bulk_bound : ∀ {L K κ r : ℝ},
  0 ≤ L →
    0 ≤ K →
      0 ≤ κ →
        0 ≤ r →
          ∀ {w w₁ w₃ P q h : ℝ → ℝ},
            (Continuous fun x =>
                (w₁ x + w₃ x) * P x ^ 2 - 3 * w₁ x * h x ^ 2 + 2 * w x * P x * (h L + q x * (1 + h x))) →
              Continuous q →
                Continuous h →
                  (∀ x ∈ Set.Icc 0 L,
                      |w x| ≤ 1 ∧ |w₁ x| ≤ K ∧ |w₁ x + w₃ x| ≤ K ∧ |P x| ≤ K * r ∧ 0 ≤ q x ∧ |h x| ≤ 1) →
                    ∫ (x : ℝ) in 0..L, q x ≤ K * r →
                      ∫ (x : ℝ) in 0..L, h x ^ 2 = r ^ 2 →
                        |κ *
                              ∫ (x : ℝ) in 0..L,
                                (w₁ x + w₃ x) * P x ^ 2 - 3 * w₁ x * h x ^ 2 +
                                  2 * w x * P x * (h L + q x * (1 + h x))| ≤
                          (4 * K ^ 2 + 3 * K + L * K ^ 3 + 8 * (L * K) ^ 2) * κ * r ^ 2 + κ * h L ^ 2 / 8
```

## PDEControl.KdV.SmallData.absorb_lipschitz

Absorb a Lipschitz error

[PDEControl.KdV.SmallData](PDEControl/KdV/SmallData.lean#L26) · theorem

```lean
@PDEControl.KdV.SmallData.absorb_lipschitz : ∀ {C e u q : ℝ}, 0 ≤ e → q ≤ 1 / 2 → e ≤ C * u + q * e → e ≤ 2 * C * u
```

## PDEControl.KdV.SmallData.uniform_small_radii

Uniform radii for small data

[PDEControl.KdV.SmallData](PDEControl/KdV/SmallData.lean#L12) · theorem

```lean
@PDEControl.KdV.SmallData.uniform_small_radii : ∀ {K N ε : ℝ},
  0 ≤ K → 0 ≤ N → 0 < ε → ∃ r η, 0 < r ∧ 0 < η ∧ ∀ (ρ U : ℝ), ρ < r → U < η → K * (ρ * N + U) < ε
```

## PDEControl.KdV.SmoothInput

Smooth compactly supported tests.

[PDEControl.KdV.Spaces](PDEControl/KdV/Spaces.lean#L19) · def

```lean
@PDEControl.KdV.SmoothInput : ℝ → Type
```

## PDEControl.KdV.Spectrum.normalized_direction

A smooth interior test with prescribed unit pairing.

[PDEControl.KdV.Direction](PDEControl/KdV/Direction.lean#L16) · theorem

```lean
@PDEControl.KdV.Spectrum.normalized_direction : ∀ {L : ℝ},
  0 < L →
    ∀ {v : ℝ → ℝ},
      Continuous v →
        ∫ (x : ℝ) in 0..L, v x ≠ 0 →
          ∃ ψ,
            ContDiff ℝ (↑⊤) ψ ∧
              HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo 0 L ∧ ∫ (x : ℝ) in 0..L, ψ x * v x = 1 ∧ ψ ≠ 0
```

## PDEControl.KdV.Static.cubicForcing

Replacing the state by σα+σ²β in the scaled quadratic KdV term, after canceling the second-order forcing, produces the cubic and quartic fluxes.

[PDEControl.KdV.Cubic](PDEControl/KdV/Cubic.lean#L17) · theorem

```lean
@PDEControl.KdV.Static.cubicForcing : ∀ (σ α β αx βx : ℝ),
  6 * ((σ * α + σ ^ 2 * β) / 6) * ((σ * αx + σ ^ 2 * βx) / 6) - σ ^ 2 * α * αx / 6 =
    σ ^ 3 * (αx * β + α * βx) / 6 + σ ^ 4 * (2 * β * βx) / 12
```

## PDEControl.KdV.Static.cubicWrCancellation

The two product Wronskians in the comparison calculation form one total derivative.

[PDEControl.KdV.Cubic](PDEControl/KdV/Cubic.lean#L54) · theorem

```lean
@PDEControl.KdV.Static.cubicWrCancellation : ∀ (w w1 w2 y y1 y2 : ℂ),
  -PDEControl.KdV.Static.wr w w1 (y * y1) (y1 * y1 + y * y2) -
      PDEControl.KdV.Static.wr (y * w1) (y1 * w1 + y * w2) y y1 =
    -(y1 * PDEControl.KdV.Static.wr w w1 y y1 + y * (w * y2 - w2 * y))
```

## PDEControl.KdV.Static.forcedBalanceIntegral

Integrated forced spectral balance. Its right-hand side vanishes for loops whose two endpoint eigenvalues both equal 1/4.

[PDEControl.KdV.Propagation](PDEControl/KdV/Propagation.lean#L18) · theorem

```lean
@PDEControl.KdV.Static.forcedBalanceIntegral : ∀ {T : ℝ},
  0 ≤ T →
    ∀ {eigen B source : ℝ → ℝ},
      ContinuousOn eigen (Set.Icc 0 T) →
        ContinuousOn B (Set.Icc 0 T) →
          ContinuousOn source (Set.Icc 0 T) →
            (∀ t ∈ Set.Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1) * B t + source t) t) →
              ∫ (t : ℝ) in 0..T, Real.exp (-(4 * ∫ (x : ℝ) in 0..t, B x)) * source t =
                (eigen T - 1 / 4) * Real.exp (-(4 * ∫ (x : ℝ) in 0..T, B x)) - (eigen 0 - 1 / 4)
```

## PDEControl.KdV.Static.propagateGap

Propagation of the gap at 1/4 on a closed time interval from the unforced scalar balance with coefficient `B`. Only continuity at the two endpoints is used.

[PDEControl.KdV.Propagation](PDEControl/KdV/Propagation.lean#L55) · theorem

```lean
@PDEControl.KdV.Static.propagateGap : ∀ {T : ℝ},
  0 ≤ T →
    ∀ {eigen B : ℝ → ℝ},
      ContinuousOn eigen (Set.Icc 0 T) →
        ContinuousOn B (Set.Icc 0 T) →
          (∀ t ∈ Set.Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1) * B t) t) →
            eigen T - 1 / 4 = (eigen 0 - 1 / 4) * Real.exp (4 * ∫ (t : ℝ) in 0..T, B t)
```

## PDEControl.KdV.Static.terminalGapLower

If `|B| ≤ K`, the terminal absolute gap decays by at most exp(-4KT).

[PDEControl.KdV.Propagation](PDEControl/KdV/Propagation.lean#L77) · theorem

```lean
@PDEControl.KdV.Static.terminalGapLower : ∀ {T K : ℝ},
  0 ≤ T →
    ∀ {eigen B : ℝ → ℝ},
      ContinuousOn eigen (Set.Icc 0 T) →
        ContinuousOn B (Set.Icc 0 T) →
          (∀ t ∈ Set.Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1) * B t) t) →
            (∀ t ∈ Set.Icc 0 T, -K ≤ B t) → |eigen 0 - 1 / 4| * Real.exp (-4 * K * T) ≤ |eigen T - 1 / 4|
```

## PDEControl.KdV.Static.terminalStateNormFromSpectralEstimates

Assembly of the quantitative endpoint estimate from the initial min--max shift, the uniform flux coefficient bound and the terminal spectral Lipschitz bound. The analytic estimates remain explicit inputs.

[PDEControl.KdV.Propagation](PDEControl/KdV/Propagation.lean#L94) · theorem

```lean
@PDEControl.KdV.Static.terminalStateNormFromSpectralEstimates : ∀ {T M Cflux Clip c ρ yNorm : ℝ} {eigen B : ℝ → ℝ},
  0 ≤ T →
    0 < Clip →
      ContinuousOn eigen (Set.Icc 0 T) →
        ContinuousOn B (Set.Icc 0 T) →
          (∀ t ∈ Set.Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1) * B t) t) →
            (∀ t ∈ Set.Icc 0 T, -(Cflux * M) ≤ B t) →
              eigen 0 ≤ 1 / 4 - c * ρ →
                |eigen T - 1 / 4| ≤ Clip * yNorm → c / Clip * ρ * Real.exp (-(4 * Cflux) * M * T) ≤ yNorm
```

## PDEControl.KdV.Static.thresholdIff

The threshold is reached at one endpoint exactly when reached at the other.

[PDEControl.KdV.Propagation](PDEControl/KdV/Propagation.lean#L69) · theorem

```lean
@PDEControl.KdV.Static.thresholdIff : ∀ {T : ℝ},
  0 ≤ T →
    ∀ {eigen B : ℝ → ℝ},
      ContinuousOn eigen (Set.Icc 0 T) →
        ContinuousOn B (Set.Icc 0 T) →
          (∀ t ∈ Set.Ioo 0 T, HasDerivAt eigen ((4 * eigen t - 1) * B t) t) → (eigen T = 1 / 4 ↔ eigen 0 = 1 / 4)
```

## PDEControl.KdV.Static.wr

Wronskian of two first-order jets

[PDEControl.KdV.Cubic](PDEControl/KdV/Cubic.lean#L21) · def

```lean
@PDEControl.KdV.Static.wr : {R : Type u_1} → [CommRing R] → R → R → R → R → R
```

## PDEControl.KdV.Static.wrDerivative

First derivative of the Wronskian on the real spatial axis, allowing complex profiles.

[PDEControl.KdV.Cubic](PDEControl/KdV/Cubic.lean#L25) · theorem

```lean
@PDEControl.KdV.Static.wrDerivative : ∀ {v v' w w' : ℝ → ℂ} {x : ℝ} {v'' w'' : ℂ},
  HasDerivAt v (v' x) x →
    HasDerivAt w (w' x) x →
      HasDerivAt v' v'' x →
        HasDerivAt w' w'' x →
          HasDerivAt (fun y => PDEControl.KdV.Static.wr (v y) (v' y) (w y) (w' y)) (v x * w'' - v'' * w x) x
```

## PDEControl.KdV.Static.wrEndpoint

The derivative of the Wronskian vanishes at a common Dirichlet endpoint; the derivative values of the two profiles there are unrestricted.

[PDEControl.KdV.Cubic](PDEControl/KdV/Cubic.lean#L45) · theorem

```lean
@PDEControl.KdV.Static.wrEndpoint : ∀ {v v' w w' : ℝ → ℂ} {x : ℝ} {v'' w'' : ℂ},
  HasDerivAt v (v' x) x →
    HasDerivAt w (w' x) x →
      HasDerivAt v' v'' x →
        HasDerivAt w' w'' x →
          v x = 0 →
            w x = 0 →
              PDEControl.KdV.Static.wr (v x) (v' x) (w x) (w' x) = 0 ∧
                HasDerivAt (fun y => PDEControl.KdV.Static.wr (v y) (v' y) (w y) (w' y)) 0 x
```

## PDEControl.KdV.Static.wrKdV

Algebraic fourth-order jet form of the Wronskian commutator for `L = ∂ + ∂³`.

[PDEControl.KdV.Cubic](PDEControl/KdV/Cubic.lean#L36) · theorem

```lean
@PDEControl.KdV.Static.wrKdV : ∀ (v v1 v2 v3 v4 w w1 w2 w3 w4 : ℂ),
  v * w2 - v2 * w + (2 * v1 * w3 + v * w4 - v4 * w - 2 * v3 * w1) =
    PDEControl.KdV.Static.wr (v1 + v3) (v2 + v4) w w1 + PDEControl.KdV.Static.wr v v1 (w1 + w3) (w2 + w4) +
      3 * (v1 * (w1 + w3) - (v1 + v3) * w1)
```

## PDEControl.KdV.TwoTimeGreen.twoTimeGreen

Two-time Green formula for absolutely continuous Dirichlet profiles

[PDEControl.KdV.TwoTimeGreen](PDEControl/KdV/TwoTimeGreen.lean#L20) · theorem

```lean
@PDEControl.KdV.TwoTimeGreen.twoTimeGreen : ∀ {L ls lt : ℝ} {as_ at_ u ux v vx : ℝ → ℝ},
  AbsolutelyContinuousOnInterval u 0 L →
    AbsolutelyContinuousOnInterval ux 0 L →
      AbsolutelyContinuousOnInterval v 0 L →
        AbsolutelyContinuousOnInterval vx 0 L →
          u 0 = 0 ∧ v 0 = 0 →
            u L = 0 ∧ v L = 0 →
              (∀ᵐ (x : ℝ),
                  x ∈ Set.uIoc 0 L →
                    deriv u x = ux x ∧
                      deriv v x = vx x ∧ deriv ux x = -(as_ x + ls) * u x ∧ deriv vx x = -(at_ x + lt) * v x) →
                IntervalIntegrable (fun x => (at_ x - as_ x) * (u x * v x)) MeasureTheory.MeasureSpace.volume 0 L →
                  (lt - ls) * ∫ (x : ℝ) in 0..L, u x * v x = -∫ (x : ℝ) in 0..L, (at_ x - as_ x) * (u x * v x)
```

## PDEControl.KdV.Variation.derivativeOfTwoTimeIdentity

Differentiate a two-time identity

[PDEControl.KdV.Variation](PDEControl/KdV/Variation.lean#L20) · theorem

```lean
@PDEControl.KdV.Variation.derivativeOfTwoTimeIdentity : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {a : ℝ → E →L[ℝ] ℝ} {adot : E →L[ℝ] ℝ} {t : ℝ} {eigen overlap : ℝ → ℝ} {test : ℝ → E}
  {square : E},
  HasDerivAt a adot t →
    Filter.Tendsto overlap (nhdsWithin t {t}ᶜ) (nhds 1) →
      Filter.Tendsto test (nhdsWithin t {t}ᶜ) (nhds square) →
        (∀ᶠ (s : ℝ) in nhdsWithin t {t}ᶜ, (eigen s - eigen t) * overlap s = -(a s - a t) (test s)) →
          HasDerivAt eigen (-adot square) t
```

## PDEControl.KdV.Variation.twoTimeLipschitz

Lipschitz estimate from nonvanishing overlap

[PDEControl.KdV.Variation](PDEControl/KdV/Variation.lean#L47) · theorem

```lean
@PDEControl.KdV.Variation.twoTimeLipschitz : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (difference : E →L[ℝ] ℝ) (test : E) {gap overlap K : ℝ},
  gap * overlap = -difference test → 1 / 2 ≤ |overlap| → ‖test‖ ≤ K → |gap| ≤ 2 * K * ‖difference‖
```

## PDEControl.KdV.WeakFlux.integratedSpectralFlux

Integrated spectral flux under absolute continuity assumptions

[PDEControl.KdV.WeakFlux](PDEControl/KdV/WeakFlux.lean#L18) · theorem

```lean
@PDEControl.KdV.WeakFlux.integratedSpectralFlux : ∀ {L eig : ℝ} {a w wxxx G : ℝ → ℝ},
  AbsolutelyContinuousOnInterval a 0 L →
    AbsolutelyContinuousOnInterval w 0 L →
      a 0 = 0 →
        a L = 0 →
          (∀ᵐ (x : ℝ), x ∈ Set.uIoc 0 L → wxxx x = -4 * (a x + eig) * deriv w x - 2 * deriv a x * w x) →
            IntervalIntegrable (fun x => G x * deriv w x) MeasureTheory.MeasureSpace.volume 0 L →
              IntervalIntegrable (fun x => a x * deriv w x) MeasureTheory.MeasureSpace.volume 0 L →
                ∫ (x : ℝ) in 0..L, G x * deriv w x - a x * (deriv w x + wxxx x) - 3 * a x ^ 2 * deriv w x =
                  ((4 * eig - 1) * ∫ (x : ℝ) in 0..L, a x * deriv w x) + ∫ (x : ℝ) in 0..L, G x * deriv w x
```

## PDEControl.KdV.Weight.weight

Weight for the balance law

[PDEControl.KdV.Weight](PDEControl/KdV/Weight.lean#L14) · def

```lean
@PDEControl.KdV.Weight.weight : ℝ → ℝ → ℝ → ℝ
```

## PDEControl.KdV.Weight.weight_t

Time derivative of the weight

[PDEControl.KdV.Weight](PDEControl/KdV/Weight.lean#L21) · theorem

```lean
@PDEControl.KdV.Weight.weight_t : ∀ (L t x : ℝ), HasDerivAt (fun s => PDEControl.KdV.Weight.weight L s x) (-4 / L) t
```

## PDEControl.KdV.Weight.weight_x

Spatial derivative of the weight

[PDEControl.KdV.Weight](PDEControl/KdV/Weight.lean#L16) · theorem

```lean
@PDEControl.KdV.Weight.weight_x : ∀ (L t x : ℝ), HasDerivAt (PDEControl.KdV.Weight.weight L t) (1 / L) x
```

## PDEControl.KdV.Weight.weightedFlux

Weighted boundary flux

[PDEControl.KdV.Weight](PDEControl/KdV/Weight.lean#L26) · def

```lean
@PDEControl.KdV.Weight.weightedFlux : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.KdV.Weight.weightedFlux_derivative

Differentiate the flux

[PDEControl.KdV.Weight](PDEControl/KdV/Weight.lean#L29) · theorem

```lean
@PDEControl.KdV.Weight.weightedFlux_derivative : ∀ {k x z₃ : ℝ} {w z z₁ z₂ : ℝ → ℝ},
  HasDerivAt w k x →
    HasDerivAt z (z₁ x) x →
      HasDerivAt z₁ (z₂ x) x →
        HasDerivAt z₂ z₃ x →
          HasDerivAt (PDEControl.KdV.Weight.weightedFlux k w z z₁ z₂)
            (k * z x ^ 2 + 2 * w x * z x * z₁ x + 2 * w x * z x * z₃ - 3 * k * z₁ x ^ 2) x
```

## PDEControl.KdV.Weight.weightedFlux_endpoint

Evaluate the flux at a vanishing second derivative

[PDEControl.KdV.Weight](PDEControl/KdV/Weight.lean#L41) · theorem

```lean
@PDEControl.KdV.Weight.weightedFlux_endpoint : ∀ (k : ℝ) (w z z₁ z₂ : ℝ → ℝ) (e : ℝ),
  z₂ e = 0 → PDEControl.KdV.Weight.weightedFlux k w z z₁ z₂ e = w e * z e ^ 2 - 2 * k * z e * z₁ e - w e * z₁ e ^ 2
```

## PDEControl.KdV.Weight.weighted_balance

Local weighted balance law

[PDEControl.KdV.Weight](PDEControl/KdV/Weight.lean#L54) · theorem

```lean
@PDEControl.KdV.Weight.weighted_balance : ∀ (k w z y z₁ z₃ zt : ℝ),
  zt + z₁ + z₃ = -(y * z₁ / 2) →
    -(-4 * k) * z ^ 2 - 2 * w * z * zt =
      3 * k * (z ^ 2 + z₁ ^ 2) + (k * z ^ 2 + 2 * w * z * z₁ + 2 * w * z * z₃ - 3 * k * z₁ ^ 2) + w * z * y * z₁
```

## PDEControl.KdV.Weight.weighted_density_derivative

Differentiate the weighted density

[PDEControl.KdV.Weight](PDEControl/KdV/Weight.lean#L45) · theorem

```lean
@PDEControl.KdV.Weight.weighted_density_derivative : ∀ {w z : ℝ → ℝ} {t wt zt : ℝ},
  HasDerivAt w wt t → HasDerivAt z zt t → HasDerivAt (fun s => -w s * z s ^ 2) (-wt * z t ^ 2 - 2 * w t * z t * zt) t
```

## PDEControl.KdV.Weight.weighted_flux_integral

Integrate the weighted flux

[PDEControl.KdV.Weight](PDEControl/KdV/Weight.lean#L60) · theorem

```lean
@PDEControl.KdV.Weight.weighted_flux_integral : ∀ {a b k : ℝ} {w z z₁ z₂ z₃ : ℝ → ℝ},
  (∀ x ∈ Set.uIcc a b, HasDerivAt w k x ∧ HasDerivAt z (z₁ x) x ∧ HasDerivAt z₁ (z₂ x) x ∧ HasDerivAt z₂ (z₃ x) x) →
    IntervalIntegrable (fun x => k * z x ^ 2 + 2 * w x * z x * z₁ x + 2 * w x * z x * z₃ x - 3 * k * z₁ x ^ 2)
        MeasureTheory.MeasureSpace.volume a b →
      ∫ (x : ℝ) in a..b, k * z x ^ 2 + 2 * w x * z x * z₁ x + 2 * w x * z x * z₃ x - 3 * k * z₁ x ^ 2 =
        PDEControl.KdV.Weight.weightedFlux k w z z₁ z₂ b - PDEControl.KdV.Weight.weightedFlux k w z z₁ z₂ a
```

## PDEControl.KdV.continuousOn_interval_memLp

Continuous representatives are square integrable.

[PDEControl.KdV.WeakDerivative](PDEControl/KdV/WeakDerivative.lean#L21) · theorem

```lean
@PDEControl.KdV.continuousOn_interval_memLp : ∀ {L : ℝ} {u : ℝ → ℝ},
  ContinuousOn u (Set.Icc 0 L) → MeasureTheory.MemLp u 2 (PDEControl.KdV.intervalMeasure L)
```

## PDEControl.KdV.h3_representatives

Absolutely continuous representatives through order two with simultaneous integral identities.

[PDEControl.KdV.SobolevDomain](PDEControl/KdV/SobolevDomain.lean#L41) · theorem

```lean
@PDEControl.KdV.h3_representatives : ∀ {L : ℝ},
  0 < L →
    ∀ {v p q d : ℝ → ℝ},
      PDEControl.KdV.HasH3WeakJet L v p q d →
        ∃ V P Q,
          v =ᵐ[PDEControl.KdV.intervalMeasure L] V ∧
            p =ᵐ[PDEControl.KdV.intervalMeasure L] P ∧
              q =ᵐ[PDEControl.KdV.intervalMeasure L] Q ∧
                AbsolutelyContinuousOnInterval V 0 L ∧
                  AbsolutelyContinuousOnInterval P 0 L ∧
                    AbsolutelyContinuousOnInterval Q 0 L ∧
                      ∀ b ∈ Set.Icc 0 L,
                        V b - V 0 = ∫ (t : ℝ) in 0..b, P t ∧
                          P b - P 0 = ∫ (t : ℝ) in 0..b, Q t ∧ Q b - Q 0 = ∫ (t : ℝ) in 0..b, d t
```

## PDEControl.KdV.intervalMeasure

Lebesgue measure restricted to the interval.

[PDEControl.KdV.Spaces](PDEControl/KdV/Spaces.lean#L17) · def

```lean
@PDEControl.KdV.intervalMeasure : ℝ → MeasureTheory.Measure ℝ
```

## PDEControl.KdV.intervalOpen

Open spatial interval.

[PDEControl.KdV.Spaces](PDEControl/KdV/Spaces.lean#L15) · def

```lean
@PDEControl.KdV.intervalOpen : ℝ → TopologicalSpace.Opens ℝ
```

## PDEControl.KdV.smoothSubspace

Smooth test classes in the state space.

[PDEControl.KdV.Spaces](PDEControl/KdV/Spaces.lean#L25) · def

```lean
@PDEControl.KdV.smoothSubspace : (b : ℝ) → Submodule ℝ ↥(PDEControl.KdV.IntervalL2 b)
```

## PDEControl.KdV.smooth_memLp

Smooth tests are square integrable.

[PDEControl.KdV.Spaces](PDEControl/KdV/Spaces.lean#L21) · theorem

```lean
@PDEControl.KdV.smooth_memLp : ∀ {b : ℝ} (g : PDEControl.KdV.SmoothInput b),
  MeasureTheory.MemLp (⇑g) 2 (PDEControl.KdV.intervalMeasure b)
```

## PDEControl.KdV.testDerivative

Derivative of a test function.

[PDEControl.KdV.TestOperator](PDEControl/KdV/TestOperator.lean#L13) · def

```lean
@PDEControl.KdV.testDerivative : {L : ℝ} → PDEControl.KdV.SmoothInput L → PDEControl.KdV.SmoothInput L
```

## PDEControl.KdV.testKdV

Third order dispersive test operator.

[PDEControl.KdV.TestOperator](PDEControl/KdV/TestOperator.lean#L18) · def

```lean
@PDEControl.KdV.testKdV : {L : ℝ} → PDEControl.KdV.SmoothInput L → PDEControl.KdV.SmoothInput L
```

## PDEControl.KdV.testKdV_apply

Pointwise expression of the test operator.

[PDEControl.KdV.TestOperator](PDEControl/KdV/TestOperator.lean#L21) · theorem

```lean
@PDEControl.KdV.testKdV_apply : ∀ {L : ℝ} (g : PDEControl.KdV.SmoothInput L) (x : ℝ),
  (PDEControl.KdV.testKdV g) x = deriv (⇑g) x + deriv (deriv (deriv ⇑g)) x
```

## PDEControl.KdV.test_iterate_boundary

Vanishing boundary data for every test iterate.

[PDEControl.KdV.TestOperator](PDEControl/KdV/TestOperator.lean#L25) · theorem

```lean
@PDEControl.KdV.test_iterate_boundary : ∀ {L : ℝ} (g : PDEControl.KdV.SmoothInput L) (n : ℕ),
  have v := PDEControl.KdV.testKdV^[n] g;
  v 0 = 0 ∧ v L = 0 ∧ deriv (⇑v) L = 0
```

## PDEControl.KdV.weakDeriv_congr_ae

Weak differentiation respects almost everywhere equality.

[PDEControl.KdV.WeakDerivative](PDEControl/KdV/WeakDerivative.lean#L116) · theorem

```lean
@PDEControl.KdV.weakDeriv_congr_ae : ∀ {L : ℝ} {u v u' v' : ℝ → ℝ},
  PDEControl.KdV.HasIntervalWeakDeriv L u v →
    u =ᵐ[PDEControl.KdV.intervalMeasure L] u' →
      v =ᵐ[PDEControl.KdV.intervalMeasure L] v' → PDEControl.KdV.HasIntervalWeakDeriv L u' v'
```

## PDEControl.KdV.weakDeriv_iff_primitive

Characterization of interval weak derivatives by primitives.

[PDEControl.KdV.WeakDerivative](PDEControl/KdV/WeakDerivative.lean#L162) · theorem

```lean
@PDEControl.KdV.weakDeriv_iff_primitive : ∀ {L : ℝ},
  0 < L →
    ∀ {u v : ℝ → ℝ},
      MeasureTheory.MemLp u 2 (PDEControl.KdV.intervalMeasure L) →
        MeasureTheory.MemLp v 2 (PDEControl.KdV.intervalMeasure L) →
          (PDEControl.KdV.HasIntervalWeakDeriv L u v ↔
            ∃ c, u =ᵐ[PDEControl.KdV.intervalMeasure L] PDEControl.KdV.weakPrimitive c v)
```

## PDEControl.KdV.weakDeriv_unique

Almost everywhere uniqueness of square integrable distributional derivatives.

[PDEControl.KdV.SobolevDomain](PDEControl/KdV/SobolevDomain.lean#L18) · theorem

```lean
@PDEControl.KdV.weakDeriv_unique : ∀ {L : ℝ} {u v w : ℝ → ℝ},
  MeasureTheory.MemLp v 2 (PDEControl.KdV.intervalMeasure L) →
    MeasureTheory.MemLp w 2 (PDEControl.KdV.intervalMeasure L) →
      PDEControl.KdV.HasIntervalWeakDeriv L u v →
        PDEControl.KdV.HasIntervalWeakDeriv L u w → v =ᵐ[PDEControl.KdV.intervalMeasure L] w
```

## PDEControl.KdV.weakPrimitive

Primitive with specified left trace.

[PDEControl.KdV.WeakDerivative](PDEControl/KdV/WeakDerivative.lean#L132) · def

```lean
@PDEControl.KdV.weakPrimitive : ℝ → (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.KdV.weakPrimitive_ac

Absolute continuity of the primitive.

[PDEControl.KdV.WeakDerivative](PDEControl/KdV/WeakDerivative.lean#L134) · theorem

```lean
@PDEControl.KdV.weakPrimitive_ac : ∀ {L : ℝ},
  0 < L →
    ∀ {v : ℝ → ℝ},
      MeasureTheory.MemLp v 2 (PDEControl.KdV.intervalMeasure L) →
        ∀ (c : ℝ), AbsolutelyContinuousOnInterval (PDEControl.KdV.weakPrimitive c v) 0 L
```

## PDEControl.KdV.weakPrimitive_hasWeakDeriv

The primitive has the prescribed weak derivative.

[PDEControl.KdV.WeakDerivative](PDEControl/KdV/WeakDerivative.lean#L139) · theorem

```lean
@PDEControl.KdV.weakPrimitive_hasWeakDeriv : ∀ {L : ℝ},
  0 < L →
    ∀ {v : ℝ → ℝ},
      MeasureTheory.MemLp v 2 (PDEControl.KdV.intervalMeasure L) →
        ∀ (c : ℝ), PDEControl.KdV.HasIntervalWeakDeriv L (PDEControl.KdV.weakPrimitive c v) v
```

## PDEControl.KdV.weak_zero_is_constant

Functions with zero weak derivative are almost everywhere constant.

[PDEControl.KdV.WeakDerivative](PDEControl/KdV/WeakDerivative.lean#L71) · theorem

```lean
@PDEControl.KdV.weak_zero_is_constant : ∀ {L : ℝ},
  0 < L →
    ∀ {u : ℝ → ℝ},
      MeasureTheory.MemLp u 2 (PDEControl.KdV.intervalMeasure L) →
        PDEControl.KdV.HasIntervalWeakDeriv L u 0 → ∃ C, u =ᵐ[PDEControl.KdV.intervalMeasure L] fun x => C
```

## PDEControl.NS.AdjointCalculus.a19AdjointCLM

Adjoint operation as a continuous linear map

[PDEControl.NS.AdjointCalculus](PDEControl/NS/AdjointCalculus.lean#L21) · def

```lean
@PDEControl.NS.AdjointCalculus.a19AdjointCLM : (E : Type u_1) →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → [CompleteSpace E] → (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E
```

## PDEControl.NS.AdjointCalculus.a19_adjointCLM_apply

Evaluate the adjoint operation

[PDEControl.NS.AdjointCalculus](PDEControl/NS/AdjointCalculus.lean#L39) · theorem

```lean
@PDEControl.NS.AdjointCalculus.a19_adjointCLM_apply : ∀ (E : Type u_1) [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : CompleteSpace E] (A : E →L[ℝ] E),
  (PDEControl.NS.AdjointCalculus.a19AdjointCLM E) A = ContinuousLinearMap.adjoint A
```

## PDEControl.NS.AdjointCalculus.a19_adjointCLM_norm_le

Norm bound on the adjoint operation

[PDEControl.NS.AdjointCalculus](PDEControl/NS/AdjointCalculus.lean#L43) · theorem

```lean
@PDEControl.NS.AdjointCalculus.a19_adjointCLM_norm_le : ∀ (E : Type u_1) [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : CompleteSpace E], ‖PDEControl.NS.AdjointCalculus.a19AdjointCLM E‖ ≤ 1
```

## PDEControl.NS.AdjointCalculus.a19_adjoint_hasDerivAt

Differentiate an operator adjoint

[PDEControl.NS.AdjointCalculus](PDEControl/NS/AdjointCalculus.lean#L50) · theorem

```lean
@PDEControl.NS.AdjointCalculus.a19_adjoint_hasDerivAt : ∀ (E : Type u_1) [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : CompleteSpace E] (A : ℝ → E →L[ℝ] E) (A' : E →L[ℝ] E) (t : ℝ),
  HasDerivAt A A' t → HasDerivAt (fun s => ContinuousLinearMap.adjoint (A s)) (ContinuousLinearMap.adjoint A') t
```

## PDEControl.NS.ContractionBall.short_length

Choose a short interval to absorb a fourth-root factor

[PDEControl.NS.ContractionBall](PDEControl/NS/ContractionBall.lean#L33) · theorem

```lean
@PDEControl.NS.ContractionBall.short_length : ∀ (C M K : ℝ),
  ∃ δ,
    0 < δ ∧ δ ≤ 1 ∧ ∀ (s : ℝ), 0 ≤ s → s ≤ δ → 3 * (C * s ^ (1 / 4) * M * M) ≤ 1 ∧ 4 * (C * s ^ (1 / 4) * M * K) ≤ 1 / 2
```

## PDEControl.NS.ContractionBall.unit_fixed

Fixed point of a half-contraction on the closed unit ball

[PDEControl.NS.ContractionBall](PDEControl/NS/ContractionBall.lean#L16) · theorem

```lean
@PDEControl.NS.ContractionBall.unit_fixed : ∀ {E : Type} [inst : NormedAddCommGroup E] [CompleteSpace E] (F : E → E),
  (∀ (x : E), ‖x‖ ≤ 1 → ‖F x‖ ≤ 1) →
    (∀ (x : E), ‖x‖ ≤ 1 → ∀ (y : E), ‖y‖ ≤ 1 → ‖F x - F y‖ ≤ 1 / 2 * ‖x - y‖) → ∃ x, ‖x‖ ≤ 1 ∧ F x = x
```

## PDEControl.NS.Cutoff.compact_embedding_opNorm_zero

Operator norm convergence after a compact embedding.

[PDEControl.NS.CompactEmbedding](PDEControl/NS/CompactEmbedding.lean#L159) · theorem

```lean
@PDEControl.NS.Cutoff.compact_embedding_opNorm_zero : ∀ {ι : Type u_1} {X : Type u_2} {H : Type u_3} {F : Type u_4}
  {G : Type u_5} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup H]
  [inst_3 : NormedSpace ℝ H] [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace ℝ F] [inst_6 : NormedAddCommGroup G]
  [inst_7 : NormedSpace ℝ G] (l : Filter ι) (j : X →L[ℝ] H) (A : ι → H →L[ℝ] F) (B : ι → H →L[ℝ] G) (D : Set H)
  (MA MB : ℝ),
  0 ≤ MA →
    0 ≤ MB →
      Dense D →
        IsCompact (closure (⇑j '' Metric.closedBall 0 1)) →
          (∀ᶠ (i : ι) in l, ∀ (x : H), ‖(A i) x‖ ≤ MA * ‖x‖) →
            (∀ᶠ (i : ι) in l, ∀ (x : H), ‖(B i) x‖ ≤ MB * ‖x‖) →
              (∀ x ∈ D, Filter.Tendsto (fun i => (A i) x) l (nhds 0)) →
                (∀ x ∈ D, Filter.Tendsto (fun i => (B i) x) l (nhds 0)) →
                  Filter.Tendsto (fun i => ‖A i ∘SL j‖ + ‖B i ∘SL j‖) l (nhds 0)
```

## PDEControl.NS.Cutoff.compact_embedding_two_maps

Uniform decay of two families after composition with a compact embedding.

[PDEControl.NS.CompactEmbedding](PDEControl/NS/CompactEmbedding.lean#L49) · theorem

```lean
@PDEControl.NS.Cutoff.compact_embedding_two_maps : ∀ {ι : Type u_1} {X : Type u_2} {H : Type u_3} {F : Type u_4}
  {G : Type u_5} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup H]
  [inst_3 : NormedSpace ℝ H] [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace ℝ F] [inst_6 : NormedAddCommGroup G]
  [inst_7 : NormedSpace ℝ G] (l : Filter ι) (j : X →L[ℝ] H) (A : ι → H →L[ℝ] F) (B : ι → H →L[ℝ] G) (D : Set H)
  (MA MB : ℝ),
  0 ≤ MA →
    0 ≤ MB →
      Dense D →
        IsCompact (closure (⇑j '' Metric.closedBall 0 1)) →
          (∀ᶠ (i : ι) in l, ∀ (x : H), ‖(A i) x‖ ≤ MA * ‖x‖) →
            (∀ᶠ (i : ι) in l, ∀ (x : H), ‖(B i) x‖ ≤ MB * ‖x‖) →
              (∀ x ∈ D, Filter.Tendsto (fun i => (A i) x) l (nhds 0)) →
                (∀ x ∈ D, Filter.Tendsto (fun i => (B i) x) l (nhds 0)) →
                  ∀ (η : ℝ), 0 < η → ∀ᶠ (i : ι) in l, ∀ (c : X), ‖(A i) (j c)‖ + ‖(B i) (j c)‖ ≤ η * ‖c‖
```

## PDEControl.NS.Cutoff.compactcut_explicit_modulus

Explicit two-operator error modulus after an embedding.

[PDEControl.NS.CompactEmbedding](PDEControl/NS/CompactEmbedding.lean#L213) · theorem

```lean
@PDEControl.NS.Cutoff.compactcut_explicit_modulus : ∀ {X : Type u_1} {H : Type u_2} {F : Type u_3} {G : Type u_4}
  [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : NormedAddCommGroup H] [inst_3 : NormedSpace ℝ H]
  [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace ℝ F] [inst_6 : NormedAddCommGroup G] [inst_7 : NormedSpace ℝ G]
  (j : X →L[ℝ] H) (A : H →L[ℝ] F) (B : H →L[ℝ] G) (c : X), ‖A (j c)‖ + ‖B (j c)‖ ≤ (‖A ∘SL j‖ + ‖B ∘SL j‖) * ‖c‖
```

## PDEControl.NS.Cutoff.finiteCut

Finite spectral projection

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L75) · def

```lean
@PDEControl.NS.Cutoff.finiteCut : {κ : Type u_1} →
  {H : Type u_2} →
    {V : Type u_3} →
      [inst : NormedAddCommGroup H] →
        [inst_1 : InnerProductSpace ℝ H] →
          [inst_2 : NormedAddCommGroup V] →
            [inst_3 : InnerProductSpace ℝ V] → HilbertBasis κ ℝ H → (κ → V) → Finset κ → H →L[ℝ] V
```

## PDEControl.NS.Cutoff.finiteCut_apply

Evaluate the finite projection

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L83) · theorem

```lean
@PDEControl.NS.Cutoff.finiteCut_apply : ∀ {κ : Type u_1} {H : Type u_2} {V : Type u_3} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [inst_2 : NormedAddCommGroup V] [inst_3 : InnerProductSpace ℝ V]
  (b : HilbertBasis κ ℝ H) (v : κ → V) (s : Finset κ) (x : H),
  (PDEControl.NS.Cutoff.finiteCut b v s) x = ∑ k ∈ s, Inner.inner ℝ (b k) x • v k
```

## PDEControl.NS.Cutoff.finiteCut_coeff

Basis coefficient of a cutoff

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L94) · theorem

```lean
@PDEControl.NS.Cutoff.finiteCut_coeff : ∀ {κ : Type u_1} {H : Type u_2} [inst : DecidableEq κ]
  [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] (b : HilbertBasis κ ℝ H) (s : Finset κ) (x : H)
  (k : κ),
  Inner.inner ℝ (b k) ((PDEControl.NS.Cutoff.finiteCut b (fun j => b j) s) x) =
    if k ∈ s then Inner.inner ℝ (b k) x else 0
```

## PDEControl.NS.Cutoff.finiteCut_high_norm_sq

Squared norm of the complementary projection

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L137) · theorem

```lean
@PDEControl.NS.Cutoff.finiteCut_high_norm_sq : ∀ {κ : Type u_1} {H : Type u_2} [inst : DecidableEq κ]
  [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] (b : HilbertBasis κ ℝ H) (s : Finset κ) (x : H),
  ‖x - (PDEControl.NS.Cutoff.finiteCut b (fun k => b k) s) x‖ ^ 2 =
    ∑' (k : κ), if k ∈ s then 0 else PDEControl.NS.Cutoff.spectralEnergy b x k
```

## PDEControl.NS.Cutoff.finiteCut_high_weight_formula

High frequency energy formula

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L195) · theorem

```lean
@PDEControl.NS.Cutoff.finiteCut_high_weight_formula : ∀ {κ : Type u_1} {H : Type u_2} [DecidableEq κ]
  [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] (b : HilbertBasis κ ℝ H) (eig : κ → ℝ) (s : Finset κ)
  (ε : ℝ),
  (∀ (k : κ), k ∈ s ↔ ε ^ 2 * eig k ≤ 1) →
    ∀ (x : H),
      ‖x - (PDEControl.NS.Cutoff.finiteCut b (fun k => b k) s) x‖ ^ 2 =
        ∑' (k : κ), PDEControl.NS.Cutoff.highWeight ε (eig k) * PDEControl.NS.Cutoff.spectralEnergy b x k
```

## PDEControl.NS.Cutoff.finiteCut_low_weight_formula

Weighted low frequency energy formula

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L213) · theorem

```lean
@PDEControl.NS.Cutoff.finiteCut_low_weight_formula : ∀ {κ : Type u_1} {H : Type u_2} {V : Type u_3}
  [inst : DecidableEq κ] [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H]
  [inst_3 : NormedAddCommGroup V] [inst_4 : InnerProductSpace ℝ V] (b : HilbertBasis κ ℝ H) (v : κ → V) (eig : κ → ℝ)
  (s : Finset κ) (ε : ℝ),
  0 ≤ ε →
    (∀ (k : κ), k ∈ s ↔ ε ^ 2 * eig k ≤ 1) →
      (∀ (k j : κ), Inner.inner ℝ (v k) (v j) = if k = j then eig k else 0) →
        ∀ (x : H),
          ‖ε • (PDEControl.NS.Cutoff.finiteCut b v s) x‖ ^ 2 =
            ∑' (k : κ), PDEControl.NS.Cutoff.lowWeight ε (eig k) * PDEControl.NS.Cutoff.spectralEnergy b x k
```

## PDEControl.NS.Cutoff.highCut

Complementary projection

[PDEControl.NS.SpectralOperators](PDEControl/NS/SpectralOperators.lean#L37) · def

```lean
@PDEControl.NS.Cutoff.highCut : {κ : Type u_1} →
  {H : Type u_2} →
    [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → HilbertBasis κ ℝ H → Finset κ → H →L[ℝ] H
```

## PDEControl.NS.Cutoff.highCut_contraction

High frequency contraction

[PDEControl.NS.SpectralOperators](PDEControl/NS/SpectralOperators.lean#L83) · theorem

```lean
@PDEControl.NS.Cutoff.highCut_contraction : ∀ {κ : Type u_1} {H : Type u_2} [DecidableEq κ]
  [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] (b : HilbertBasis κ ℝ H) (eig : κ → ℝ) (s : Finset κ)
  (ε : ℝ), (∀ (k : κ), k ∈ s ↔ ε ^ 2 * eig k ≤ 1) → ∀ (x : H), ‖(PDEControl.NS.Cutoff.highCut b s) x‖ ≤ ‖x‖
```

## PDEControl.NS.Cutoff.highCut_norm_sq

Squared norm of the high frequency part

[PDEControl.NS.SpectralOperators](PDEControl/NS/SpectralOperators.lean#L52) · theorem

```lean
@PDEControl.NS.Cutoff.highCut_norm_sq : ∀ {κ : Type u_1} {H : Type u_2} [DecidableEq κ] [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (b : HilbertBasis κ ℝ H) (eig : κ → ℝ) (s : Finset κ) (ε : ℝ),
  (∀ (k : κ), k ∈ s ↔ ε ^ 2 * eig k ≤ 1) →
    ∀ (x : H),
      ‖(PDEControl.NS.Cutoff.highCut b s) x‖ ^ 2 =
        ∑' (k : κ), PDEControl.NS.Cutoff.highWeight ε (eig k) * PDEControl.NS.Cutoff.spectralEnergy b x k
```

## PDEControl.NS.Cutoff.highCut_strong_zero

Strong convergence of the high frequency tail

[PDEControl.NS.SpectralOperators](PDEControl/NS/SpectralOperators.lean#L166) · theorem

```lean
@PDEControl.NS.Cutoff.highCut_strong_zero : ∀ {ι : Type u_1} {κ : Type u_2} {H : Type u_3} [DecidableEq κ]
  [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H] (l : Filter ι) (b : HilbertBasis κ ℝ H) (eig : κ → ℝ)
  (ε : ι → ℝ) (s : ι → Finset κ),
  Filter.Tendsto ε l (nhds 0) →
    (∀ (i : ι) (k : κ), k ∈ s i ↔ ε i ^ 2 * eig k ≤ 1) →
      ∀ (x : H), Filter.Tendsto (fun i => (PDEControl.NS.Cutoff.highCut b (s i)) x) l (nhds 0)
```

## PDEControl.NS.Cutoff.highWeight

High frequency indicator

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L31) · def

```lean
@PDEControl.NS.Cutoff.highWeight : ℝ → ℝ → ℝ
```

## PDEControl.NS.Cutoff.highWeight_bounds

High frequency weight lies in the unit interval

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L37) · theorem

```lean
@PDEControl.NS.Cutoff.highWeight_bounds : ∀ (ε eig : ℝ),
  0 ≤ PDEControl.NS.Cutoff.highWeight ε eig ∧ PDEControl.NS.Cutoff.highWeight ε eig ≤ 1
```

## PDEControl.NS.Cutoff.highWeight_tendsto_zero

High frequency cutoff vanishes pointwise

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L50) · theorem

```lean
@PDEControl.NS.Cutoff.highWeight_tendsto_zero : ∀ {ι : Type u_1} (l : Filter ι) (ε : ι → ℝ),
  Filter.Tendsto ε l (nhds 0) →
    ∀ (eig : ℝ), Filter.Tendsto (fun i => PDEControl.NS.Cutoff.highWeight (ε i) eig) l (nhds 0)
```

## PDEControl.NS.Cutoff.infinite_high_energy_zero

High frequency energy vanishes

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L165) · theorem

```lean
@PDEControl.NS.Cutoff.infinite_high_energy_zero : ∀ {ι : Type u_1} {κ : Type u_2} (l : Filter ι) (ε : ι → ℝ)
  (eig a : κ → ℝ),
  Filter.Tendsto ε l (nhds 0) →
    Summable a →
      (∀ (k : κ), 0 ≤ a k) →
        Filter.Tendsto (fun i => ∑' (k : κ), PDEControl.NS.Cutoff.highWeight (ε i) (eig k) * a k) l (nhds 0)
```

## PDEControl.NS.Cutoff.infinite_low_energy_zero

Weighted low frequency energy vanishes

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L185) · theorem

```lean
@PDEControl.NS.Cutoff.infinite_low_energy_zero : ∀ {ι : Type u_1} {κ : Type u_2} (l : Filter ι) (ε : ι → ℝ)
  (eig a : κ → ℝ),
  Filter.Tendsto ε l (nhds 0) →
    (∀ (k : κ), 0 ≤ eig k) →
      Summable a →
        (∀ (k : κ), 0 ≤ a k) →
          Filter.Tendsto (fun i => ∑' (k : κ), PDEControl.NS.Cutoff.lowWeight (ε i) (eig k) * a k) l (nhds 0)
```

## PDEControl.NS.Cutoff.lowCut_unweighted_bound

Unscaled low frequency estimate

[PDEControl.NS.SpectralOperators](PDEControl/NS/SpectralOperators.lean#L139) · theorem

```lean
@PDEControl.NS.Cutoff.lowCut_unweighted_bound : ∀ {κ : Type u_1} {H : Type u_2} {V : Type u_3} [inst : DecidableEq κ]
  [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] [inst_3 : NormedAddCommGroup V]
  [inst_4 : InnerProductSpace ℝ V] (b : HilbertBasis κ ℝ H) (v : κ → V) (eig : κ → ℝ) (s : Finset κ) (ε : ℝ),
  0 < ε →
    (∀ (k : κ), 0 ≤ eig k) →
      (∀ (k : κ), k ∈ s ↔ ε ^ 2 * eig k ≤ 1) →
        (∀ (k j : κ), Inner.inner ℝ (v k) (v j) = if k = j then eig k else 0) →
          ∀ (x : H), ‖(PDEControl.NS.Cutoff.finiteCut b v s) x‖ ≤ ‖x‖ / ε
```

## PDEControl.NS.Cutoff.lowWeight

Scaled low frequency weight

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L34) · def

```lean
@PDEControl.NS.Cutoff.lowWeight : ℝ → ℝ → ℝ
```

## PDEControl.NS.Cutoff.lowWeight_bounds

Bounds for the low frequency weight

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L42) · theorem

```lean
@PDEControl.NS.Cutoff.lowWeight_bounds : ∀ (ε eig : ℝ),
  0 ≤ eig → 0 ≤ PDEControl.NS.Cutoff.lowWeight ε eig ∧ PDEControl.NS.Cutoff.lowWeight ε eig ≤ 1
```

## PDEControl.NS.Cutoff.lowWeight_tendsto_zero

Low frequency weight vanishes pointwise

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L73) · theorem

```lean
@PDEControl.NS.Cutoff.lowWeight_tendsto_zero : ∀ {ι : Type u_1} (l : Filter ι) (ε : ι → ℝ),
  Filter.Tendsto ε l (nhds 0) →
    ∀ (eig : ℝ), Filter.Tendsto (fun i => PDEControl.NS.Cutoff.lowWeight (ε i) eig) l (nhds 0)
```

## PDEControl.NS.Cutoff.real_le_of_sq_le

Compare nonnegative quantities through squares

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L208) · theorem

```lean
@PDEControl.NS.Cutoff.real_le_of_sq_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b
```

## PDEControl.NS.Cutoff.spectralEnergy

Squared basis coefficient

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L37) · def

```lean
@PDEControl.NS.Cutoff.spectralEnergy : {κ : Type u_1} →
  {H : Type u_2} → [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → HilbertBasis κ ℝ H → H → κ → ℝ
```

## PDEControl.NS.Cutoff.spectralEnergy_hasSum

Parseval identity as a series

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L45) · theorem

```lean
@PDEControl.NS.Cutoff.spectralEnergy_hasSum : ∀ {κ : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (b : HilbertBasis κ ℝ H) (x : H),
  HasSum (PDEControl.NS.Cutoff.spectralEnergy b x) (‖x‖ ^ 2)
```

## PDEControl.NS.Cutoff.spectralEnergy_summable

Summability of spectral energy

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L62) · theorem

```lean
@PDEControl.NS.Cutoff.spectralEnergy_summable : ∀ {κ : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (b : HilbertBasis κ ℝ H) (x : H), Summable (PDEControl.NS.Cutoff.spectralEnergy b x)
```

## PDEControl.NS.Cutoff.spectralEnergy_tsum

Total spectral energy

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L69) · theorem

```lean
@PDEControl.NS.Cutoff.spectralEnergy_tsum : ∀ {κ : Type u_1} {H : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (b : HilbertBasis κ ℝ H) (x : H),
  ∑' (k : κ), PDEControl.NS.Cutoff.spectralEnergy b x k = ‖x‖ ^ 2
```

## PDEControl.NS.Cutoff.strong_zero_of_dense

Strong convergence on the entire space from a dense subset.

[PDEControl.NS.UniformCompact](PDEControl/NS/UniformCompact.lean#L162) · theorem

```lean
@PDEControl.NS.Cutoff.strong_zero_of_dense : ∀ {ι : Type u_1} {E : Type u_2} {F : Type u_3}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F]
  (l : Filter ι) (T : ι → E →L[ℝ] F) (D : Set E) (M : ℝ),
  0 ≤ M →
    Dense D →
      (∀ᶠ (i : ι) in l, ‖T i‖ ≤ M) →
        (∀ x ∈ D, Filter.Tendsto (fun i => (T i) x) l (nhds 0)) →
          ∀ (x : E), Filter.Tendsto (fun i => (T i) x) l (nhds 0)
```

## PDEControl.NS.Cutoff.tendsto_zero_of_norm_sq_zero

Norm convergence from squared norms

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L222) · theorem

```lean
@PDEControl.NS.Cutoff.tendsto_zero_of_norm_sq_zero : ∀ {ι : Type u_1} {E : Type u_2} [inst : NormedAddCommGroup E]
  (l : Filter ι) (f : ι → E), Filter.Tendsto (fun i => ‖f i‖ ^ 2) l (nhds 0) → Filter.Tendsto f l (nhds 0)
```

## PDEControl.NS.Cutoff.uniform_zero_on_compact_of_dense

Uniform convergence on a compact set from dense convergence and a common pointwise bound.

[PDEControl.NS.UniformCompact](PDEControl/NS/UniformCompact.lean#L41) · theorem

```lean
@PDEControl.NS.Cutoff.uniform_zero_on_compact_of_dense : ∀ {ι : Type u_1} {E : Type u_2} {F : Type u_3}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F]
  (l : Filter ι) (T : ι → E →L[ℝ] F) (D K : Set E) (M : ℝ),
  0 ≤ M →
    Dense D →
      IsCompact K →
        (∀ᶠ (i : ι) in l, ∀ (x : E), ‖(T i) x‖ ≤ M * ‖x‖) →
          (∀ x ∈ D, Filter.Tendsto (fun i => (T i) x) l (nhds 0)) →
            ∀ (η : ℝ), 0 < η → ∀ᶠ (i : ι) in l, ∀ x ∈ K, ‖(T i) x‖ < η
```

## PDEControl.NS.Cutoff.uniform_zero_on_compact_of_opNorm

Uniform convergence on compact sets under a uniform operator norm bound.

[PDEControl.NS.UniformCompact](PDEControl/NS/UniformCompact.lean#L140) · theorem

```lean
@PDEControl.NS.Cutoff.uniform_zero_on_compact_of_opNorm : ∀ {ι : Type u_1} {E : Type u_2} {F : Type u_3}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F]
  (l : Filter ι) (T : ι → E →L[ℝ] F) (D K : Set E) (M : ℝ),
  0 ≤ M →
    Dense D →
      IsCompact K →
        (∀ᶠ (i : ι) in l, ‖T i‖ ≤ M) →
          (∀ x ∈ D, Filter.Tendsto (fun i => (T i) x) l (nhds 0)) →
            ∀ (η : ℝ), 0 < η → ∀ᶠ (i : ι) in l, ∀ x ∈ K, ‖(T i) x‖ < η
```

## PDEControl.NS.Cutoff.weightedLowCut

Weighted low frequency operator

[PDEControl.NS.SpectralOperators](PDEControl/NS/SpectralOperators.lean#L44) · def

```lean
@PDEControl.NS.Cutoff.weightedLowCut : {κ : Type u_1} →
  {H : Type u_2} →
    {V : Type u_3} →
      [inst : NormedAddCommGroup H] →
        [inst_1 : InnerProductSpace ℝ H] →
          [inst_2 : NormedAddCommGroup V] →
            [inst_3 : InnerProductSpace ℝ V] → HilbertBasis κ ℝ H → (κ → V) → Finset κ → ℝ → H →L[ℝ] V
```

## PDEControl.NS.Cutoff.weightedLowCut_contraction

Weighted low frequency contraction

[PDEControl.NS.SpectralOperators](PDEControl/NS/SpectralOperators.lean#L108) · theorem

```lean
@PDEControl.NS.Cutoff.weightedLowCut_contraction : ∀ {κ : Type u_1} {H : Type u_2} {V : Type u_3} [inst : DecidableEq κ]
  [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] [inst_3 : NormedAddCommGroup V]
  [inst_4 : InnerProductSpace ℝ V] (b : HilbertBasis κ ℝ H) (v : κ → V) (eig : κ → ℝ) (s : Finset κ) (ε : ℝ),
  0 ≤ ε →
    (∀ (k : κ), 0 ≤ eig k) →
      (∀ (k : κ), k ∈ s ↔ ε ^ 2 * eig k ≤ 1) →
        (∀ (k j : κ), Inner.inner ℝ (v k) (v j) = if k = j then eig k else 0) →
          ∀ (x : H), ‖(PDEControl.NS.Cutoff.weightedLowCut b v s ε) x‖ ≤ ‖x‖
```

## PDEControl.NS.Cutoff.weightedLowCut_norm_sq

Weighted low frequency energy identity

[PDEControl.NS.SpectralOperators](PDEControl/NS/SpectralOperators.lean#L65) · theorem

```lean
@PDEControl.NS.Cutoff.weightedLowCut_norm_sq : ∀ {κ : Type u_1} {H : Type u_2} {V : Type u_3} [inst : DecidableEq κ]
  [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] [inst_3 : NormedAddCommGroup V]
  [inst_4 : InnerProductSpace ℝ V] (b : HilbertBasis κ ℝ H) (v : κ → V) (eig : κ → ℝ) (s : Finset κ) (ε : ℝ),
  0 ≤ ε →
    (∀ (k : κ), k ∈ s ↔ ε ^ 2 * eig k ≤ 1) →
      (∀ (k j : κ), Inner.inner ℝ (v k) (v j) = if k = j then eig k else 0) →
        ∀ (x : H),
          ‖(PDEControl.NS.Cutoff.weightedLowCut b v s ε) x‖ ^ 2 =
            ∑' (k : κ), PDEControl.NS.Cutoff.lowWeight ε (eig k) * PDEControl.NS.Cutoff.spectralEnergy b x k
```

## PDEControl.NS.Cutoff.weightedLowCut_strong_zero

Strong convergence of the weighted low frequency part

[PDEControl.NS.SpectralOperators](PDEControl/NS/SpectralOperators.lean#L195) · theorem

```lean
@PDEControl.NS.Cutoff.weightedLowCut_strong_zero : ∀ {ι : Type u_1} {κ : Type u_2} {H : Type u_3} {V : Type u_4}
  [inst : DecidableEq κ] [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H]
  [inst_3 : NormedAddCommGroup V] [inst_4 : InnerProductSpace ℝ V] (l : Filter ι) (b : HilbertBasis κ ℝ H) (v : κ → V)
  (eig : κ → ℝ) (ε : ι → ℝ) (s : ι → Finset κ),
  (∀ (i : ι), 0 ≤ ε i) →
    Filter.Tendsto ε l (nhds 0) →
      (∀ (k : κ), 0 ≤ eig k) →
        (∀ (i : ι) (k : κ), k ∈ s i ↔ ε i ^ 2 * eig k ≤ 1) →
          (∀ (k j : κ), Inner.inner ℝ (v k) (v j) = if k = j then eig k else 0) →
            ∀ (x : H), Filter.Tendsto (fun i => (PDEControl.NS.Cutoff.weightedLowCut b v (s i) (ε i)) x) l (nhds 0)
```

## PDEControl.NS.Cutoff.weighted_energy_summable

Summability with bounded weights

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L94) · theorem

```lean
@PDEControl.NS.Cutoff.weighted_energy_summable : ∀ {κ : Type u_1} (a m : κ → ℝ),
  Summable a → (∀ (k : κ), 0 ≤ a k) → (∀ (k : κ), 0 ≤ m k) → (∀ (k : κ), m k ≤ 1) → Summable fun k => m k * a k
```

## PDEControl.NS.Cutoff.weighted_energy_tsum_le

Weighted series comparison

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L111) · theorem

```lean
@PDEControl.NS.Cutoff.weighted_energy_tsum_le : ∀ {κ : Type u_1} (a m : κ → ℝ),
  Summable a →
    (∀ (k : κ), 0 ≤ a k) → (∀ (k : κ), 0 ≤ m k) → (∀ (k : κ), m k ≤ 1) → ∑' (k : κ), m k * a k ≤ ∑' (k : κ), a k
```

## PDEControl.NS.Cutoff.weighted_energy_tsum_zero

Dominated convergence of weighted series

[PDEControl.NS.WeightedSeries](PDEControl/NS/WeightedSeries.lean#L128) · theorem

```lean
@PDEControl.NS.Cutoff.weighted_energy_tsum_zero : ∀ {ι : Type u_1} {κ : Type u_2} (l : Filter ι) (a : κ → ℝ)
  (m : ι → κ → ℝ),
  Summable a →
    (∀ (k : κ), 0 ≤ a k) →
      (∀ (i : ι) (k : κ), 0 ≤ m i k) →
        (∀ (i : ι) (k : κ), m i k ≤ 1) →
          (∀ (k : κ), Filter.Tendsto (fun i => m i k) l (nhds 0)) →
            Filter.Tendsto (fun i => ∑' (k : κ), m i k * a k) l (nhds 0)
```

## PDEControl.NS.Cutoff.weighted_orthogonal_sum_norm_sq

Pythagoras for a weighted orthogonal sum

[PDEControl.NS.HilbertCut](PDEControl/NS/HilbertCut.lean#L158) · theorem

```lean
@PDEControl.NS.Cutoff.weighted_orthogonal_sum_norm_sq : ∀ {κ : Type u_1} {V : Type u_2} [inst : DecidableEq κ]
  [inst_1 : NormedAddCommGroup V] [inst_2 : InnerProductSpace ℝ V] (v : κ → V) (eig a : κ → ℝ) (s : Finset κ),
  (∀ (k j : κ), Inner.inner ℝ (v k) (v j) = if k = j then eig k else 0) →
    ‖∑ k ∈ s, a k • v k‖ ^ 2 = ∑ k ∈ s, eig k * a k ^ 2
```

## PDEControl.NS.D47_GronwallAC.d3_energy_gronwall

Gronwall bound with dissipation and forcing

[PDEControl.NS.D47_GronwallAC](PDEControl/NS/D47_GronwallAC.lean#L112) · theorem

```lean
@PDEControl.NS.D47_GronwallAC.d3_energy_gronwall : ∀ {a b : ℝ},
  a ≤ b →
    ∀ (E D k f : ℝ → ℝ),
      AbsolutelyContinuousOnInterval E a b →
        IntervalIntegrable D MeasureTheory.MeasureSpace.volume a b →
          IntervalIntegrable k MeasureTheory.MeasureSpace.volume a b →
            IntervalIntegrable f MeasureTheory.MeasureSpace.volume a b →
              (∀ᵐ (x : ℝ), x ∈ Set.Icc a b → 0 ≤ D x) →
                (∀ᵐ (x : ℝ), x ∈ Set.Icc a b → 0 ≤ k x) →
                  (∀ᵐ (x : ℝ), x ∈ Set.Icc a b → 0 ≤ f x) →
                    (∀ᵐ (x : ℝ), x ∈ Set.Icc a b → deriv E x + D x ≤ k x * E x + f x) →
                      E b + ∫ (x : ℝ) in a..b, D x ≤ Real.exp (∫ (x : ℝ) in a..b, k x) * (E a + ∫ (x : ℝ) in a..b, f x)
```

## PDEControl.NS.D47_GronwallAC.d3_gronwall_AC

Gronwall inequality for absolutely continuous functions

[PDEControl.NS.D47_GronwallAC](PDEControl/NS/D47_GronwallAC.lean#L31) · theorem

```lean
@PDEControl.NS.D47_GronwallAC.d3_gronwall_AC : ∀ {a b : ℝ},
  a ≤ b →
    ∀ (E k f : ℝ → ℝ),
      AbsolutelyContinuousOnInterval E a b →
        IntervalIntegrable k MeasureTheory.MeasureSpace.volume a b →
          IntervalIntegrable f MeasureTheory.MeasureSpace.volume a b →
            (∀ᵐ (x : ℝ), x ∈ Set.Icc a b → 0 ≤ k x) →
              (∀ᵐ (x : ℝ), x ∈ Set.Icc a b → 0 ≤ f x) →
                (∀ᵐ (x : ℝ), x ∈ Set.Icc a b → deriv E x ≤ k x * E x + f x) →
                  E b ≤ Real.exp (∫ (x : ℝ) in a..b, k x) * (E a + ∫ (x : ℝ) in a..b, f x)
```

## PDEControl.NS.D47_GronwallAC.d3_primitive_nonneg

Nonnegativity of a primitive

[PDEControl.NS.D47_GronwallAC](PDEControl/NS/D47_GronwallAC.lean#L18) · theorem

```lean
@PDEControl.NS.D47_GronwallAC.d3_primitive_nonneg : ∀ {a b : ℝ} (k : ℝ → ℝ),
  (∀ᵐ (x : ℝ), x ∈ Set.Icc a b → 0 ≤ k x) → ∀ {t : ℝ}, t ∈ Set.Icc a b → 0 ≤ ∫ (x : ℝ) in a..t, k x
```

## PDEControl.NS.DenseTests.c15_exists_dense_test_sequence

Choose a sequence dense in the closure of the test range

[PDEControl.NS.DenseTests](PDEControl/NS/DenseTests.lean#L17) · theorem

```lean
@PDEControl.NS.DenseTests.c15_exists_dense_test_sequence : ∀ {E : Type u_1} {ι : Type u_2} [inst : NormedAddCommGroup E]
  [NormedSpace ℝ E] [SecondCountableTopology E] [Nonempty ι] (X : ι → E),
  ∃ test, ∀ z ∈ closure (Set.range X), ∀ (ε : ℝ), 0 < ε → ∃ n, ‖z - X (test n)‖ < ε
```

## PDEControl.NS.Energy.d11Grid

Equally spaced grid, without any division by the number of cells.

[PDEControl.NS.Energy.D201_EqualGrid](PDEControl/NS/Energy/D201_EqualGrid.lean#L12) · def

```lean
@PDEControl.NS.Energy.d11Grid : ℝ → ℝ → ℕ → ℝ
```

## PDEControl.NS.Energy.d11WindowIntegral

The integral over a window, with the original half-open interval convention.

[PDEControl.NS.Energy.D200_WindowIntegral](PDEControl/NS/Energy/D200_WindowIntegral.lean#L14) · def

```lean
@PDEControl.NS.Energy.d11WindowIntegral : (ℝ → ℝ) → ℝ → ℝ → ℝ
```

## PDEControl.NS.Energy.d11WindowOscillation

The hypothesis comparing integrals of two windows of equal positive length.

[PDEControl.NS.Energy.D203_WindowOscillation](PDEControl/NS/Energy/D203_WindowOscillation.lean#L12) · def

```lean
@PDEControl.NS.Energy.d11WindowOscillation : (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop
```

## PDEControl.NS.Energy.d11_choose_equal_step

Given a prescribed positive neighborhood radius, produce a positive exact step (b-a)/n strictly smaller than that radius. The extra length bound is convenient for the endpoint windows.

[PDEControl.NS.Energy.D205_ArbitrarilyFineGrid](PDEControl/NS/Energy/D205_ArbitrarilyFineGrid.lean#L15) · theorem

```lean
@PDEControl.NS.Energy.d11_choose_equal_step : ∀ {a b δ : ℝ},
  a < b → 0 < δ → ∃ n h, 0 < n ∧ 0 < h ∧ h < δ ∧ h ≤ b - a ∧ ↑n * h = b - a
```

## PDEControl.NS.Energy.d11_energy_pointwise_bound

The requested statement, in the original Ioc-integral notation. The redundant sign assumptions are retained for the energy application.

[PDEControl.NS.Energy.D209_EnergyBound](PDEControl/NS/Energy/D209_EnergyBound.lean#L34) · theorem

```lean
@PDEControl.NS.Energy.d11_energy_pointwise_bound : ∀ (a b : ℝ) (E : ℝ → ℝ) (M : ℝ),
  a < b →
    0 ≤ M →
      MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        (∀ x ∈ Set.Icc a b, 0 ≤ E x) →
          LowerSemicontinuousOn E (Set.Icc a b) →
            ∫ (r : ℝ) in Set.Ioc a b, E r ≤ (b - a) * M →
              (∀ (s t h : ℝ),
                  0 < h →
                    a ≤ s →
                      s + h ≤ b →
                        a ≤ t →
                          t + h ≤ b →
                            |(∫ (r : ℝ) in Set.Ioc s (s + h), E r) - ∫ (r : ℝ) in Set.Ioc t (t + h), E r| ≤ h * M) →
                ∀ x ∈ Set.Icc a b, E x ≤ 2 * M
```

## PDEControl.NS.Energy.d11_energy_pointwise_bound_core

Core version. Nonnegativity of E and M is not needed for this implication. All window estimates used below are derived from the two integral hypotheses.

[PDEControl.NS.Energy.D209_EnergyBound](PDEControl/NS/Energy/D209_EnergyBound.lean#L16) · theorem

```lean
@PDEControl.NS.Energy.d11_energy_pointwise_bound_core : ∀ {a b M : ℝ} {E : ℝ → ℝ},
  a < b →
    MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
      LowerSemicontinuousOn E (Set.Icc a b) →
        ∫ (r : ℝ) in Set.Ioc a b, E r ≤ (b - a) * M →
          PDEControl.NS.Energy.d11WindowOscillation E a b M → ∀ x ∈ Set.Icc a b, E x ≤ 2 * M
```

## PDEControl.NS.Energy.d11_equal_window_bound

Sum the equal-window comparisons over the exact n-cell partition. The resulting upper bound holds for ANY admissible window of that length, not just the grid cells.

[PDEControl.NS.Energy.D204_WindowAverageBound](PDEControl/NS/Energy/D204_WindowAverageBound.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d11_equal_window_bound : ∀ {E : ℝ → ℝ} {a b M h s : ℝ} {n : ℕ},
  a ≤ b →
    0 < n →
      0 < h →
        ↑n * h = b - a →
          MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
            ∫ (r : ℝ) in Set.Ioc a b, E r ≤ (b - a) * M →
              PDEControl.NS.Energy.d11WindowOscillation E a b M →
                a ≤ s → s + h ≤ b → PDEControl.NS.Energy.d11WindowIntegral E s h ≤ h * (2 * M)
```

## PDEControl.NS.Energy.d11_grid_cell_bounds

Each cell of a finite exact partition lies inside the original interval.

[PDEControl.NS.Energy.D201_EqualGrid](PDEControl/NS/Energy/D201_EqualGrid.lean#L40) · theorem

```lean
@PDEControl.NS.Energy.d11_grid_cell_bounds : ∀ {a b h : ℝ} {k n : ℕ},
  0 ≤ h → ↑n * h = b - a → k < n → a ≤ PDEControl.NS.Energy.d11Grid a h k ∧ PDEControl.NS.Energy.d11Grid a h k + h ≤ b
```

## PDEControl.NS.Energy.d11_grid_last

Last grid point

[PDEControl.NS.Energy.D201_EqualGrid](PDEControl/NS/Energy/D201_EqualGrid.lean#L32) · theorem

```lean
@PDEControl.NS.Energy.d11_grid_last : ∀ {a b h : ℝ} {n : ℕ}, ↑n * h = b - a → PDEControl.NS.Energy.d11Grid a h n = b
```

## PDEControl.NS.Energy.d11_grid_monotone

Monotonicity of grid nodes

[PDEControl.NS.Energy.D201_EqualGrid](PDEControl/NS/Energy/D201_EqualGrid.lean#L25) · theorem

```lean
@PDEControl.NS.Energy.d11_grid_monotone : ∀ (a : ℝ) {h : ℝ}, 0 ≤ h → Monotone (PDEControl.NS.Energy.d11Grid a h)
```

## PDEControl.NS.Energy.d11_grid_succ

Successor formula for the grid

[PDEControl.NS.Energy.D201_EqualGrid](PDEControl/NS/Energy/D201_EqualGrid.lean#L20) · theorem

```lean
@PDEControl.NS.Energy.d11_grid_succ : ∀ (a h : ℝ) (k : ℕ),
  PDEControl.NS.Energy.d11Grid a h (k + 1) = PDEControl.NS.Energy.d11Grid a h k + h
```

## PDEControl.NS.Energy.d11_grid_zero

Equally spaced grid, without any division by the number of cells.

[PDEControl.NS.Energy.D201_EqualGrid](PDEControl/NS/Energy/D201_EqualGrid.lean#L16) · theorem

```lean
@PDEControl.NS.Energy.d11_grid_zero : ∀ (a h : ℝ), PDEControl.NS.Energy.d11Grid a h 0 = a
```

## PDEControl.NS.Energy.d11_integrableOn_subinterval

Restrict integrability to an arbitrary subinterval of the original interval.

[PDEControl.NS.Energy.D200_WindowIntegral](PDEControl/NS/Energy/D200_WindowIntegral.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d11_integrableOn_subinterval : ∀ {E : ℝ → ℝ} {a b s t : ℝ},
  MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    a ≤ s → t ≤ b → MeasureTheory.IntegrableOn E (Set.Ioc s t) MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.Energy.d11_intervalIntegrable_subinterval

Restrict interval integrability

[PDEControl.NS.Energy.D200_WindowIntegral](PDEControl/NS/Energy/D200_WindowIntegral.lean#L25) · theorem

```lean
@PDEControl.NS.Energy.d11_intervalIntegrable_subinterval : ∀ {E : ℝ → ℝ} {a b s t : ℝ},
  MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    a ≤ s → s ≤ t → t ≤ b → IntervalIntegrable E MeasureTheory.MeasureSpace.volume s t
```

## PDEControl.NS.Energy.d11_lsc_local_lower

Relative lower semicontinuity yields a uniform strict lower bound on a small relative neighborhood, even at endpoints of a closed interval.

[PDEControl.NS.Energy.D207_LowerSemicontinuousLocal](PDEControl/NS/Energy/D207_LowerSemicontinuousLocal.lean#L17) · theorem

```lean
@PDEControl.NS.Energy.d11_lsc_local_lower : ∀ {E : ℝ → ℝ} {a b x c : ℝ},
  LowerSemicontinuousOn E (Set.Icc a b) →
    x ∈ Set.Icc a b → c < E x → ∃ δ, 0 < δ ∧ ∀ y ∈ Set.Icc a b, y ∈ Metric.ball x δ → c < E y
```

## PDEControl.NS.Energy.d11_pointwise_le_of_small_windows

An arbitrarily fine family of uniform window upper bounds, together with relative lower semicontinuity, controls every point, including endpoints. This lemma is a pure real-analysis bridge, not a pointwise assumption.

[PDEControl.NS.Energy.D208_PointwiseFromWindows](PDEControl/NS/Energy/D208_PointwiseFromWindows.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d11_pointwise_le_of_small_windows : ∀ {E : ℝ → ℝ} {a b K : ℝ},
  MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    LowerSemicontinuousOn E (Set.Icc a b) →
      (∀ (δ : ℝ),
          0 < δ →
            ∃ h,
              0 < h ∧
                h < δ ∧
                  h ≤ b - a ∧ ∀ (s : ℝ), a ≤ s → s + h ≤ b → PDEControl.NS.Energy.d11WindowIntegral E s h ≤ h * K) →
        ∀ x ∈ Set.Icc a b, E x ≤ K
```

## PDEControl.NS.Energy.d11_sum_grid_integrals

Exact sum of integrals over all n adjacent cells. Every cell's interval integrability follows from the given L¹ input.

[PDEControl.NS.Energy.D202_GridIntegralSum](PDEControl/NS/Energy/D202_GridIntegralSum.lean#L16) · theorem

```lean
@PDEControl.NS.Energy.d11_sum_grid_integrals : ∀ {E : ℝ → ℝ} {a b h : ℝ} {n : ℕ},
  a ≤ b →
    0 ≤ h →
      ↑n * h = b - a →
        MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
          ∑ k ∈ Finset.range n, PDEControl.NS.Energy.d11WindowIntegral E (PDEControl.NS.Energy.d11Grid a h k) h =
            ∫ (r : ℝ) in Set.Ioc a b, E r
```

## PDEControl.NS.Energy.d11_window_eq_intervalIntegral

For nonnegative window length the oriented and half-open integrals agree.

[PDEControl.NS.Energy.D200_WindowIntegral](PDEControl/NS/Energy/D200_WindowIntegral.lean#L34) · theorem

```lean
@PDEControl.NS.Energy.d11_window_eq_intervalIntegral : ∀ (E : ℝ → ℝ) (s h : ℝ),
  0 ≤ h → PDEControl.NS.Energy.d11WindowIntegral E s h = ∫ (r : ℝ) in s..s + h, E r
```

## PDEControl.NS.Energy.d11_window_integral_lower

Integrate a pointwise constant lower bound. In particular, this does not invoke any default value of a nonintegrable Bochner integral.

[PDEControl.NS.Energy.D200_WindowIntegral](PDEControl/NS/Energy/D200_WindowIntegral.lean#L42) · theorem

```lean
@PDEControl.NS.Energy.d11_window_integral_lower : ∀ {E : ℝ → ℝ} {a b s h c : ℝ},
  MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    0 ≤ h →
      a ≤ s → s + h ≤ b → (∀ r ∈ Set.Icc s (s + h), c ≤ E r) → h * c ≤ PDEControl.NS.Energy.d11WindowIntegral E s h
```

## PDEControl.NS.Energy.d11_window_lower_from_comparison

The first window minus h*M is a lower bound for the second window.

[PDEControl.NS.Energy.D203_WindowOscillation](PDEControl/NS/Energy/D203_WindowOscillation.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d11_window_lower_from_comparison : ∀ {E : ℝ → ℝ} {a b M s t h : ℝ},
  PDEControl.NS.Energy.d11WindowOscillation E a b M →
    0 < h →
      a ≤ s →
        s + h ≤ b →
          a ≤ t →
            t + h ≤ b →
              PDEControl.NS.Energy.d11WindowIntegral E s h - h * M ≤ PDEControl.NS.Energy.d11WindowIntegral E t h
```

## PDEControl.NS.Energy.d11_window_near_point

A full window of length h can always be placed in [a,b] around x. This construction includes x=a and x=b without an interior assumption.

[PDEControl.NS.Energy.D206_EndpointWindow](PDEControl/NS/Energy/D206_EndpointWindow.lean#L16) · theorem

```lean
@PDEControl.NS.Energy.d11_window_near_point : ∀ {a b x h δ : ℝ},
  x ∈ Set.Icc a b →
    0 < h →
      h ≤ b - a →
        h < δ →
          ∃ s,
            a ≤ s ∧ s + h ≤ b ∧ x ∈ Set.Icc s (s + h) ∧ ∀ y ∈ Set.Icc s (s + h), y ∈ Set.Icc a b ∧ y ∈ Metric.ball x δ
```

## PDEControl.NS.Energy.d12Primitive

Primitive of a scalar function

[PDEControl.NS.Energy.D225_Primitive](PDEControl/NS/Energy/D225_Primitive.lean#L16) · def

```lean
@PDEControl.NS.Energy.d12Primitive : ℝ → (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.NS.Energy.d12_ae_good_pair

Both endpoints of a sliding interval are good a.e. No measurability assumption on P is needed. The global implication is transported by translation invariance of the Lebesgue a.e. filter.

[PDEControl.NS.Energy.D222_AETranslate](PDEControl/NS/Energy/D222_AETranslate.lean#L19) · theorem

```lean
@PDEControl.NS.Energy.d12_ae_good_pair : ∀ {a b s t h : ℝ} {P : ℝ → Prop},
  (∀ᵐ (r : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P r) →
    a ≤ s → t + h ≤ b → 0 ≤ h → ∀ᵐ (r : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc s t), P r ∧ P (r + h)
```

## PDEControl.NS.Energy.d12_ae_point_estimate

Use the original two-time estimate at the actual two translated good times. All local integral bounds are derived from the stated integrability.

[PDEControl.NS.Energy.D227_AEPointEstimate](PDEControl/NS/Energy/D227_AEPointEstimate.lean#L20) · theorem

```lean
@PDEControl.NS.Energy.d12_ae_point_estimate : ∀ {a b s t h : ℝ} {E F G : ℝ → ℝ} {P : ℝ → Prop},
  MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    MeasureTheory.IntegrableOn (fun r => G r ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
      (∀ᵐ (r : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P r) →
        (∀ (x y : ℝ), P x → P y → a ≤ x → x ≤ y → y ≤ b → |E y - E x| ≤ (F x + F y) * ∫ (z : ℝ) in Set.Ioc x y, G z) →
          a ≤ s →
            t + h ≤ b →
              0 ≤ h →
                ∀ᵐ (r : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc s t),
                  |E (r + h) - E r| ≤
                    h * (F r ^ 2 + F (r + h) ^ 2) +
                      (PDEControl.NS.Energy.d12Primitive a (fun z => G z ^ 2) (r + h) -
                        PDEControl.NS.Energy.d12Primitive a (fun z => G z ^ 2) r)
```

## PDEControl.NS.Energy.d12_integral_nonneg

Nonnegativity of the integral

[PDEControl.NS.Energy.D220_IntervalRestriction](PDEControl/NS/Energy/D220_IntervalRestriction.lean#L25) · theorem

```lean
@PDEControl.NS.Energy.d12_integral_nonneg : ∀ {s t : ℝ} {f : ℝ → ℝ},
  s ≤ t → (∀ (r : ℝ), 0 ≤ f r) → 0 ≤ ∫ (r : ℝ) in s..t, f r
```

## PDEControl.NS.Energy.d12_integral_subinterval_le

Monotonicity under interval inclusion for a nonnegative integrand.

[PDEControl.NS.Energy.D220_IntervalRestriction](PDEControl/NS/Energy/D220_IntervalRestriction.lean#L32) · theorem

```lean
@PDEControl.NS.Energy.d12_integral_subinterval_le : ∀ {a b s t : ℝ} {f : ℝ → ℝ},
  MeasureTheory.IntegrableOn f (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    (∀ (r : ℝ), 0 ≤ f r) → a ≤ s → s ≤ t → t ≤ b → ∫ (r : ℝ) in s..t, f r ≤ ∫ (r : ℝ) in a..b, f r
```

## PDEControl.NS.Energy.d12_integral_translate

Lebesgue change of variables, with no smoothness requirement on f.

[PDEControl.NS.Energy.D221_Translate](PDEControl/NS/Energy/D221_Translate.lean#L24) · theorem

```lean
@PDEControl.NS.Energy.d12_integral_translate : ∀ (f : ℝ → ℝ) (s t h : ℝ),
  ∫ (r : ℝ) in s..t, f (r + h) = ∫ (r : ℝ) in s + h..t + h, f r
```

## PDEControl.NS.Energy.d12_integrated_amplitude

Integrated amplitude estimate in oriented-integral notation. The hypotheses are exactly the local integrability and two-time estimate; no sliding-window inequality is assumed.

[PDEControl.NS.Energy.D229_IntegrateDifference](PDEControl/NS/Energy/D229_IntegrateDifference.lean#L22) · theorem

```lean
@PDEControl.NS.Energy.d12_integrated_amplitude : ∀ {a b s t h : ℝ} {E F G : ℝ → ℝ} {P : ℝ → Prop},
  MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    MeasureTheory.IntegrableOn (fun r => F r ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
      MeasureTheory.IntegrableOn (fun r => G r ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
          (∀ᵐ (r : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P r) →
            (∀ (x y : ℝ),
                P x → P y → a ≤ x → x ≤ y → y ≤ b → |E y - E x| ≤ (F x + F y) * ∫ (z : ℝ) in Set.Ioc x y, G z) →
              a ≤ s →
                s ≤ t →
                  t + h ≤ b →
                    0 ≤ h →
                      |(∫ (r : ℝ) in t..t + h, E r) - ∫ (r : ℝ) in s..s + h, E r| ≤
                        h * ∫ (r : ℝ) in s..t + h, 2 * F r ^ 2 + G r ^ 2
```

## PDEControl.NS.Energy.d12_interval_integrable_sub

Restrict a genuine integrable function on `(a,b]` to an ordered interval.

[PDEControl.NS.Energy.D220_IntervalRestriction](PDEControl/NS/Energy/D220_IntervalRestriction.lean#L17) · theorem

```lean
@PDEControl.NS.Energy.d12_interval_integrable_sub : ∀ {a b s t : ℝ} {f : ℝ → ℝ},
  MeasureTheory.IntegrableOn f (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    a ≤ s → s ≤ t → t ≤ b → IntervalIntegrable f MeasureTheory.MeasureSpace.volume s t
```

## PDEControl.NS.Energy.d12_primitive_increment

Primitive increment, including degenerate intervals.

[PDEControl.NS.Energy.D225_Primitive](PDEControl/NS/Energy/D225_Primitive.lean#L20) · theorem

```lean
@PDEControl.NS.Energy.d12_primitive_increment : ∀ {a b x y : ℝ} {q : ℝ → ℝ},
  MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    a ≤ x →
      x ≤ y →
        y ≤ b →
          PDEControl.NS.Energy.d12Primitive a q y - PDEControl.NS.Energy.d12Primitive a q x = ∫ (r : ℝ) in x..y, q r
```

## PDEControl.NS.Energy.d12_primitive_integrable

Actual integrability of the primitive; this follows from monotonicity on the compact interval, and does not require a primitive to be postulated.

[PDEControl.NS.Energy.D225_Primitive](PDEControl/NS/Energy/D225_Primitive.lean#L44) · theorem

```lean
@PDEControl.NS.Energy.d12_primitive_integrable : ∀ {a b : ℝ} {q : ℝ → ℝ},
  a ≤ b →
    MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
      (∀ (r : ℝ), 0 ≤ q r) →
        MeasureTheory.IntegrableOn (PDEControl.NS.Energy.d12Primitive a q) (Set.Ioc a b)
          MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.Energy.d12_primitive_monotone

The primitive is monotone on the closed time interval.

[PDEControl.NS.Energy.D225_Primitive](PDEControl/NS/Energy/D225_Primitive.lean#L32) · theorem

```lean
@PDEControl.NS.Energy.d12_primitive_monotone : ∀ {a b : ℝ} {q : ℝ → ℝ},
  MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    (∀ (r : ℝ), 0 ≤ q r) → MonotoneOn (PDEControl.NS.Energy.d12Primitive a q) (Set.Icc a b)
```

## PDEControl.NS.Energy.d12_sliding_primitive_bound

The integrated sliding increment of a nonnegative primitive is at most h times its total increment over (s,t+h]. This proof uses the window identity, not an unproved Fubini or differentiation step.

[PDEControl.NS.Energy.D226_SlidingPrimitive](PDEControl/NS/Energy/D226_SlidingPrimitive.lean#L21) · theorem

```lean
@PDEControl.NS.Energy.d12_sliding_primitive_bound : ∀ {a b s t h : ℝ} {q : ℝ → ℝ},
  MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    (∀ (r : ℝ), 0 ≤ q r) →
      a ≤ s →
        s ≤ t →
          t + h ≤ b →
            0 ≤ h →
              ∫ (r : ℝ) in s..t,
                  PDEControl.NS.Energy.d12Primitive a q (r + h) - PDEControl.NS.Energy.d12Primitive a q r ≤
                h * ∫ (r : ℝ) in s..t + h, q r
```

## PDEControl.NS.Energy.d12_translate_integrable

Translation preserves interval integrability on the translated interval. The statement concerns arbitrary representatives, not only measurable ones.

[PDEControl.NS.Energy.D221_Translate](PDEControl/NS/Energy/D221_Translate.lean#L17) · theorem

```lean
@PDEControl.NS.Energy.d12_translate_integrable : ∀ {s t h : ℝ} {f : ℝ → ℝ},
  IntervalIntegrable f MeasureTheory.MeasureSpace.volume (s + h) (t + h) →
    IntervalIntegrable (fun r => f (r + h)) MeasureTheory.MeasureSpace.volume s t
```

## PDEControl.NS.Energy.d12_translate_integrable_local

Local integrability after translation

[PDEControl.NS.Energy.D221_Translate](PDEControl/NS/Energy/D221_Translate.lean#L29) · theorem

```lean
@PDEControl.NS.Energy.d12_translate_integrable_local : ∀ {a b s t h : ℝ} {f : ℝ → ℝ},
  MeasureTheory.IntegrableOn f (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    a ≤ s → s ≤ t → t + h ≤ b → 0 ≤ h → IntervalIntegrable (fun r => f (r + h)) MeasureTheory.MeasureSpace.volume s t
```

## PDEControl.NS.Energy.d12_two_square_windows

The original and shifted F² windows are both included in (s,t+h]. The two integrals need not be over disjoint sets.

[PDEControl.NS.Energy.D228_SquareWindows](PDEControl/NS/Energy/D228_SquareWindows.lean#L19) · theorem

```lean
@PDEControl.NS.Energy.d12_two_square_windows : ∀ {a b s t h : ℝ} {F : ℝ → ℝ},
  MeasureTheory.IntegrableOn (fun r => F r ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    a ≤ s →
      s ≤ t →
        t + h ≤ b → 0 ≤ h → ∫ (r : ℝ) in s..t, h * (F r ^ 2 + F (r + h) ^ 2) ≤ h * (2 * ∫ (r : ℝ) in s..t + h, F r ^ 2)
```

## PDEControl.NS.Energy.d12_uniform_window_amplitude

A useful directly D11-compatible consequence: all equally long windows in (a,b] have oscillation at most h times the total squared-energy budget. The window starts can be given in either order.

[PDEControl.NS.Energy.D231_UniformAmplitude](PDEControl/NS/Energy/D231_UniformAmplitude.lean#L19) · theorem

```lean
@PDEControl.NS.Energy.d12_uniform_window_amplitude : ∀ {a b : ℝ} {E F G : ℝ → ℝ} {P : ℝ → Prop},
  MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    MeasureTheory.IntegrableOn (fun r => F r ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
      MeasureTheory.IntegrableOn (fun r => G r ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
          (∀ᵐ (r : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P r) →
            (∀ (x y : ℝ),
                P x → P y → a ≤ x → x ≤ y → y ≤ b → |E y - E x| ≤ (F x + F y) * ∫ (z : ℝ) in Set.Ioc x y, G z) →
              ∀ {M : ℝ},
                ∫ (r : ℝ) in Set.Ioc a b, 2 * F r ^ 2 + G r ^ 2 ≤ M →
                  ∀ (s t h : ℝ),
                    0 < h →
                      a ≤ s →
                        s + h ≤ b →
                          a ≤ t →
                            t + h ≤ b →
                              |(∫ (r : ℝ) in Set.Ioc s (s + h), E r) - ∫ (r : ℝ) in Set.Ioc t (t + h), E r| ≤ h * M
```

## PDEControl.NS.Energy.d12_window_difference

The difference of the two equal-length windows. This remains valid when the windows overlap, and when s=t.

[PDEControl.NS.Energy.D223_WindowIdentity](PDEControl/NS/Energy/D223_WindowIdentity.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d12_window_difference : ∀ {a b s t h : ℝ} {f : ℝ → ℝ},
  MeasureTheory.IntegrableOn f (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    a ≤ s →
      s ≤ t →
        t + h ≤ b →
          0 ≤ h → (∫ (r : ℝ) in t..t + h, f r) - ∫ (r : ℝ) in s..s + h, f r = ∫ (r : ℝ) in s..t, f (r + h) - f r
```

## PDEControl.NS.Energy.d12_young_two

Pointwise Young. The slightly wasteful coefficient 1 in front of g² avoids any division by a norm.

[PDEControl.NS.Energy.D224_YoungWindow](PDEControl/NS/Energy/D224_YoungWindow.lean#L19) · theorem

```lean
@PDEControl.NS.Energy.d12_young_two : ∀ (A B g : ℝ), (A + B) * g ≤ A ^ 2 + B ^ 2 + g ^ 2
```

## PDEControl.NS.Energy.d12_young_window

Integrate the pointwise Young inequality on a real window.

[PDEControl.NS.Energy.D224_YoungWindow](PDEControl/NS/Energy/D224_YoungWindow.lean#L24) · theorem

```lean
@PDEControl.NS.Energy.d12_young_window : ∀ {r h : ℝ} (A B : ℝ) {G : ℝ → ℝ},
  0 ≤ h →
    IntervalIntegrable G MeasureTheory.MeasureSpace.volume r (r + h) →
      IntervalIntegrable (fun z => G z ^ 2) MeasureTheory.MeasureSpace.volume r (r + h) →
        (A + B) * ∫ (z : ℝ) in r..r + h, G z ≤ h * (A ^ 2 + B ^ 2) + ∫ (z : ℝ) in r..r + h, G z ^ 2
```

## PDEControl.NS.Energy.d13DistanceSq

Squared distance to a reference state

[PDEControl.NS.Energy.D245_WeakTest](PDEControl/NS/Energy/D245_WeakTest.lean#L26) · def

```lean
@PDEControl.NS.Energy.d13DistanceSq : {H : Type u_1} → [NormedAddCommGroup H] → (ℝ → H) → H → ℝ → ℝ
```

## PDEControl.NS.Energy.d13TestEstimate

Test estimate for increments against the trajectory

[PDEControl.NS.Energy.D245_WeakTest](PDEControl/NS/Energy/D245_WeakTest.lean#L18) · def

```lean
@PDEControl.NS.Energy.d13TestEstimate : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [InnerProductSpace ℝ H] → ℝ → ℝ → (ℝ → H) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → Prop) → Prop
```

## PDEControl.NS.Energy.d13WeakContinuousOn

Weak continuity on a time interval

[PDEControl.NS.Energy.D245_WeakTest](PDEControl/NS/Energy/D245_WeakTest.lean#L14) · def

```lean
@PDEControl.NS.Energy.d13WeakContinuousOn : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [InnerProductSpace ℝ H] → (ℝ → H) → Set ℝ → Prop
```

## PDEControl.NS.Energy.d13_Ioc_ae_mem_Icc

Almost every point lies in the closed interval

[PDEControl.NS.Energy.D248_IntervalMeasure](PDEControl/NS/Energy/D248_IntervalMeasure.lean#L26) · theorem

```lean
@PDEControl.NS.Energy.d13_Ioc_ae_mem_Icc : ∀ (a b : ℝ),
  ∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), x ∈ Set.Icc a b
```

## PDEControl.NS.Energy.d13_Ioc_const_integrable

Integrability of constants on a half-open interval

[PDEControl.NS.Energy.D248_IntervalMeasure](PDEControl/NS/Energy/D248_IntervalMeasure.lean#L17) · theorem

```lean
@PDEControl.NS.Energy.d13_Ioc_const_integrable : ∀ {a b : ℝ},
  a ≤ b → ∀ (c : ℝ), MeasureTheory.IntegrableOn (fun x => c) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.Energy.d13_Ioc_const_integral

Integral of a constant over a half-open interval

[PDEControl.NS.Energy.D248_IntervalMeasure](PDEControl/NS/Energy/D248_IntervalMeasure.lean#L21) · theorem

```lean
@PDEControl.NS.Energy.d13_Ioc_const_integral : ∀ {a b : ℝ}, a ≤ b → ∀ (c : ℝ), ∫ (x : ℝ) in Set.Ioc a b, c = (b - a) * c
```

## PDEControl.NS.Energy.d13_Ioc_integral_mono

Genuine monotonicity of the set integral for a nonnegative integrand.

[PDEControl.NS.Energy.D248_IntervalMeasure](PDEControl/NS/Energy/D248_IntervalMeasure.lean#L41) · theorem

```lean
@PDEControl.NS.Energy.d13_Ioc_integral_mono : ∀ {a b s t : ℝ} {g : ℝ → ℝ},
  MeasureTheory.IntegrableOn g (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    (∀ (x : ℝ), 0 ≤ g x) → a ≤ s → t ≤ b → ∫ (x : ℝ) in Set.Ioc s t, g x ≤ ∫ (x : ℝ) in Set.Ioc a b, g x
```

## PDEControl.NS.Energy.d13_Ioc_not_ae_false

A nondegenerate interval has positive measure

[PDEControl.NS.Energy.D248_IntervalMeasure](PDEControl/NS/Energy/D248_IntervalMeasure.lean#L31) · theorem

```lean
@PDEControl.NS.Energy.d13_Ioc_not_ae_false : ∀ {a b : ℝ},
  a < b → ¬∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), False
```

## PDEControl.NS.Energy.d13_affine_support

Affine supporting functional for the square of the Hilbert norm.

[PDEControl.NS.Energy.D246_HilbertAlgebra](PDEControl/NS/Energy/D246_HilbertAlgebra.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d13_affine_support : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (x y : H), 2 * Inner.inner ℝ x y - ‖x‖ ^ 2 ≤ ‖y‖ ^ 2
```

## PDEControl.NS.Energy.d13_affine_support_eq

Equality at the supporting point

[PDEControl.NS.Energy.D246_HilbertAlgebra](PDEControl/NS/Energy/D246_HilbertAlgebra.lean#L24) · theorem

```lean
@PDEControl.NS.Energy.d13_affine_support_eq : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (x : H), 2 * Inner.inner ℝ x x - ‖x‖ ^ 2 = ‖x‖ ^ 2
```

## PDEControl.NS.Energy.d13_anchored_amplitude

D11 + D12 applied to the actual energy z ↦ ‖u z - u r‖². The anchor is any good time whose square lies below the mean square.

[PDEControl.NS.Energy.D254_AnchoredAmplitude](PDEControl/NS/Energy/D254_AnchoredAmplitude.lean#L21) · theorem

```lean
@PDEControl.NS.Energy.d13_anchored_amplitude : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {a b M : ℝ},
  a < b →
    ∀ (u : ℝ → H),
      PDEControl.NS.Energy.d13WeakContinuousOn u (Set.Icc a b) →
        (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
          ∀ (F G : ℝ → ℝ) (P : ℝ → Prop),
            MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
              MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                  MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                    (∀ (x : ℝ), 0 ≤ F x) →
                      (∀ (x : ℝ), 0 ≤ G x) →
                        (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                          PDEControl.NS.Energy.d13TestEstimate a b u F G P →
                            ∀ {r : ℝ},
                              r ∈ Set.Icc a b →
                                P r →
                                  (b - a) * F r ^ 2 ≤ ∫ (x : ℝ) in Set.Ioc a b, F x ^ 2 →
                                    ∀ z ∈ Set.Icc a b,
                                      PDEControl.NS.Energy.d13DistanceSq u (u r) z ≤
                                        16 * ∫ (x : ℝ) in Set.Ioc a b, F x ^ 2 + G x ^ 2
```

## PDEControl.NS.Energy.d13_distanceSq_good_time

The mean estimate starts with a pointwise estimate at good times.

[PDEControl.NS.Energy.D251_TestToDistance](PDEControl/NS/Energy/D251_TestToDistance.lean#L41) · theorem

```lean
@PDEControl.NS.Energy.d13_distanceSq_good_time : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {a b : ℝ} {u : ℝ → H} {F G : ℝ → ℝ} {P : ℝ → Prop},
  MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    (∀ (x : ℝ), 0 ≤ F x) →
      (∀ (x : ℝ), 0 ≤ G x) →
        PDEControl.NS.Energy.d13TestEstimate a b u F G P →
          ∀ {r z : ℝ},
            r ∈ Set.Icc a b →
              z ∈ Set.Icc a b →
                P r → P z → PDEControl.NS.Energy.d13DistanceSq u (u r) z ≤ (F z + F r) * ∫ (x : ℝ) in Set.Ioc a b, G x
```

## PDEControl.NS.Energy.d13_distanceSq_integrable

Integrability of squared distance

[PDEControl.NS.Energy.D249_EnergyIntegrable](PDEControl/NS/Energy/D249_EnergyIntegrable.lean#L57) · theorem

```lean
@PDEControl.NS.Energy.d13_distanceSq_integrable : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {a b M : ℝ},
  a ≤ b →
    ∀ {u : ℝ → H},
      PDEControl.NS.Energy.d13WeakContinuousOn u (Set.Icc a b) →
        (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
          ∀ (w : H),
            MeasureTheory.IntegrableOn (PDEControl.NS.Energy.d13DistanceSq u w) (Set.Ioc a b)
              MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.Energy.d13_distanceSq_lsc

Weak continuity, without separability of H, implies relative lower semicontinuity of the squared distance to every fixed vector.

[PDEControl.NS.Energy.D247_LowerSemicontinuity](PDEControl/NS/Energy/D247_LowerSemicontinuity.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d13_distanceSq_lsc : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {u : ℝ → H} {S : Set ℝ},
  PDEControl.NS.Energy.d13WeakContinuousOn u S →
    ∀ (w : H), LowerSemicontinuousOn (PDEControl.NS.Energy.d13DistanceSq u w) S
```

## PDEControl.NS.Energy.d13_distanceSq_mean_bound

Mean bound for squared distances

[PDEControl.NS.Energy.D252_MeanBound](PDEControl/NS/Energy/D252_MeanBound.lean#L66) · theorem

```lean
@PDEControl.NS.Energy.d13_distanceSq_mean_bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {a b : ℝ},
  a < b →
    ∀ {u : ℝ → H} {F G : ℝ → ℝ} {P : ℝ → Prop},
      MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
          MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
            (∀ (x : ℝ), 0 ≤ F x) →
              (∀ (x : ℝ), 0 ≤ G x) →
                (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                  PDEControl.NS.Energy.d13TestEstimate a b u F G P →
                    ∀ {r : ℝ},
                      r ∈ Set.Icc a b →
                        P r →
                          MeasureTheory.IntegrableOn (PDEControl.NS.Energy.d13DistanceSq u (u r)) (Set.Ioc a b)
                              MeasureTheory.MeasureSpace.volume →
                            (b - a) * F r ^ 2 ≤ ∫ (x : ℝ) in Set.Ioc a b, F x ^ 2 →
                              ∫ (z : ℝ) in Set.Ioc a b, PDEControl.NS.Energy.d13DistanceSq u (u r) z ≤
                                (b - a) * ((2 * ∫ (x : ℝ) in Set.Ioc a b, F x ^ 2) + ∫ (x : ℝ) in Set.Ioc a b, G x ^ 2)
```

## PDEControl.NS.Energy.d13_distanceSq_oscillation

Squared-distance oscillation in exactly the form required by D12. All three test vectors are actual values of u.

[PDEControl.NS.Energy.D251_TestToDistance](PDEControl/NS/Energy/D251_TestToDistance.lean#L69) · theorem

```lean
@PDEControl.NS.Energy.d13_distanceSq_oscillation : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {a b : ℝ} {u : ℝ → H} {F G : ℝ → ℝ} {P : ℝ → Prop},
  PDEControl.NS.Energy.d13TestEstimate a b u F G P →
    ∀ {r : ℝ},
      r ∈ Set.Icc a b →
        P r →
          ∀ (s t : ℝ),
            P s →
              P t →
                a ≤ s →
                  s ≤ t →
                    t ≤ b →
                      |PDEControl.NS.Energy.d13DistanceSq u (u r) t - PDEControl.NS.Energy.d13DistanceSq u (u r) s| ≤
                        (F s + F r + (F t + F r)) * ∫ (x : ℝ) in Set.Ioc s t, G x
```

## PDEControl.NS.Energy.d13_distanceSq_pair_bound

Bound a pairing by squared distances

[PDEControl.NS.Energy.D246_HilbertAlgebra](PDEControl/NS/Energy/D246_HilbertAlgebra.lean#L40) · theorem

```lean
@PDEControl.NS.Energy.d13_distanceSq_pair_bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] (x y w : H),
  ‖x - y‖ ^ 2 ≤ 2 * ‖x - w‖ ^ 2 + 2 * ‖y - w‖ ^ 2
```

## PDEControl.NS.Energy.d13_distanceSq_sub

Test-vector expansion of the difference of two squared distances.

[PDEControl.NS.Energy.D246_HilbertAlgebra](PDEControl/NS/Energy/D246_HilbertAlgebra.lean#L30) · theorem

```lean
@PDEControl.NS.Energy.d13_distanceSq_sub : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (x y w : H),
  ‖x - w‖ ^ 2 - ‖y - w‖ ^ 2 = Inner.inner ℝ x (x - y) + Inner.inner ℝ y (x - y) - 2 * Inner.inner ℝ w (x - y)
```

## PDEControl.NS.Energy.d13_exists_good_time

A good representative of a time function can be selected at or below its exact mean square. The zero-integral case needs no division by A: equality in the integral monotonicity theorem handles it.

[PDEControl.NS.Energy.D250_GoodTime](PDEControl/NS/Energy/D250_GoodTime.lean#L19) · theorem

```lean
@PDEControl.NS.Energy.d13_exists_good_time : ∀ {a b : ℝ},
  a < b →
    ∀ {F : ℝ → ℝ} {P : ℝ → Prop},
      MeasureTheory.IntegrableOn (fun z => F z ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        (∀ᵐ (z : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P z) →
          ∃ r ∈ Set.Ioc a b, P r ∧ (b - a) * F r ^ 2 ≤ ∫ (z : ℝ) in Set.Ioc a b, F z ^ 2
```

## PDEControl.NS.Energy.d13_hilbert_amplitude

Direct interface with the hypotheses and constant requested in D13.

[PDEControl.NS.Energy.D255_Amplitude](PDEControl/NS/Energy/D255_Amplitude.lean#L46) · theorem

```lean
@PDEControl.NS.Energy.d13_hilbert_amplitude : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {a b M : ℝ},
  a < b →
    ∀ (u : ℝ → H),
      (∀ (L : H →L[ℝ] ℝ), ContinuousOn (fun t => L (u t)) (Set.Icc a b)) →
        (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
          ∀ (F G : ℝ → ℝ) (P : ℝ → Prop),
            MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
              MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                  MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                    (∀ (x : ℝ), 0 ≤ F x) →
                      (∀ (x : ℝ), 0 ≤ G x) →
                        (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                          (∀ (r s t : ℝ),
                              r ∈ Set.Icc a b →
                                s ∈ Set.Icc a b →
                                  t ∈ Set.Icc a b →
                                    P r →
                                      s ≤ t → |Inner.inner ℝ (u r) (u t - u s)| ≤ F r * ∫ (x : ℝ) in Set.Ioc s t, G x) →
                            ∀ s ∈ Set.Icc a b,
                              ∀ t ∈ Set.Icc a b, ‖u t - u s‖ ^ 2 ≤ 500 * ∫ (x : ℝ) in Set.Ioc a b, F x ^ 2 + G x ^ 2
```

## PDEControl.NS.Energy.d13_hilbert_amplitude_64

Abstract Hilbert-valued amplitude estimate, constant 64. The norm bound M is used solely to establish scalar integrability; no dependence on M remains in the estimate.

[PDEControl.NS.Energy.D255_Amplitude](PDEControl/NS/Energy/D255_Amplitude.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d13_hilbert_amplitude_64 : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {a b M : ℝ},
  a < b →
    ∀ (u : ℝ → H),
      PDEControl.NS.Energy.d13WeakContinuousOn u (Set.Icc a b) →
        (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
          ∀ (F G : ℝ → ℝ) (P : ℝ → Prop),
            MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
              MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                  MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                    (∀ (x : ℝ), 0 ≤ F x) →
                      (∀ (x : ℝ), 0 ≤ G x) →
                        (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                          PDEControl.NS.Energy.d13TestEstimate a b u F G P →
                            ∀ s ∈ Set.Icc a b,
                              ∀ t ∈ Set.Icc a b, ‖u t - u s‖ ^ 2 ≤ 64 * ∫ (x : ℝ) in Set.Ioc a b, F x ^ 2 + G x ^ 2
```

## PDEControl.NS.Energy.d13_integrate_mean_bound

Integrate the pointwise Young bound with a fixed anchor c. The factors (b-a) come from the actual integral of constants.

[PDEControl.NS.Energy.D252_MeanBound](PDEControl/NS/Energy/D252_MeanBound.lean#L37) · theorem

```lean
@PDEControl.NS.Energy.d13_integrate_mean_bound : ∀ {a b c : ℝ},
  a ≤ b →
    ∀ {E F G : ℝ → ℝ},
      MeasureTheory.IntegrableOn E (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
          (∀ᵐ (z : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b),
              E z ≤ (b - a) * (F z ^ 2 + c ^ 2) + ∫ (x : ℝ) in Set.Ioc a b, G x ^ 2) →
            ∫ (z : ℝ) in Set.Ioc a b, E z ≤
              (b - a) * ((∫ (x : ℝ) in Set.Ioc a b, F x ^ 2) + (b - a) * c ^ 2 + ∫ (x : ℝ) in Set.Ioc a b, G x ^ 2)
```

## PDEControl.NS.Energy.d13_local_amplitude_64

The full-interval bound localizes to every nontrivial ordered subinterval, without changing the good-time predicate.

[PDEControl.NS.Energy.D256_LocalAmplitude](PDEControl/NS/Energy/D256_LocalAmplitude.lean#L16) · theorem

```lean
@PDEControl.NS.Energy.d13_local_amplitude_64 : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {a b M : ℝ} (u : ℝ → H),
  PDEControl.NS.Energy.d13WeakContinuousOn u (Set.Icc a b) →
    (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
      ∀ (F G : ℝ → ℝ) (P : ℝ → Prop),
        MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
          MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
            MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
              MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                (∀ (x : ℝ), 0 ≤ F x) →
                  (∀ (x : ℝ), 0 ≤ G x) →
                    (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                      PDEControl.NS.Energy.d13TestEstimate a b u F G P →
                        ∀ {s t : ℝ},
                          a ≤ s → s ≤ t → t ≤ b → ‖u t - u s‖ ^ 2 ≤ 64 * ∫ (x : ℝ) in Set.Ioc s t, F x ^ 2 + G x ^ 2
```

## PDEControl.NS.Energy.d13_lsc_aeStronglyMeasurable_Ioc

Almost everywhere strong measurability from lower semicontinuity

[PDEControl.NS.Energy.D249_EnergyIntegrable](PDEControl/NS/Energy/D249_EnergyIntegrable.lean#L46) · theorem

```lean
@PDEControl.NS.Energy.d13_lsc_aeStronglyMeasurable_Ioc : ∀ {a b : ℝ} {f : ℝ → ℝ},
  LowerSemicontinuousOn f (Set.Icc a b) →
    MeasureTheory.AEStronglyMeasurable f (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b))
```

## PDEControl.NS.Energy.d13_lsc_indicator_measurable

A relative LSC function on a measurable closed interval is measurable after extension by zero. No strong measurability of the original Hilbert-valued curve is used.

[PDEControl.NS.Energy.D249_EnergyIntegrable](PDEControl/NS/Energy/D249_EnergyIntegrable.lean#L19) · theorem

```lean
@PDEControl.NS.Energy.d13_lsc_indicator_measurable : ∀ {a b : ℝ} {f : ℝ → ℝ},
  LowerSemicontinuousOn f (Set.Icc a b) → Measurable ((Set.Icc a b).indicator f)
```

## PDEControl.NS.Energy.d13_shifted_budget_bound

Bound a shifted square budget

[PDEControl.NS.Energy.D253_ShiftedSquares](PDEControl/NS/Energy/D253_ShiftedSquares.lean#L33) · theorem

```lean
@PDEControl.NS.Energy.d13_shifted_budget_bound : ∀ {a b c : ℝ},
  a ≤ b →
    ∀ {F G : ℝ → ℝ},
      MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
          MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
            (b - a) * c ^ 2 ≤ ∫ (x : ℝ) in Set.Ioc a b, F x ^ 2 →
              ∫ (x : ℝ) in Set.Ioc a b, 2 * (F x + c) ^ 2 + G x ^ 2 ≤ 8 * ∫ (x : ℝ) in Set.Ioc a b, F x ^ 2 + G x ^ 2
```

## PDEControl.NS.Energy.d13_shifted_square_integrable

Integrability is established before applying any integral comparison.

[PDEControl.NS.Energy.D253_ShiftedSquares](PDEControl/NS/Energy/D253_ShiftedSquares.lean#L16) · theorem

```lean
@PDEControl.NS.Energy.d13_shifted_square_integrable : ∀ {a b c : ℝ},
  a ≤ b →
    ∀ {F : ℝ → ℝ},
      MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
          MeasureTheory.IntegrableOn (fun x => (F x + c) ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.Energy.d13_test_full_interval

Order the two times before estimating, then bound the shorter integral by the full interval integral. Only the TEST time must be good.

[PDEControl.NS.Energy.D251_TestToDistance](PDEControl/NS/Energy/D251_TestToDistance.lean#L21) · theorem

```lean
@PDEControl.NS.Energy.d13_test_full_interval : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {a b : ℝ} {u : ℝ → H} {F G : ℝ → ℝ} {P : ℝ → Prop},
  MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    (∀ (x : ℝ), 0 ≤ F x) →
      (∀ (x : ℝ), 0 ≤ G x) →
        PDEControl.NS.Energy.d13TestEstimate a b u F G P →
          ∀ {r s t : ℝ},
            r ∈ Set.Icc a b →
              s ∈ Set.Icc a b →
                t ∈ Set.Icc a b → P r → |Inner.inner ℝ (u r) (u t - u s)| ≤ F r * ∫ (x : ℝ) in Set.Ioc a b, G x
```

## PDEControl.NS.Energy.d13_test_inner_continuousOn

Continuity of a scalar pairing under weak continuity

[PDEControl.NS.Energy.D245_WeakTest](PDEControl/NS/Energy/D245_WeakTest.lean#L29) · theorem

```lean
@PDEControl.NS.Energy.d13_test_inner_continuousOn : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {u : ℝ → H} {S : Set ℝ},
  PDEControl.NS.Energy.d13WeakContinuousOn u S → ∀ (w : H), ContinuousOn (fun t => Inner.inner ℝ w (u t)) S
```

## PDEControl.NS.Energy.d13_young_Ioc

Apply D12's integrated Young inequality to the *whole* time interval.

[PDEControl.NS.Energy.D252_MeanBound](PDEControl/NS/Energy/D252_MeanBound.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d13_young_Ioc : ∀ {a b : ℝ},
  a ≤ b →
    ∀ (A B : ℝ) {G : ℝ → ℝ},
      MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
          (A + B) * ∫ (x : ℝ) in Set.Ioc a b, G x ≤ (b - a) * (A ^ 2 + B ^ 2) + ∫ (x : ℝ) in Set.Ioc a b, G x ^ 2
```

## PDEControl.NS.Energy.d14Primitive

The oriented primitive. Only integrability on the original interval is needed for its continuity on that interval.

[PDEControl.NS.Energy.D280_Primitive](PDEControl/NS/Energy/D280_Primitive.lean#L16) · def

```lean
@PDEControl.NS.Energy.d14Primitive : ℝ → (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.NS.Energy.d14_continuousOn_of_sq_dist_control

The epsilon-delta step, independent of integration and Hilbert spaces. The bound controls the square of the metric distance.

[PDEControl.NS.Energy.D283_MetricContinuity](PDEControl/NS/Energy/D283_MetricContinuity.lean#L15) · theorem

```lean
@PDEControl.NS.Energy.d14_continuousOn_of_sq_dist_control : ∀ {X : Type u_1} {Y : Type u_2} [inst : PseudoMetricSpace X]
  [inst_1 : PseudoMetricSpace Y] {S : Set X} {u : X → Y} {A : X → ℝ} {K : ℝ},
  0 < K → ContinuousOn A S → (∀ s ∈ S, ∀ t ∈ S, Dist.dist (u t) (u s) ^ 2 ≤ K * |A t - A s|) → ContinuousOn u S
```

## PDEControl.NS.Energy.d14_hilbert_primitive_control

The symmetric modulus is obtained by invoking the actual D13 theorem with its original hypotheses, including at either endpoint.

[PDEControl.NS.Energy.D284_D13PrimitiveControl](PDEControl/NS/Energy/D284_D13PrimitiveControl.lean#L17) · theorem

```lean
@PDEControl.NS.Energy.d14_hilbert_primitive_control : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {a b M : ℝ},
  a < b →
    ∀ (u : ℝ → H),
      PDEControl.NS.Energy.d13WeakContinuousOn u (Set.Icc a b) →
        (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
          ∀ (F G : ℝ → ℝ) (P : ℝ → Prop),
            MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
              MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                  MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                    (∀ (x : ℝ), 0 ≤ F x) →
                      (∀ (x : ℝ), 0 ≤ G x) →
                        (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                          PDEControl.NS.Energy.d13TestEstimate a b u F G P →
                            ∀ s ∈ Set.Icc a b,
                              ∀ t ∈ Set.Icc a b,
                                Dist.dist (u t) (u s) ^ 2 ≤
                                  64 *
                                    |PDEControl.NS.Energy.d14Primitive a (fun x => F x ^ 2 + G x ^ 2) t -
                                        PDEControl.NS.Energy.d14Primitive a (fun x => F x ^ 2 + G x ^ 2) s|
```

## PDEControl.NS.Energy.d14_hilbert_strong_continuousOn

Main D14 result: strong continuity on the entire closed interval. The assumptions are exactly those of D13. In particular no strong measurability, continuity, or norm continuity of u is assumed.

[PDEControl.NS.Energy.D285_StrongContinuity](PDEControl/NS/Energy/D285_StrongContinuity.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d14_hilbert_strong_continuousOn : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {a b M : ℝ},
  a < b →
    ∀ (u : ℝ → H),
      PDEControl.NS.Energy.d13WeakContinuousOn u (Set.Icc a b) →
        (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
          ∀ (F G : ℝ → ℝ) (P : ℝ → Prop),
            MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
              MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                  MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                    (∀ (x : ℝ), 0 ≤ F x) →
                      (∀ (x : ℝ), 0 ≤ G x) →
                        (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                          PDEControl.NS.Energy.d13TestEstimate a b u F G P → ContinuousOn u (Set.Icc a b)
```

## PDEControl.NS.Energy.d14_primitive_continuousOn

Continuity of the primitive

[PDEControl.NS.Energy.D280_Primitive](PDEControl/NS/Energy/D280_Primitive.lean#L19) · theorem

```lean
@PDEControl.NS.Energy.d14_primitive_continuousOn : ∀ {a b : ℝ} {q : ℝ → ℝ},
  a ≤ b →
    MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
      ContinuousOn (PDEControl.NS.Energy.d14Primitive a q) (Set.Icc a b)
```

## PDEControl.NS.Energy.d14_primitive_control_of_ordered

An ordered interval budget gives a symmetric scalar modulus, for any metric-valued curve. No continuity of that curve is assumed.

[PDEControl.NS.Energy.D282_UnorderedAmplitude](PDEControl/NS/Energy/D282_UnorderedAmplitude.lean#L16) · theorem

```lean
@PDEControl.NS.Energy.d14_primitive_control_of_ordered : ∀ {X : Type u_1} [inst : PseudoMetricSpace X] {a b K : ℝ}
  {u : ℝ → X} {q : ℝ → ℝ},
  0 ≤ K →
    MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
      (∀ (s t : ℝ), a ≤ s → s ≤ t → t ≤ b → Dist.dist (u t) (u s) ^ 2 ≤ K * ∫ (x : ℝ) in Set.Ioc s t, q x) →
        ∀ s ∈ Set.Icc a b,
          ∀ t ∈ Set.Icc a b,
            Dist.dist (u t) (u s) ^ 2 ≤
              K * |PDEControl.NS.Energy.d14Primitive a q t - PDEControl.NS.Energy.d14Primitive a q s|
```

## PDEControl.NS.Energy.d14_primitive_eq_setIntegral

Express a primitive as a set integral

[PDEControl.NS.Energy.D280_Primitive](PDEControl/NS/Energy/D280_Primitive.lean#L32) · theorem

```lean
@PDEControl.NS.Energy.d14_primitive_eq_setIntegral : ∀ {a t : ℝ} {q : ℝ → ℝ},
  a ≤ t → PDEControl.NS.Energy.d14Primitive a q t = ∫ (x : ℝ) in Set.Ioc a t, q x
```

## PDEControl.NS.Energy.d14_primitive_sub

The identity holds also when s=t, with no endpoint regularity of q.

[PDEControl.NS.Energy.D281_PrimitiveDifference](PDEControl/NS/Energy/D281_PrimitiveDifference.lean#L16) · theorem

```lean
@PDEControl.NS.Energy.d14_primitive_sub : ∀ {a b s t : ℝ} {q : ℝ → ℝ},
  MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    a ≤ s →
      s ≤ t →
        t ≤ b →
          PDEControl.NS.Energy.d14Primitive a q t - PDEControl.NS.Energy.d14Primitive a q s =
            ∫ (x : ℝ) in Set.Ioc s t, q x
```

## PDEControl.NS.Energy.d14_strong_continuousOn

Interface with the original weak-test hypotheses written explicitly.

[PDEControl.NS.Energy.D285_StrongContinuity](PDEControl/NS/Energy/D285_StrongContinuity.lean#L46) · theorem

```lean
@PDEControl.NS.Energy.d14_strong_continuousOn : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {a b M : ℝ},
  a < b →
    ∀ (u : ℝ → H),
      (∀ (L : H →L[ℝ] ℝ), ContinuousOn (fun t => L (u t)) (Set.Icc a b)) →
        (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
          ∀ (F G : ℝ → ℝ) (P : ℝ → Prop),
            MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
              MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                  MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                    (∀ (x : ℝ), 0 ≤ F x) →
                      (∀ (x : ℝ), 0 ≤ G x) →
                        (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                          (∀ (r s t : ℝ),
                              r ∈ Set.Icc a b →
                                s ∈ Set.Icc a b →
                                  t ∈ Set.Icc a b →
                                    P r →
                                      s ≤ t → |Inner.inner ℝ (u r) (u t - u s)| ≤ F r * ∫ (x : ℝ) in Set.Ioc s t, G x) →
                            ContinuousOn u (Set.Icc a b)
```

## PDEControl.NS.Energy.d19_ac_of_dist_domination

The actual mathlib absolute-continuity predicate is stable under domination of all two-point distances. The proof uses its finite, disjoint-interval epsilon-delta characterization.

[PDEControl.NS.Energy.D453_ACDomination](PDEControl/NS/Energy/D453_ACDomination.lean#L17) · theorem

```lean
@PDEControl.NS.Energy.d19_ac_of_dist_domination : ∀ {X : Type u_1} {Y : Type u_2} [inst : PseudoMetricSpace X]
  [inst_1 : PseudoMetricSpace Y] {a b : ℝ} {f : ℝ → X} {A : ℝ → Y},
  AbsolutelyContinuousOnInterval A a b →
    (∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b, Dist.dist (f s) (f t) ≤ Dist.dist (A s) (A t)) →
      AbsolutelyContinuousOnInterval f a b
```

## PDEControl.NS.Energy.d19_ac_of_integral_increments

Direct interface for an ordered integral increment bound. The function f itself need not be assumed continuous or measurable.

[PDEControl.NS.Energy.D454_PrimitiveAC](PDEControl/NS/Energy/D454_PrimitiveAC.lean#L46) · theorem

```lean
@PDEControl.NS.Energy.d19_ac_of_integral_increments : ∀ {X : Type u_1} [inst : PseudoMetricSpace X] {a b K : ℝ}
  {f : ℝ → X} {q : ℝ → ℝ},
  a ≤ b →
    0 ≤ K →
      MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        (∀ (x : ℝ), 0 ≤ q x) →
          (∀ (s t : ℝ), a ≤ s → s ≤ t → t ≤ b → Dist.dist (f t) (f s) ≤ K * ∫ (x : ℝ) in Set.Ioc s t, q x) →
            AbsolutelyContinuousOnInterval f a b
```

## PDEControl.NS.Energy.d19_ac_of_monotone_control

An ordered increment bound by a monotone absolutely continuous real primitive implies absolute continuity. Covers K=0 as well.

[PDEControl.NS.Energy.D453_ACDomination](PDEControl/NS/Energy/D453_ACDomination.lean#L38) · theorem

```lean
@PDEControl.NS.Energy.d19_ac_of_monotone_control : ∀ {X : Type u_1} [inst : PseudoMetricSpace X] {a b K : ℝ} {f : ℝ → X}
  {A : ℝ → ℝ},
  a ≤ b →
    0 ≤ K →
      AbsolutelyContinuousOnInterval A a b →
        MonotoneOn A (Set.Icc a b) →
          (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t → Dist.dist (f t) (f s) ≤ K * (A t - A s)) →
            AbsolutelyContinuousOnInterval f a b
```

## PDEControl.NS.Energy.d19_average_constant_le

Average a constant upper bound valid almost everywhere on a nondegenerate interval. Only the right-hand scalar function is required to be integrable; no measurable choice of test vector.

[PDEControl.NS.Energy.D452_Average](PDEControl/NS/Energy/D452_Average.lean#L17) · theorem

```lean
@PDEControl.NS.Energy.d19_average_constant_le : ∀ {s t c D : ℝ},
  s < t →
    ∀ {f : ℝ → ℝ},
      MeasureTheory.IntegrableOn f (Set.Ioc s t) MeasureTheory.MeasureSpace.volume →
        (∀ᵐ (r : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc s t), c ≤ (t - s) * f r + D) →
          c ≤ (∫ (r : ℝ) in Set.Ioc s t, f r) + D
```

## PDEControl.NS.Energy.d19_hilbert_energy_absolutelyContinuousOnInterval

Main result for the scalar energy of a weakly continuous Hilbert trajectory. The hypotheses are exactly those of d14_hilbert_primitive_control; no additional regularity of u.

[PDEControl.NS.Energy.D458_EnergyAC](PDEControl/NS/Energy/D458_EnergyAC.lean#L17) · theorem

```lean
@PDEControl.NS.Energy.d19_hilbert_energy_absolutelyContinuousOnInterval : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {a b M : ℝ},
  a < b →
    ∀ (u : ℝ → H),
      PDEControl.NS.Energy.d13WeakContinuousOn u (Set.Icc a b) →
        (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
          ∀ (F G : ℝ → ℝ) (P : ℝ → Prop),
            MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
              MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                  MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                    (∀ (x : ℝ), 0 ≤ F x) →
                      (∀ (x : ℝ), 0 ≤ G x) →
                        (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                          PDEControl.NS.Energy.d13TestEstimate a b u F G P →
                            AbsolutelyContinuousOnInterval (fun t => ‖u t‖ ^ 2) a b
```

## PDEControl.NS.Energy.d19_hilbert_energy_increment_65

The D284 assumptions yield a scalar norm-square increment estimate, stronger than the requested constant 130. For almost every r in Ioc s t, use u(r) as the test vector. Integrated Young bounds the pairing, while the two distances use disjoint pieces of the D14 primitive budget. Average over r.

[PDEControl.NS.Energy.D456_EnergyIncrement](PDEControl/NS/Energy/D456_EnergyIncrement.lean#L25) · theorem

```lean
@PDEControl.NS.Energy.d19_hilbert_energy_increment_65 : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] {a b M : ℝ},
  a < b →
    ∀ (u : ℝ → H),
      PDEControl.NS.Energy.d13WeakContinuousOn u (Set.Icc a b) →
        (∀ x ∈ Set.Icc a b, ‖u x‖ ≤ M) →
          ∀ (F G : ℝ → ℝ) (P : ℝ → Prop),
            MeasureTheory.IntegrableOn F (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
              MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                MeasureTheory.IntegrableOn (fun x => F x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                  MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
                    (∀ (x : ℝ), 0 ≤ F x) →
                      (∀ (x : ℝ), 0 ≤ G x) →
                        (∀ᵐ (x : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), P x) →
                          PDEControl.NS.Energy.d13TestEstimate a b u F G P →
                            ∀ (s t : ℝ),
                              a ≤ s →
                                s ≤ t →
                                  t ≤ b → |‖u t‖ ^ 2 - ‖u s‖ ^ 2| ≤ 65 * ∫ (x : ℝ) in Set.Ioc s t, F x ^ 2 + G x ^ 2
```

## PDEControl.NS.Energy.d19_primitive_absolutelyContinuous

The oriented primitive is absolutely continuous on the entire closed interval.

[PDEControl.NS.Energy.D454_PrimitiveAC](PDEControl/NS/Energy/D454_PrimitiveAC.lean#L19) · theorem

```lean
@PDEControl.NS.Energy.d19_primitive_absolutelyContinuous : ∀ {a b : ℝ} {q : ℝ → ℝ},
  a ≤ b →
    MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
      AbsolutelyContinuousOnInterval (PDEControl.NS.Energy.d14Primitive a q) a b
```

## PDEControl.NS.Energy.d19_primitive_monotoneOn

Nonnegative integrands give a monotone primitive.

[PDEControl.NS.Energy.D454_PrimitiveAC](PDEControl/NS/Energy/D454_PrimitiveAC.lean#L31) · theorem

```lean
@PDEControl.NS.Energy.d19_primitive_monotoneOn : ∀ {a b : ℝ} {q : ℝ → ℝ},
  MeasureTheory.IntegrableOn q (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
    (∀ (x : ℝ), 0 ≤ q x) → MonotoneOn (PDEControl.NS.Energy.d14Primitive a q) (Set.Icc a b)
```

## PDEControl.NS.Energy.d19_sq_norm_increment

Expand the increment of the square of the norm about a single arbitrary anchor. In the application the anchor is an actual u(r).

[PDEControl.NS.Energy.D450_EnergyAlgebra](PDEControl/NS/Energy/D450_EnergyAlgebra.lean#L18) · theorem

```lean
@PDEControl.NS.Energy.d19_sq_norm_increment : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (x y w : H),
  ‖x‖ ^ 2 - ‖y‖ ^ 2 = 2 * Inner.inner ℝ w (x - y) + (‖x - w‖ ^ 2 - ‖y - w‖ ^ 2)
```

## PDEControl.NS.Energy.d19_sq_norm_increment_bound

Absolute increment controlled by one pairing and two squared distances. No continuity or measurability is needed here.

[PDEControl.NS.Energy.D450_EnergyAlgebra](PDEControl/NS/Energy/D450_EnergyAlgebra.lean#L27) · theorem

```lean
@PDEControl.NS.Energy.d19_sq_norm_increment_bound : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (x y w : H),
  |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * |Inner.inner ℝ w (x - y)| + (‖x - w‖ ^ 2 + ‖y - w‖ ^ 2)
```

## PDEControl.NS.Energy.d19_twice_mul_integral_le

Integrated scalar Young inequality. Neither the constant c nor G needs to be nonnegative for this lemma.

[PDEControl.NS.Energy.D451_IntegralYoung](PDEControl/NS/Energy/D451_IntegralYoung.lean#L19) · theorem

```lean
@PDEControl.NS.Energy.d19_twice_mul_integral_le : ∀ {s t : ℝ},
  s ≤ t →
    ∀ (c : ℝ) {G : ℝ → ℝ},
      MeasureTheory.IntegrableOn G (Set.Ioc s t) MeasureTheory.MeasureSpace.volume →
        MeasureTheory.IntegrableOn (fun x => G x ^ 2) (Set.Ioc s t) MeasureTheory.MeasureSpace.volume →
          2 * c * ∫ (x : ℝ) in Set.Ioc s t, G x ≤ (t - s) * c ^ 2 + ∫ (x : ℝ) in Set.Ioc s t, G x ^ 2
```

## PDEControl.NS.Energy.d19_two_anchor_distances

An intermediate anchor splits the primitive budget exactly into two pieces. The estimate does not spend the full budget twice.

[PDEControl.NS.Energy.D455_AnchorBudget](PDEControl/NS/Energy/D455_AnchorBudget.lean#L17) · theorem

```lean
@PDEControl.NS.Energy.d19_two_anchor_distances : ∀ {X : Type u_1} [inst : PseudoMetricSpace X] {a b K : ℝ} {u : ℝ → X}
  {A : ℝ → ℝ},
  MonotoneOn A (Set.Icc a b) →
    (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, Dist.dist (u t) (u s) ^ 2 ≤ K * |A t - A s|) →
      ∀ {s r t : ℝ},
        s ∈ Set.Icc a b →
          r ∈ Set.Icc a b →
            t ∈ Set.Icc a b → s ≤ r → r ≤ t → Dist.dist (u t) (u r) ^ 2 + Dist.dist (u s) (u r) ^ 2 ≤ K * (A t - A s)
```

## PDEControl.NS.EnergyChain.ac_bilinear

Absolute continuity under bilinear maps

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L65) · theorem

```lean
@PDEControl.NS.EnergyChain.ac_bilinear : ∀ {E : Type u_1} {F : Type u_2} {G : Type u_3} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [inst_4 : NormedAddCommGroup G]
  [inst_5 : NormedSpace ℝ G] (L : E →L[ℝ] F →L[ℝ] G) {f : ℝ → E} {g : ℝ → F} {a b : ℝ},
  AbsolutelyContinuousOnInterval f a b →
    AbsolutelyContinuousOnInterval g a b → AbsolutelyContinuousOnInterval (fun t => (L (f t)) (g t)) a b
```

## PDEControl.NS.EnergyChain.ac_clm_apply

Absolute continuity under operator evaluation

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L178) · theorem

```lean
@PDEControl.NS.EnergyChain.ac_clm_apply : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] {B : ℝ → E →L[ℝ] F} {u : ℝ → E}
  {a b : ℝ},
  AbsolutelyContinuousOnInterval B a b →
    AbsolutelyContinuousOnInterval u a b → AbsolutelyContinuousOnInterval (fun t => (B t) (u t)) a b
```

## PDEControl.NS.EnergyChain.ac_ftc_of_ae_hasDerivAt

Fundamental theorem for an almost everywhere derivative

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L280) · theorem

```lean
@PDEControl.NS.EnergyChain.ac_ftc_of_ae_hasDerivAt : ∀ {q r : ℝ → ℝ} {a b : ℝ},
  AbsolutelyContinuousOnInterval q a b →
    (∀ᵐ (t : ℝ), t ∈ Set.uIcc a b → HasDerivAt q (r t) t) →
      IntervalIntegrable r MeasureTheory.MeasureSpace.volume a b ∧ q b - q a = ∫ (t : ℝ) in a..b, r t
```

## PDEControl.NS.EnergyChain.ac_inner

Absolute continuity of inner products

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L199) · theorem

```lean
@PDEControl.NS.EnergyChain.ac_inner : ∀ {H : Type u_1} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
  {u v : ℝ → H} {a b : ℝ},
  AbsolutelyContinuousOnInterval u a b →
    AbsolutelyContinuousOnInterval v a b → AbsolutelyContinuousOnInterval (fun t => Inner.inner ℝ (u t) (v t)) a b
```

## PDEControl.NS.EnergyChain.correctedEnergy

Corrected energy functional

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L355) · def

```lean
@PDEControl.NS.EnergyChain.correctedEnergy : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → ℝ → (ℝ → H →L[ℝ] H) → (ℝ → H) → ℝ → ℝ
```

## PDEControl.NS.EnergyChain.correctedEnergy_chain_rule

Integral identity for corrected energy

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L419) · theorem

```lean
@PDEControl.NS.EnergyChain.correctedEnergy_chain_rule : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (ε : ℝ),
  0 < ε →
    ∀ (B Bfast Bslow : ℝ → H →L[ℝ] H) (u K R : ℝ → H) (a b : ℝ),
      AbsolutelyContinuousOnInterval B a b →
        AbsolutelyContinuousOnInterval u a b →
          (∀ᵐ (t : ℝ), t ∈ Set.uIcc a b → HasDerivAt B ((ε ^ 2)⁻¹ • Bfast t + Bslow t) t) →
            (∀ᵐ (t : ℝ), t ∈ Set.uIcc a b → HasDerivAt u (-ε⁻¹ • K t + R t) t) →
              (∀ t ∈ Set.uIcc a b, ∀ (x y : H), Inner.inner ℝ ((B t) x) y = Inner.inner ℝ x ((B t) y)) →
                AbsolutelyContinuousOnInterval (PDEControl.NS.EnergyChain.correctedEnergy ε B u) a b ∧
                  IntervalIntegrable (PDEControl.NS.EnergyChain.correctedRate ε B Bfast Bslow u K R)
                      MeasureTheory.MeasureSpace.volume a b ∧
                    PDEControl.NS.EnergyChain.correctedEnergy ε B u b -
                        PDEControl.NS.EnergyChain.correctedEnergy ε B u a =
                      ∫ (t : ℝ) in a..b, PDEControl.NS.EnergyChain.correctedRate ε B Bfast Bslow u K R t
```

## PDEControl.NS.EnergyChain.correctedEnergy_hasDerivAt

Derivative of the corrected energy

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L377) · theorem

```lean
@PDEControl.NS.EnergyChain.correctedEnergy_hasDerivAt : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (ε : ℝ),
  0 < ε →
    ∀ {B Bfast Bslow : ℝ → H →L[ℝ] H} {u K R : ℝ → H} {t : ℝ},
      HasDerivAt B ((ε ^ 2)⁻¹ • Bfast t + Bslow t) t →
        HasDerivAt u (-ε⁻¹ • K t + R t) t →
          (∀ (x y : H), Inner.inner ℝ ((B t) x) y = Inner.inner ℝ x ((B t) y)) →
            HasDerivAt (PDEControl.NS.EnergyChain.correctedEnergy ε B u)
              (PDEControl.NS.EnergyChain.correctedRate ε B Bfast Bslow u K R t) t
```

## PDEControl.NS.EnergyChain.correctedRate

Rate of the corrected energy

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L361) · def

```lean
@PDEControl.NS.EnergyChain.correctedRate : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] →
      ℝ → (ℝ → H →L[ℝ] H) → (ℝ → H →L[ℝ] H) → (ℝ → H →L[ℝ] H) → (ℝ → H) → (ℝ → H) → (ℝ → H) → ℝ → ℝ
```

## PDEControl.NS.EnergyChain.quadratic

Quadratic energy

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L207) · def

```lean
@PDEControl.NS.EnergyChain.quadratic : {H : Type u_1} →
  [inst : NormedAddCommGroup H] → [inst_1 : InnerProductSpace ℝ H] → (ℝ → H →L[ℝ] H) → (ℝ → H) → ℝ → ℝ
```

## PDEControl.NS.EnergyChain.quadraticRate

Quadratic energy rate

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L310) · def

```lean
@PDEControl.NS.EnergyChain.quadraticRate : {H : Type u_1} →
  [inst : NormedAddCommGroup H] →
    [inst_1 : InnerProductSpace ℝ H] → (ℝ → H →L[ℝ] H) → (ℝ → H →L[ℝ] H) → (ℝ → H) → (ℝ → H) → ℝ → ℝ
```

## PDEControl.NS.EnergyChain.quadratic_ac

Absolute continuity of quadratic energy

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L216) · theorem

```lean
@PDEControl.NS.EnergyChain.quadratic_ac : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {B : ℝ → H →L[ℝ] H} {u : ℝ → H} {a b : ℝ},
  AbsolutelyContinuousOnInterval B a b →
    AbsolutelyContinuousOnInterval u a b → AbsolutelyContinuousOnInterval (PDEControl.NS.EnergyChain.quadratic B u) a b
```

## PDEControl.NS.EnergyChain.quadratic_ac_of_contDiffOn

Absolute continuity under smooth coefficients

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L225) · theorem

```lean
@PDEControl.NS.EnergyChain.quadratic_ac_of_contDiffOn : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {B : ℝ → H →L[ℝ] H} {u : ℝ → H} {a b : ℝ},
  ContDiffOn ℝ 1 B (Set.uIcc a b) →
    AbsolutelyContinuousOnInterval u a b → AbsolutelyContinuousOnInterval (PDEControl.NS.EnergyChain.quadratic B u) a b
```

## PDEControl.NS.EnergyChain.quadratic_chain_rule

Integral chain rule for quadratic energy

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L322) · theorem

```lean
@PDEControl.NS.EnergyChain.quadratic_chain_rule : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] (B dB : ℝ → H →L[ℝ] H) (u du : ℝ → H) (a b : ℝ),
  AbsolutelyContinuousOnInterval B a b →
    AbsolutelyContinuousOnInterval u a b →
      (∀ᵐ (t : ℝ), t ∈ Set.uIcc a b → HasDerivAt B (dB t) t) →
        (∀ᵐ (t : ℝ), t ∈ Set.uIcc a b → HasDerivAt u (du t) t) →
          (∀ t ∈ Set.uIcc a b, ∀ (x y : H), Inner.inner ℝ ((B t) x) y = Inner.inner ℝ x ((B t) y)) →
            AbsolutelyContinuousOnInterval (PDEControl.NS.EnergyChain.quadratic B u) a b ∧
              IntervalIntegrable (PDEControl.NS.EnergyChain.quadraticRate B dB u du) MeasureTheory.MeasureSpace.volume a
                  b ∧
                PDEControl.NS.EnergyChain.quadratic B u b - PDEControl.NS.EnergyChain.quadratic B u a =
                  ∫ (t : ℝ) in a..b, PDEControl.NS.EnergyChain.quadraticRate B dB u du t
```

## PDEControl.NS.EnergyChain.quadratic_hasDerivAt

Differentiate a quadratic form

[PDEControl.NS.EnergyChain](PDEControl/NS/EnergyChain.lean#L239) · theorem

```lean
@PDEControl.NS.EnergyChain.quadratic_hasDerivAt : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] {B : ℝ → H →L[ℝ] H} {u : ℝ → H} {t : ℝ} {dB : H →L[ℝ] H} {du : H},
  HasDerivAt B dB t →
    HasDerivAt u du t →
      (∀ (x y : H), Inner.inner ℝ ((B t) x) y = Inner.inner ℝ x ((B t) y)) →
        HasDerivAt (PDEControl.NS.EnergyChain.quadratic B u)
          (Inner.inner ℝ (dB (u t)) (u t) + 2 * Inner.inner ℝ ((B t) (u t)) du) t
```

## PDEControl.NS.F21Resolvent.gram

Regularized Gram operator

[PDEControl.NS.F21Resolvent](PDEControl/NS/F21Resolvent.lean#L25) · def

```lean
@PDEControl.NS.F21Resolvent.gram : {E H : Type} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℝ E] →
      [CompleteSpace E] →
        [inst_3 : NormedAddCommGroup H] →
          [inst_4 : InnerProductSpace ℝ H] → [CompleteSpace H] → (E →L[ℝ] H) → ℝ → E →L[ℝ] E
```

## PDEControl.NS.F21Resolvent.gram_inverse

Invertibility at positive regularization

[PDEControl.NS.F21Resolvent](PDEControl/NS/F21Resolvent.lean#L36) · theorem

```lean
@PDEControl.NS.F21Resolvent.gram_inverse : ∀ {E H : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H]
  (V : E →L[ℝ] H) {t : ℝ}, 0 < t → (PDEControl.NS.F21Resolvent.gram V t).IsInvertible
```

## PDEControl.NS.F21Resolvent.gram_pair

Pairing for the regularized Gram operator

[PDEControl.NS.F21Resolvent](PDEControl/NS/F21Resolvent.lean#L31) · theorem

```lean
@PDEControl.NS.F21Resolvent.gram_pair : ∀ {E H : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H]
  (V : E →L[ℝ] H) (t : ℝ) (v w : E),
  Inner.inner ℝ ((PDEControl.NS.F21Resolvent.gram V t) v) w = Inner.inner ℝ (V v) (V w) + t ^ 2 * Inner.inner ℝ v w
```

## PDEControl.NS.F21Resolvent.least_cost

Minimal regularized cost

[PDEControl.NS.F21Resolvent](PDEControl/NS/F21Resolvent.lean#L68) · theorem

```lean
@PDEControl.NS.F21Resolvent.least_cost : ∀ {E H : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H]
  (V : E →L[ℝ] H) (b : H) {t : ℝ},
  0 < t →
    ∀ (u : E),
      ‖V (PDEControl.NS.F21Resolvent.minimizer V b t) - b‖ ^ 2 / t ^ 2 +
          ‖PDEControl.NS.F21Resolvent.minimizer V b t‖ ^ 2 ≤
        ‖V u - b‖ ^ 2 / t ^ 2 + ‖u‖ ^ 2
```

## PDEControl.NS.F21Resolvent.minimizer

Regularized least-squares minimizer

[PDEControl.NS.F21Resolvent](PDEControl/NS/F21Resolvent.lean#L28) · def

```lean
@PDEControl.NS.F21Resolvent.minimizer : {E H : Type} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℝ E] →
      [CompleteSpace E] →
        [inst_3 : NormedAddCommGroup H] → [inst_4 : InnerProductSpace ℝ H] → [CompleteSpace H] → (E →L[ℝ] H) → H → ℝ → E
```

## PDEControl.NS.F21Resolvent.minimizer_eq

Normal equation for the minimizer

[PDEControl.NS.F21Resolvent](PDEControl/NS/F21Resolvent.lean#L56) · theorem

```lean
@PDEControl.NS.F21Resolvent.minimizer_eq : ∀ {E H : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H]
  (V : E →L[ℝ] H) (b : H) {t : ℝ},
  0 < t →
    (PDEControl.NS.F21Resolvent.gram V t) (PDEControl.NS.F21Resolvent.minimizer V b t) =
      (ContinuousLinearMap.adjoint V) b
```

## PDEControl.NS.F21Resolvent.minimizer_smooth

Smooth dependence of the minimizer

[PDEControl.NS.F21Resolvent](PDEControl/NS/F21Resolvent.lean#L50) · theorem

```lean
@PDEControl.NS.F21Resolvent.minimizer_smooth : ∀ {E H : Type} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup H]
  [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H] (V : E →L[ℝ] H) (b : H) {t : ℝ},
  0 < t → ContDiffAt ℝ (↑⊤) (PDEControl.NS.F21Resolvent.minimizer V b) t
```

## PDEControl.NS.F21Resolvent.slope_identity

Energy identity for the parameter derivative

[PDEControl.NS.F21Resolvent](PDEControl/NS/F21Resolvent.lean#L81) · theorem

```lean
@PDEControl.NS.F21Resolvent.slope_identity : ∀ {E H : Type} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup H]
  [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H] (V : E →L[ℝ] H) (b : H) {t : ℝ},
  0 < t →
    have z := PDEControl.NS.F21Resolvent.minimizer V b;
    ‖V (deriv z t)‖ ^ 2 + ‖t • deriv z t + z t‖ ^ 2 = ‖z t‖ ^ 2
```

## PDEControl.NS.F21Resolvent.variation

First variation identity

[PDEControl.NS.F21Resolvent](PDEControl/NS/F21Resolvent.lean#L61) · theorem

```lean
@PDEControl.NS.F21Resolvent.variation : ∀ {E H : Type} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  [inst_2 : CompleteSpace E] [inst_3 : NormedAddCommGroup H] [inst_4 : InnerProductSpace ℝ H] [inst_5 : CompleteSpace H]
  (V : E →L[ℝ] H) (b : H) {t : ℝ},
  0 < t →
    ∀ (w : E),
      Inner.inner ℝ (V (PDEControl.NS.F21Resolvent.minimizer V b t) - b) (V w) +
          t ^ 2 * Inner.inner ℝ (PDEControl.NS.F21Resolvent.minimizer V b t) w =
        0
```

## PDEControl.NS.FlatControl.derivative_norm_bound

Norm bound for derivatives of the sum

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L121) · theorem

```lean
@PDEControl.NS.FlatControl.derivative_norm_bound : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (n : ℕ), ContDiff ℝ (↑⊤) (f n)) →
    (∀ (m : ℕ), Summable (v m)) →
      (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) →
        ∀ (m : ℕ) (x : E), ‖iteratedFDeriv ℝ m (fun y => ∑' (n : ℕ), f n y) x‖ ≤ ∑' (n : ℕ), v m n
```

## PDEControl.NS.FlatControl.derivative_summable

Summability of each derivative series

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L39) · theorem

```lean
@PDEControl.NS.FlatControl.derivative_summable : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (m : ℕ), Summable (v m)) →
    (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) →
      ∀ (m : ℕ) (x : E), Summable fun n => iteratedFDeriv ℝ m (f n) x
```

## PDEControl.NS.FlatControl.derivative_tsum

Differentiate a smooth infinite sum

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L77) · theorem

```lean
@PDEControl.NS.FlatControl.derivative_tsum : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (n : ℕ), ContDiff ℝ (↑⊤) (f n)) →
    (∀ (m : ℕ), Summable (v m)) →
      (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) →
        ∀ (m : ℕ), (iteratedFDeriv ℝ m fun x => ∑' (n : ℕ), f n x) = fun x => ∑' (n : ℕ), iteratedFDeriv ℝ m (f n) x
```

## PDEControl.NS.FlatControl.derivative_tsum_at

Pointwise formula for derivatives of a sum

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L92) · theorem

```lean
@PDEControl.NS.FlatControl.derivative_tsum_at : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (n : ℕ), ContDiff ℝ (↑⊤) (f n)) →
    (∀ (m : ℕ), Summable (v m)) →
      (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) →
        ∀ (m : ℕ) (x : E), iteratedFDeriv ℝ m (fun y => ∑' (n : ℕ), f n y) x = ∑' (n : ℕ), iteratedFDeriv ℝ m (f n) x
```

## PDEControl.NS.FlatControl.derivative_tsupport_subset

Differentiation does not enlarge topological support

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L231) · theorem

```lean
@PDEControl.NS.FlatControl.derivative_tsupport_subset : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] {f : ℕ → E → F} {K : Set E},
  IsCompact K →
    (∀ (n : ℕ), Function.support (f n) ⊆ K) → ∀ (m : ℕ), tsupport (iteratedFDeriv ℝ m fun x => ∑' (n : ℕ), f n x) ⊆ K
```

## PDEControl.NS.FlatControl.derivative_uniform_convergence

Uniform convergence of derivatives

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L106) · theorem

```lean
@PDEControl.NS.FlatControl.derivative_uniform_convergence : ∀ {E : Type u_1} {F : Type u_2}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F]
  [CompleteSpace F] {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (n : ℕ), ContDiff ℝ (↑⊤) (f n)) →
    (∀ (m : ℕ), Summable (v m)) →
      (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) →
        ∀ (m : ℕ),
          TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, iteratedFDeriv ℝ m (f n) x)
            (iteratedFDeriv ℝ m fun x => ∑' (n : ℕ), f n x) Filter.atTop
```

## PDEControl.NS.FlatControl.derivative_zero_of_locally_zero

Locally zero functions have zero derivatives

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L139) · theorem

```lean
@PDEControl.NS.FlatControl.derivative_zero_of_locally_zero : ∀ {E : Type u_1} {F : Type u_2}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F]
  {u : E → F} {x₀ : E}, u =ᶠ[nhds x₀] 0 → ∀ (m : ℕ), iteratedFDeriv ℝ m u x₀ = 0
```

## PDEControl.NS.FlatControl.smooth_compact_flat_tsum

Sum a smooth compactly supported flat series

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L245) · theorem

```lean
@PDEControl.NS.FlatControl.smooth_compact_flat_tsum : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (n : ℕ), ContDiff ℝ (↑⊤) (f n)) →
    (∀ (m : ℕ), Summable (v m)) →
      (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) →
        ∀ (K : Set E),
          IsCompact K →
            (∀ (n : ℕ), Function.support (f n) ⊆ K) →
              ∀ (x₀ : E),
                (∀ (n : ℕ), f n =ᶠ[nhds x₀] 0) →
                  (ContDiff ℝ ↑⊤ fun x => ∑' (n : ℕ), f n x) ∧
                    (HasCompactSupport fun x => ∑' (n : ℕ), f n x) ∧
                      (tsupport fun x => ∑' (n : ℕ), f n x) ⊆ K ∧
                        (∀ (m : ℕ), iteratedFDeriv ℝ m (fun x => ∑' (n : ℕ), f n x) x₀ = 0) ∧
                          ∀ (m : ℕ) (x : E),
                            iteratedFDeriv ℝ m (fun y => ∑' (n : ℕ), f n y) x = ∑' (n : ℕ), iteratedFDeriv ℝ m (f n) x
```

## PDEControl.NS.FlatControl.smooth_tsum

Smoothness under summable bounds at every order

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L61) · theorem

```lean
@PDEControl.NS.FlatControl.smooth_tsum : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (n : ℕ), ContDiff ℝ (↑⊤) (f n)) →
    (∀ (m : ℕ), Summable (v m)) →
      (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) → ContDiff ℝ ↑⊤ fun x => ∑' (n : ℕ), f n x
```

## PDEControl.NS.FlatControl.summable_exp_poly_sub_geom

Summability by geometric comparison

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L277) · theorem

```lean
@PDEControl.NS.FlatControl.summable_exp_poly_sub_geom : ∀ (C a r : ℝ) (k : ℕ),
  0 < a → 1 < r → Summable fun n => Real.exp (C * (↑n + 1) ^ k - a * r ^ n)
```

## PDEControl.NS.FlatControl.summable_paper_majorant

Summability for a degree eighteen exponential majorant

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L336) · theorem

```lean
@PDEControl.NS.FlatControl.summable_paper_majorant : ∀ (A C₀ : ℝ),
  0 ≤ A → 0 ≤ C₀ → Summable fun n => Real.exp (-↑n ^ 18 / 100 + A * ↑n ^ 17 + C₀ * ↑n ^ 16)
```

## PDEControl.NS.FlatControl.summable_paper_majorant_mul

Scaled exponential majorant

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L382) · theorem

```lean
@PDEControl.NS.FlatControl.summable_paper_majorant_mul : ∀ (M A C₀ : ℝ),
  0 ≤ A → 0 ≤ C₀ → Summable fun n => M * Real.exp (-↑n ^ 18 / 100 + A * ↑n ^ 17 + C₀ * ↑n ^ 16)
```

## PDEControl.NS.FlatControl.support_tsum_subset

Support inclusion for a sum

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L198) · theorem

```lean
@PDEControl.NS.FlatControl.support_tsum_subset : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup F]
  {f : ℕ → E → F} {K : Set E},
  (∀ (n : ℕ), Function.support (f n) ⊆ K) → (Function.support fun x => ∑' (n : ℕ), f n x) ⊆ K
```

## PDEControl.NS.FlatControl.tsum_flat_at

Flatness of a sum at a point

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L147) · theorem

```lean
@PDEControl.NS.FlatControl.tsum_flat_at : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (n : ℕ), ContDiff ℝ (↑⊤) (f n)) →
    (∀ (m : ℕ), Summable (v m)) →
      (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) →
        ∀ (x₀ : E), (∀ (n : ℕ), f n =ᶠ[nhds x₀] 0) → ∀ (m : ℕ), iteratedFDeriv ℝ m (fun x => ∑' (n : ℕ), f n x) x₀ = 0
```

## PDEControl.NS.FlatControl.tsum_flat_of_flat_terms

Flatness passes from terms to the sum

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L163) · theorem

```lean
@PDEControl.NS.FlatControl.tsum_flat_of_flat_terms : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (n : ℕ), ContDiff ℝ (↑⊤) (f n)) →
    (∀ (m : ℕ), Summable (v m)) →
      (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) →
        ∀ (x₀ : E),
          (∀ (m n : ℕ), iteratedFDeriv ℝ m (f n) x₀ = 0) →
            ∀ (m : ℕ), iteratedFDeriv ℝ m (fun x => ∑' (n : ℕ), f n x) x₀ = 0
```

## PDEControl.NS.FlatControl.tsum_hasCompactSupport

Compact support of the sum

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L220) · theorem

```lean
@PDEControl.NS.FlatControl.tsum_hasCompactSupport : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedAddCommGroup F] {f : ℕ → E → F} {K : Set E},
  IsCompact K → (∀ (n : ℕ), Function.support (f n) ⊆ K) → HasCompactSupport fun x => ∑' (n : ℕ), f n x
```

## PDEControl.NS.FlatControl.tsum_zero_outside

Vanishing outside the common set

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L184) · theorem

```lean
@PDEControl.NS.FlatControl.tsum_zero_outside : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup F]
  {f : ℕ → E → F} {K : Set E}, (∀ (n : ℕ), Function.support (f n) ⊆ K) → ∀ {x : E}, x ∉ K → ∑' (n : ℕ), f n x = 0
```

## PDEControl.NS.FlatControl.tsupport_tsum_subset

Topological support inclusion

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L210) · theorem

```lean
@PDEControl.NS.FlatControl.tsupport_tsum_subset : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedAddCommGroup F] {f : ℕ → E → F} {K : Set E},
  IsClosed K → (∀ (n : ℕ), Function.support (f n) ⊆ K) → (tsupport fun x => ∑' (n : ℕ), f n x) ⊆ K
```

## PDEControl.NS.FlatControl.value_summable

Summability of the function values

[PDEControl.NS.SmoothSum](PDEControl/NS/SmoothSum.lean#L47) · theorem

```lean
@PDEControl.NS.FlatControl.value_summable : ∀ {E : Type u_1} {F : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [CompleteSpace F]
  {f : ℕ → E → F} {v : ℕ → ℕ → ℝ},
  (∀ (m : ℕ), Summable (v m)) →
    (∀ (m n : ℕ) (x : E), ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) → ∀ (x : E), Summable fun n => f n x
```

## PDEControl.NS.FourierJet.exists_schwartz_multiMultiplier

Schwartz representative for the multiplier product

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L105) · theorem

```lean
@PDEControl.NS.FourierJet.exists_schwartz_multiMultiplier : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E),
  ∃ g, ∀ (ξ : E), g ξ = PDEControl.NS.FourierJet.multiMultiplier v ξ * (FourierTransform.fourier ψ) ξ
```

## PDEControl.NS.FourierJet.exists_uniform_integrable_majorant

One integrable bound uniform in the evaluation point

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L279) · theorem

```lean
@PDEControl.NS.FourierJet.exists_uniform_integrable_majorant : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E),
  ∃ M,
    MeasureTheory.Integrable M MeasureTheory.MeasureSpace.volume ∧
      (∀ (ξ : E), 0 ≤ M ξ) ∧ ∀ (x ξ : E), ‖PDEControl.NS.FourierJet.inverseDerivativeIntegrand ψ v x ξ‖ ≤ M ξ
```

## PDEControl.NS.FourierJet.fourier_derivative_absolute_integrable

Absolute integrability for Fourier differentiation

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L238) · theorem

```lean
@PDEControl.NS.FourierJet.fourier_derivative_absolute_integrable : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E) (x : E),
  MeasureTheory.Integrable
    (fun ξ =>
      ‖(∏ j, 2 * ↑Real.pi * Complex.I * ↑(Inner.inner ℝ ξ (v j))) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Inner.inner ℝ ξ x)) *
          (FourierTransform.fourier ψ) ξ‖)
    MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.FourierJet.fourier_derivative_integrable

Integrability for Fourier differentiation

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L224) · theorem

```lean
@PDEControl.NS.FourierJet.fourier_derivative_integrable : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E) (x : E),
  MeasureTheory.Integrable
    (fun ξ =>
      (∏ j, 2 * ↑Real.pi * Complex.I * ↑(Inner.inner ℝ ξ (v j))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Inner.inner ℝ ξ x)) *
        (FourierTransform.fourier ψ) ξ)
    MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.FourierJet.fourier_iteratedLineDeriv_apply

Iterated directional derivative formula

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L90) · theorem

```lean
@PDEControl.NS.FourierJet.fourier_iteratedLineDeriv_apply : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E) (ξ : E),
  (FourierTransform.fourier (LineDeriv.iteratedLineDerivOp v ψ)) ξ =
    PDEControl.NS.FourierJet.multiMultiplier v ξ * (FourierTransform.fourier ψ) ξ
```

## PDEControl.NS.FourierJet.fourier_lineDeriv_apply

Fourier transform of a directional derivative

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L74) · theorem

```lean
@PDEControl.NS.FourierJet.fourier_lineDeriv_apply : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (v ξ : E),
  (FourierTransform.fourier (LineDeriv.lineDerivOp v ψ)) ξ =
    PDEControl.NS.FourierJet.multiplier ξ v * (FourierTransform.fourier ψ) ξ
```

## PDEControl.NS.FourierJet.inverseDerivativeIntegrand

Integrand for the inverse derivative formula

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L159) · def

```lean
@PDEControl.NS.FourierJet.inverseDerivativeIntegrand : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℝ E] →
      [FiniteDimensional ℝ E] →
        [inst_3 : MeasurableSpace E] → [BorelSpace E] → SchwartzMap E ℂ → {n : ℕ} → (Fin n → E) → E → E → ℂ
```

## PDEControl.NS.FourierJet.inverseDerivativeIntegrand_integrable

Integrability of the derivative integrand

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L164) · theorem

```lean
@PDEControl.NS.FourierJet.inverseDerivativeIntegrand_integrable : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E) (x : E),
  MeasureTheory.Integrable (PDEControl.NS.FourierJet.inverseDerivativeIntegrand ψ v x) MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.FourierJet.inverseDerivativeIntegrand_norm

Norm of the derivative integrand

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L271) · theorem

```lean
@PDEControl.NS.FourierJet.inverseDerivativeIntegrand_norm : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) {n : ℕ} (v : Fin n → E) (x ξ : E),
  ‖PDEControl.NS.FourierJet.inverseDerivativeIntegrand ψ v x ξ‖ =
    ‖PDEControl.NS.FourierJet.multiMultiplier v ξ * (FourierTransform.fourier ψ) ξ‖
```

## PDEControl.NS.FourierJet.inverseDerivativeIntegrand_norm_integrable

Absolute integrability of the derivative integrand

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L179) · theorem

```lean
@PDEControl.NS.FourierJet.inverseDerivativeIntegrand_norm_integrable : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E) (x : E),
  MeasureTheory.Integrable (fun ξ => ‖PDEControl.NS.FourierJet.inverseDerivativeIntegrand ψ v x ξ‖)
    MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.FourierJet.iteratedFDeriv_fourier_inversion

Recover the iterated Fréchet derivative by Fourier inversion

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L252) · theorem

```lean
@PDEControl.NS.FourierJet.iteratedFDeriv_fourier_inversion : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E) (x : E),
  (iteratedFDeriv ℝ n (⇑ψ) x) v =
    ∫ (ξ : E),
      (∏ j, 2 * ↑Real.pi * Complex.I * ↑(Inner.inner ℝ ξ (v j))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑(Inner.inner ℝ ξ x)) *
        (FourierTransform.fourier ψ) ξ
```

## PDEControl.NS.FourierJet.iteratedFDeriv_fourier_inversion_aux

Intermediate inversion formula for the Fréchet derivative

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L216) · theorem

```lean
@PDEControl.NS.FourierJet.iteratedFDeriv_fourier_inversion_aux : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E) (x : E),
  (iteratedFDeriv ℝ n (⇑ψ) x) v = ∫ (ξ : E), PDEControl.NS.FourierJet.inverseDerivativeIntegrand ψ v x ξ
```

## PDEControl.NS.FourierJet.iteratedLineDeriv_eq_iteratedFDeriv

Identify iterated directional and Fréchet derivatives

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L209) · theorem

```lean
@PDEControl.NS.FourierJet.iteratedLineDeriv_eq_iteratedFDeriv : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E) (x : E),
  (LineDeriv.iteratedLineDerivOp v ψ) x = (iteratedFDeriv ℝ n (⇑ψ) x) v
```

## PDEControl.NS.FourierJet.iteratedLineDeriv_fourier_inversion

Recover iterated directional derivatives by inversion

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L187) · theorem

```lean
@PDEControl.NS.FourierJet.iteratedLineDeriv_fourier_inversion : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E) (x : E),
  (LineDeriv.iteratedLineDerivOp v ψ) x = ∫ (ξ : E), PDEControl.NS.FourierJet.inverseDerivativeIntegrand ψ v x ξ
```

## PDEControl.NS.FourierJet.multiMultiplier

Product of directional multipliers

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L30) · def

```lean
@PDEControl.NS.FourierJet.multiMultiplier : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → {n : ℕ} → (Fin n → E) → E → ℂ
```

## PDEControl.NS.FourierJet.multiMultiplier_integrable

Integrability after multiplication

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L114) · theorem

```lean
@PDEControl.NS.FourierJet.multiMultiplier_integrable : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (n : ℕ) (v : Fin n → E),
  MeasureTheory.Integrable (fun ξ => PDEControl.NS.FourierJet.multiMultiplier v ξ * (FourierTransform.fourier ψ) ξ)
    MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.FourierJet.multiMultiplier_succ

Recursion for iterated multipliers

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L63) · theorem

```lean
@PDEControl.NS.FourierJet.multiMultiplier_succ : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] {n : ℕ} (v : Fin (n + 1) → E) (ξ : E),
  PDEControl.NS.FourierJet.multiMultiplier v ξ =
    PDEControl.NS.FourierJet.multiplier ξ (v 0) * PDEControl.NS.FourierJet.multiMultiplier (Fin.tail v) ξ
```

## PDEControl.NS.FourierJet.multiMultiplier_zero

Empty product of multipliers

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L58) · theorem

```lean
@PDEControl.NS.FourierJet.multiMultiplier_zero : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] (v : Fin 0 → E) (ξ : E), PDEControl.NS.FourierJet.multiMultiplier v ξ = 1
```

## PDEControl.NS.FourierJet.multiplier

Fourier multiplier for one directional derivative

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L21) · def

```lean
@PDEControl.NS.FourierJet.multiplier : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → E → E → ℂ
```

## PDEControl.NS.FourierJet.phase

Fourier phase

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L25) · def

```lean
@PDEControl.NS.FourierJet.phase : {E : Type u_1} → [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → E → E → ℂ
```

## PDEControl.NS.FourierJet.phase_continuous

Continuity of the phase

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L39) · theorem

```lean
@PDEControl.NS.FourierJet.phase_continuous : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] (x : E), Continuous fun ξ => PDEControl.NS.FourierJet.phase ξ x
```

## PDEControl.NS.FourierJet.phase_mul_integrable

Integrability with the phase factor

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L125) · theorem

```lean
@PDEControl.NS.FourierJet.phase_mul_integrable : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (g : SchwartzMap E ℂ) (x : E),
  MeasureTheory.Integrable (fun ξ => PDEControl.NS.FourierJet.phase ξ x * g ξ) MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.FourierJet.phase_norm

The phase has unit norm

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L34) · theorem

```lean
@PDEControl.NS.FourierJet.phase_norm : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  (ξ x : E), ‖PDEControl.NS.FourierJet.phase ξ x‖ = 1
```

## PDEControl.NS.FourierJet.schwartz_fourier_inversion

Fourier inversion on Schwartz space

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L150) · theorem

```lean
@PDEControl.NS.FourierJet.schwartz_fourier_inversion : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (ψ : SchwartzMap E ℂ) (x : E), ψ x = ∫ (ξ : E), PDEControl.NS.FourierJet.phase ξ x * (FourierTransform.fourier ψ) ξ
```

## PDEControl.NS.FourierJet.schwartz_inverse_integral

Inverse integral for Schwartz data

[PDEControl.NS.FourierJet](PDEControl/NS/FourierJet.lean#L136) · theorem

```lean
@PDEControl.NS.FourierJet.schwartz_inverse_integral : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [inst_4 : BorelSpace E]
  (g : SchwartzMap E ℂ) (x : E),
  (FourierTransformInv.fourierInv g) x = ∫ (ξ : E), PDEControl.NS.FourierJet.phase ξ x * g ξ
```

## PDEControl.NS.HeatConjugation.ST

Space-time coordinates

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L32) · def

```lean
@PDEControl.NS.HeatConjugation.ST : ℕ → Type
```

## PDEControl.NS.HeatConjugation.Space

Euclidean space

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L28) · def

```lean
@PDEControl.NS.HeatConjugation.Space : ℕ → Type
```

## PDEControl.NS.HeatConjugation.along

Directional derivative

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L35) · def

```lean
@PDEControl.NS.HeatConjugation.along : {d : ℕ} →
  (PDEControl.NS.HeatConjugation.ST d → ℝ) → PDEControl.NS.HeatConjugation.ST d → PDEControl.NS.HeatConjugation.ST d → ℝ
```

## PDEControl.NS.HeatConjugation.along2

Second directional derivative

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L39) · def

```lean
@PDEControl.NS.HeatConjugation.along2 : {d : ℕ} →
  (PDEControl.NS.HeatConjugation.ST d → ℝ) → PDEControl.NS.HeatConjugation.ST d → PDEControl.NS.HeatConjugation.ST d → ℝ
```

## PDEControl.NS.HeatConjugation.along2_exponentialWeight

Second derivative of the weight

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L172) · theorem

```lean
@PDEControl.NS.HeatConjugation.along2_exponentialWeight : ∀ {d : ℕ} (s : ℝ) (φ : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (v q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) φ →
    PDEControl.NS.HeatConjugation.along2 (PDEControl.NS.HeatConjugation.exponentialWeight s φ) v q =
      PDEControl.NS.HeatConjugation.exponentialWeight s φ q *
        (s * PDEControl.NS.HeatConjugation.along2 φ v q + s ^ 2 * PDEControl.NS.HeatConjugation.along φ v q ^ 2)
```

## PDEControl.NS.HeatConjugation.along2_mul

Second product rule

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L121) · theorem

```lean
@PDEControl.NS.HeatConjugation.along2_mul : ∀ {d : ℕ} (F G : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (v q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) F →
    ContDiff ℝ (↑⊤) G →
      PDEControl.NS.HeatConjugation.along2 (fun z => F z * G z) v q =
        PDEControl.NS.HeatConjugation.along2 F v q * G q +
            2 * PDEControl.NS.HeatConjugation.along F v q * PDEControl.NS.HeatConjugation.along G v q +
          F q * PDEControl.NS.HeatConjugation.along2 G v q
```

## PDEControl.NS.HeatConjugation.along2_weightedUnknown

Second derivative of the weighted unknown

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L217) · theorem

```lean
@PDEControl.NS.HeatConjugation.along2_weightedUnknown : ∀ {d : ℕ} (s : ℝ) (φ w : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (v q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) φ →
    ContDiff ℝ (↑⊤) w →
      PDEControl.NS.HeatConjugation.along2 (PDEControl.NS.HeatConjugation.weightedUnknown s φ w) v q =
        PDEControl.NS.HeatConjugation.exponentialWeight s φ q *
          (PDEControl.NS.HeatConjugation.along2 w v q +
                2 * s * PDEControl.NS.HeatConjugation.along φ v q * PDEControl.NS.HeatConjugation.along w v q +
              s * PDEControl.NS.HeatConjugation.along2 φ v q * w q +
            s ^ 2 * PDEControl.NS.HeatConjugation.along φ v q ^ 2 * w q)
```

## PDEControl.NS.HeatConjugation.along_add

Derivative of a sum

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L81) · theorem

```lean
@PDEControl.NS.HeatConjugation.along_add : ∀ {d : ℕ} (F G : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (v q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) F →
    ContDiff ℝ (↑⊤) G →
      PDEControl.NS.HeatConjugation.along (fun z => F z + G z) v q =
        PDEControl.NS.HeatConjugation.along F v q + PDEControl.NS.HeatConjugation.along G v q
```

## PDEControl.NS.HeatConjugation.along_const_mul

Constant factors

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L109) · theorem

```lean
@PDEControl.NS.HeatConjugation.along_const_mul : ∀ {d : ℕ} (c : ℝ) (F : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (v q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) F →
    PDEControl.NS.HeatConjugation.along (fun z => c * F z) v q = c * PDEControl.NS.HeatConjugation.along F v q
```

## PDEControl.NS.HeatConjugation.along_contDiff

Smoothness of the directional derivative

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L74) · theorem

```lean
@PDEControl.NS.HeatConjugation.along_contDiff : ∀ {d : ℕ} (F : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (v : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) F → ContDiff ℝ (↑⊤) (PDEControl.NS.HeatConjugation.along F v)
```

## PDEControl.NS.HeatConjugation.along_exponentialWeight

Derivative of the weight

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L160) · theorem

```lean
@PDEControl.NS.HeatConjugation.along_exponentialWeight : ∀ {d : ℕ} (s : ℝ) (φ : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (v q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) φ →
    PDEControl.NS.HeatConjugation.along (PDEControl.NS.HeatConjugation.exponentialWeight s φ) v q =
      s * PDEControl.NS.HeatConjugation.exponentialWeight s φ q * PDEControl.NS.HeatConjugation.along φ v q
```

## PDEControl.NS.HeatConjugation.along_mul

Product rule

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L95) · theorem

```lean
@PDEControl.NS.HeatConjugation.along_mul : ∀ {d : ℕ} (F G : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (v q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) F →
    ContDiff ℝ (↑⊤) G →
      PDEControl.NS.HeatConjugation.along (fun z => F z * G z) v q =
        PDEControl.NS.HeatConjugation.along F v q * G q + F q * PDEControl.NS.HeatConjugation.along G v q
```

## PDEControl.NS.HeatConjugation.along_weightedUnknown

First derivative of the weighted unknown

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L202) · theorem

```lean
@PDEControl.NS.HeatConjugation.along_weightedUnknown : ∀ {d : ℕ} (s : ℝ) (φ w : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (v q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) φ →
    ContDiff ℝ (↑⊤) w →
      PDEControl.NS.HeatConjugation.along (PDEControl.NS.HeatConjugation.weightedUnknown s φ w) v q =
        PDEControl.NS.HeatConjugation.exponentialWeight s φ q *
          (PDEControl.NS.HeatConjugation.along w v q + s * PDEControl.NS.HeatConjugation.along φ v q * w q)
```

## PDEControl.NS.HeatConjugation.axis

Standard coordinate vector

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L30) · def

```lean
@PDEControl.NS.HeatConjugation.axis : {d : ℕ} → Fin d → PDEControl.NS.HeatConjugation.Space d
```

## PDEControl.NS.HeatConjugation.exponentialWeight

Exponential weight

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L66) · def

```lean
@PDEControl.NS.HeatConjugation.exponentialWeight : {d : ℕ} →
  ℝ → (PDEControl.NS.HeatConjugation.ST d → ℝ) → PDEControl.NS.HeatConjugation.ST d → ℝ
```

## PDEControl.NS.HeatConjugation.exponentialWeight_contDiff

Smooth exponential weight

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L152) · theorem

```lean
@PDEControl.NS.HeatConjugation.exponentialWeight_contDiff : ∀ {d : ℕ} (s : ℝ)
  (φ : PDEControl.NS.HeatConjugation.ST d → ℝ),
  ContDiff ℝ (↑⊤) φ → ContDiff ℝ (↑⊤) (PDEControl.NS.HeatConjugation.exponentialWeight s φ)
```

## PDEControl.NS.HeatConjugation.heatOperator

Backward heat operator

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L62) · def

```lean
@PDEControl.NS.HeatConjugation.heatOperator : {d : ℕ} →
  ℝ → (PDEControl.NS.HeatConjugation.ST d → ℝ) → PDEControl.NS.HeatConjugation.ST d → ℝ
```

## PDEControl.NS.HeatConjugation.heat_conjugation_identity

Exact heat operator conjugation

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L326) · theorem

```lean
@PDEControl.NS.HeatConjugation.heat_conjugation_identity : ∀ {d : ℕ} (ν s : ℝ)
  (φ w : PDEControl.NS.HeatConjugation.ST d → ℝ) (q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) φ →
    ContDiff ℝ (↑⊤) w →
      Real.exp (-s * φ q) *
          PDEControl.NS.HeatConjugation.heatOperator ν (PDEControl.NS.HeatConjugation.weightedUnknown s φ w) q =
        PDEControl.NS.HeatConjugation.timeDerivative w q + ν * PDEControl.NS.HeatConjugation.spatialLaplacian w q +
            2 * ν * s *
              Inner.inner ℝ (PDEControl.NS.HeatConjugation.spatialGradient φ q)
                (PDEControl.NS.HeatConjugation.spatialGradient w q) +
          (s * PDEControl.NS.HeatConjugation.timeDerivative φ q +
                ν * s * PDEControl.NS.HeatConjugation.spatialLaplacian φ q +
              ν * s ^ 2 * ‖PDEControl.NS.HeatConjugation.spatialGradient φ q‖ ^ 2) *
            w q
```

## PDEControl.NS.HeatConjugation.inverseWeight_mul_weight

Inverse weight cancellation

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L318) · theorem

```lean
@PDEControl.NS.HeatConjugation.inverseWeight_mul_weight : ∀ {d : ℕ} (s : ℝ) (φ : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (q : PDEControl.NS.HeatConjugation.ST d),
  Real.exp (-s * φ q) * PDEControl.NS.HeatConjugation.exponentialWeight s φ q = 1
```

## PDEControl.NS.HeatConjugation.spaceDirection

Spatial coordinate direction

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L46) · def

```lean
@PDEControl.NS.HeatConjugation.spaceDirection : {d : ℕ} → Fin d → PDEControl.NS.HeatConjugation.ST d
```

## PDEControl.NS.HeatConjugation.spatialGradient

Spatial gradient

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L53) · def

```lean
@PDEControl.NS.HeatConjugation.spatialGradient : {d : ℕ} →
  (PDEControl.NS.HeatConjugation.ST d → ℝ) → PDEControl.NS.HeatConjugation.ST d → PDEControl.NS.HeatConjugation.Space d
```

## PDEControl.NS.HeatConjugation.spatialGradient_inner

Gradient pairing

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L236) · theorem

```lean
@PDEControl.NS.HeatConjugation.spatialGradient_inner : ∀ {d : ℕ} (F G : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (q : PDEControl.NS.HeatConjugation.ST d),
  Inner.inner ℝ (PDEControl.NS.HeatConjugation.spatialGradient F q)
      (PDEControl.NS.HeatConjugation.spatialGradient G q) =
    ∑ i,
      PDEControl.NS.HeatConjugation.along F (PDEControl.NS.HeatConjugation.spaceDirection i) q *
        PDEControl.NS.HeatConjugation.along G (PDEControl.NS.HeatConjugation.spaceDirection i) q
```

## PDEControl.NS.HeatConjugation.spatialGradient_norm_sq

Squared gradient norm

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L248) · theorem

```lean
@PDEControl.NS.HeatConjugation.spatialGradient_norm_sq : ∀ {d : ℕ} (F : PDEControl.NS.HeatConjugation.ST d → ℝ)
  (q : PDEControl.NS.HeatConjugation.ST d),
  ‖PDEControl.NS.HeatConjugation.spatialGradient F q‖ ^ 2 =
    ∑ i, PDEControl.NS.HeatConjugation.along F (PDEControl.NS.HeatConjugation.spaceDirection i) q ^ 2
```

## PDEControl.NS.HeatConjugation.spatialLaplacian

Spatial Laplacian

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L58) · def

```lean
@PDEControl.NS.HeatConjugation.spatialLaplacian : {d : ℕ} →
  (PDEControl.NS.HeatConjugation.ST d → ℝ) → PDEControl.NS.HeatConjugation.ST d → ℝ
```

## PDEControl.NS.HeatConjugation.spatialLaplacian_weightedUnknown

Laplacian of the weighted unknown

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L257) · theorem

```lean
@PDEControl.NS.HeatConjugation.spatialLaplacian_weightedUnknown : ∀ {d : ℕ} (s : ℝ)
  (φ w : PDEControl.NS.HeatConjugation.ST d → ℝ) (q : PDEControl.NS.HeatConjugation.ST d),
  ContDiff ℝ (↑⊤) φ →
    ContDiff ℝ (↑⊤) w →
      PDEControl.NS.HeatConjugation.spatialLaplacian (PDEControl.NS.HeatConjugation.weightedUnknown s φ w) q =
        PDEControl.NS.HeatConjugation.exponentialWeight s φ q *
          (PDEControl.NS.HeatConjugation.spatialLaplacian w q +
                2 * s *
                  Inner.inner ℝ (PDEControl.NS.HeatConjugation.spatialGradient φ q)
                    (PDEControl.NS.HeatConjugation.spatialGradient w q) +
              s * PDEControl.NS.HeatConjugation.spatialLaplacian φ q * w q +
            s ^ 2 * ‖PDEControl.NS.HeatConjugation.spatialGradient φ q‖ ^ 2 * w q)
```

## PDEControl.NS.HeatConjugation.timeDerivative

Time derivative

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L49) · def

```lean
@PDEControl.NS.HeatConjugation.timeDerivative : {d : ℕ} →
  (PDEControl.NS.HeatConjugation.ST d → ℝ) → PDEControl.NS.HeatConjugation.ST d → ℝ
```

## PDEControl.NS.HeatConjugation.timeDirection

Time direction

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L43) · def

```lean
@PDEControl.NS.HeatConjugation.timeDirection : {d : ℕ} → PDEControl.NS.HeatConjugation.ST d
```

## PDEControl.NS.HeatConjugation.weightedUnknown

Weighted unknown

[PDEControl.NS.HeatConjugation](PDEControl/NS/HeatConjugation.lean#L70) · def

```lean
@PDEControl.NS.HeatConjugation.weightedUnknown : {d : ℕ} →
  ℝ →
    (PDEControl.NS.HeatConjugation.ST d → ℝ) →
      (PDEControl.NS.HeatConjugation.ST d → ℝ) → PDEControl.NS.HeatConjugation.ST d → ℝ
```

## PDEControl.NS.HeatLocal.local_energy

Local heat energy estimate

[PDEControl.NS.HeatLocal](PDEControl/NS/HeatLocal.lean#L34) · theorem

```lean
@PDEControl.NS.HeatLocal.local_energy : ∀ {h K : ℝ} {Z D : ℝ → ℝ},
  0 < h →
    ContinuousOn Z (Set.Icc h (2 * h)) →
      ContinuousOn D (Set.Icc h (2 * h)) →
        (∀ r ∈ Set.Ioo h (2 * h),
            ∃ z w e f,
              Z r = z ^ 2 ∧
                0 ≤ D r ∧
                  |e| ≤ K * z ∧ |f| ≤ K * w ∧ HasDerivAt Z (-2 * (D r + e)) r ∧ HasDerivAt D (-2 * (w ^ 2 - f)) r) →
          Z (2 * h) + h * D (2 * h) ≤ 2 * Z h + 6 * h ^ 2 * K ^ 2
```

## PDEControl.NS.HeatLocal.local_slope

Local heat slope estimate

[PDEControl.NS.HeatLocal](PDEControl/NS/HeatLocal.lean#L17) · theorem

```lean
@PDEControl.NS.HeatLocal.local_slope : ∀ {h r K z d w e f : ℝ},
  0 < h →
    r ∈ Set.Icc h (2 * h) →
      0 ≤ d →
        |e| ≤ K * z →
          |f| ≤ K * w →
            -(z ^ 2 + (r - h) * d) + (3 * h - r) * (-2 * (d + e) + (d + (r - h) * (-2 * (w ^ 2 - f)))) ≤
              6 * h ^ 2 * K ^ 2
```

## PDEControl.NS.HilbertExtension.hilbert_bilinear

Extend a bounded bilinear form from a Hilbert subspace

[PDEControl.NS.HilbertExtension](PDEControl/NS/HilbertExtension.lean#L35) · theorem

```lean
@PDEControl.NS.HilbertExtension.hilbert_bilinear : ∀ {H : Type u_1} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] (S : Submodule ℝ H) (f : ↥S →L[ℝ] ↥S →L[ℝ] ℝ),
  ∃ g, ∀ (x y : ↥S), (g ↑x) ↑y = (f x) y
```

## PDEControl.NS.HilbertExtension.hilbert_extension

Extend a bounded linear map from a Hilbert subspace

[PDEControl.NS.HilbertExtension](PDEControl/NS/HilbertExtension.lean#L18) · theorem

```lean
@PDEControl.NS.HilbertExtension.hilbert_extension : ∀ {H : Type u_1} {V : Type u_2} [inst : NormedAddCommGroup H]
  [inst_1 : InnerProductSpace ℝ H] [CompleteSpace H] [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V]
  [CompleteSpace V] (S : Submodule ℝ H) (f : ↥S →L[ℝ] V), ∃ g, ∀ (x : ↥S), g ↑x = f x
```

## PDEControl.NS.IntegralBound.choose_error_margin

Select a positive error margin

[PDEControl.NS.IntegralBound](PDEControl/NS/IntegralBound.lean#L411) · theorem

```lean
@PDEControl.NS.IntegralBound.choose_error_margin : ∀ (a₀ K L : ℝ),
  2 * a₀ * Real.exp (2 * K) < L → ∃ δ > 0, ∀ r ≤ δ, 2 * (a₀ + r) * Real.exp (2 * K) < L
```

## PDEControl.NS.IntegralBound.first_hit

First hitting time of a continuous function

[PDEControl.NS.IntegralBound](PDEControl/NS/IntegralBound.lean#L221) · theorem

```lean
@PDEControl.NS.IntegralBound.first_hit : ∀ (E : ℝ → ℝ) (L t : ℝ),
  0 ≤ t → Continuous E → E 0 < L → L ≤ E t → ∃ b ∈ Set.Icc 0 t, E b = L ∧ ∀ s ∈ Set.Icc 0 b, E s ≤ L
```

## PDEControl.NS.IntegralBound.integral_gronwall

Integral Gronwall estimate

[PDEControl.NS.IntegralBound](PDEControl/NS/IntegralBound.lean#L69) · theorem

```lean
@PDEControl.NS.IntegralBound.integral_gronwall : ∀ (E k : ℝ → ℝ) (T a : ℝ),
  0 ≤ T →
    ContinuousOn E (Set.Icc 0 T) →
      IntervalIntegrable k MeasureTheory.MeasureSpace.volume 0 T →
        (∀ᵐ (s : ℝ), s ∈ Set.Icc 0 T → 0 ≤ k s) →
          (∀ t ∈ Set.Icc 0 T, E t ≤ a + ∫ (s : ℝ) in 0..t, k s * E s) →
            ∀ t ∈ Set.Icc 0 T, E t ≤ a * Real.exp (∫ (s : ℝ) in 0..t, k s)
```

## PDEControl.NS.IntegralBound.primitive_mono

Monotonicity of the primitive

[PDEControl.NS.IntegralBound](PDEControl/NS/IntegralBound.lean#L281) · theorem

```lean
@PDEControl.NS.IntegralBound.primitive_mono : ∀ (k : ℝ → ℝ) (T : ℝ),
  IntervalIntegrable k MeasureTheory.MeasureSpace.volume 0 T →
    (∀ᵐ (s : ℝ), s ∈ Set.Icc 0 T → 0 ≤ k s) →
      ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∫ (s : ℝ) in 0..t, k s ≤ ∫ (s : ℝ) in 0..T, k s
```

## PDEControl.NS.IntegralBound.stopped_gronwall

Stopped Gronwall estimate

[PDEControl.NS.IntegralBound](PDEControl/NS/IntegralBound.lean#L308) · theorem

```lean
@PDEControl.NS.IntegralBound.stopped_gronwall : ∀ (E k : ℝ → ℝ) (T a L : ℝ),
  0 ≤ T →
    0 ≤ a →
      Continuous E →
        IntervalIntegrable k MeasureTheory.MeasureSpace.volume 0 T →
          (∀ᵐ (s : ℝ), s ∈ Set.Icc 0 T → 0 ≤ k s) →
            E 0 < L →
              2 * a * Real.exp (2 * ∫ (s : ℝ) in 0..T, k s) < L →
                (∀ t ∈ Set.Icc 0 T, (∀ s ∈ Set.Icc 0 t, E s ≤ L) → E t ≤ a + E t / 2 + ∫ (s : ℝ) in 0..t, k s * E s) →
                  ∀ t ∈ Set.Icc 0 T, E t < L ∧ E t ≤ 2 * a * Real.exp (2 * ∫ (s : ℝ) in 0..t, k s)
```

## PDEControl.NS.Interchange.CK

Continuous complex functions on K

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L20) · def

```lean
@PDEControl.NS.Interchange.CK : (K : Type u_1) → [TopologicalSpace K] → Type u_1
```

## PDEControl.NS.Interchange.compactSupport_multiplier

Compact support of the multiplier product

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L157) · theorem

```lean
@PDEControl.NS.Interchange.compactSupport_multiplier : ∀ {K : Type u_1} [inst : TopologicalSpace K] (φ : ℝ → ℂ)
  (H : ℝ → PDEControl.NS.Interchange.CK K), HasCompactSupport φ → HasCompactSupport fun x => φ x • H x
```

## PDEControl.NS.Interchange.compact_multiplier_integral_interchange

Interchange for a compactly supported multiplier

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L262) · theorem

```lean
@PDEControl.NS.Interchange.compact_multiplier_integral_interchange : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] (φ : ℝ → ℂ) (H : ℝ → PDEControl.NS.Interchange.CK K)
  (L : PDEControl.NS.Interchange.CK K →L[ℂ] ℂ),
  Continuous φ →
    HasCompactSupport φ →
      Continuous H →
        MeasureTheory.Integrable (fun x => φ x • H x) MeasureTheory.MeasureSpace.volume ∧
          (∀ (k : K), MeasureTheory.Integrable (fun x => φ x * (H x) k) MeasureTheory.MeasureSpace.volume) ∧
            MeasureTheory.Integrable (fun x => φ x * L (H x)) MeasureTheory.MeasureSpace.volume ∧
              ∃! g, (∀ (k : K), g k = ∫ (x : ℝ), φ x * (H x) k) ∧ ∫ (x : ℝ), φ x * L (H x) = L g
```

## PDEControl.NS.Interchange.curryKernel

Kernel as a function with values in continuous functions

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L288) · def

```lean
@PDEControl.NS.Interchange.curryKernel : {K : Type u_1} →
  [inst : TopologicalSpace K] →
    {X : Type u_2} → [inst_1 : TopologicalSpace X] → (F : X × K → ℂ) → Continuous F → X → PDEControl.NS.Interchange.CK K
```

## PDEControl.NS.Interchange.curryKernel_apply

Evaluate a curried kernel

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L295) · theorem

```lean
@PDEControl.NS.Interchange.curryKernel_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] {X : Type u_2}
  [inst_1 : TopologicalSpace X] (F : X × K → ℂ) (hF : Continuous F) (x : X) (k : K),
  (PDEControl.NS.Interchange.curryKernel F hF x) k = F (x, k)
```

## PDEControl.NS.Interchange.curryKernel_continuous

Continuity of the curried kernel

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L303) · theorem

```lean
@PDEControl.NS.Interchange.curryKernel_continuous : ∀ {K : Type u_1} [inst : TopologicalSpace K] {X : Type u_2}
  [inst_1 : TopologicalSpace X] (F : X × K → ℂ) (hF : Continuous F),
  Continuous (PDEControl.NS.Interchange.curryKernel F hF)
```

## PDEControl.NS.Interchange.dominated_integral_interchange

Interchange under domination

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L129) · theorem

```lean
@PDEControl.NS.Interchange.dominated_integral_interchange : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] {X : Type u_2} [inst_2 : TopologicalSpace X] [SecondCountableTopology X]
  [inst_4 : MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) (f : X → PDEControl.NS.Interchange.CK K)
  (B : X → ℝ) (L : PDEControl.NS.Interchange.CK K →L[ℂ] ℂ),
  Continuous f →
    MeasureTheory.Integrable B μ →
      (∀ᵐ (x : X) ∂μ, ∀ (k : K), ‖(f x) k‖ ≤ B x) →
        MeasureTheory.Integrable f μ ∧
          (∀ (k : K), MeasureTheory.Integrable (fun x => (f x) k) μ) ∧
            MeasureTheory.Integrable (fun x => L (f x)) μ ∧
              ∃! g, (∀ (k : K), g k = ∫ (x : X), (f x) k ∂μ) ∧ ∫ (x : X), L (f x) ∂μ = L g
```

## PDEControl.NS.Interchange.existsUnique_integral_representation

Unique continuous representative of the integral

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L98) · theorem

```lean
@PDEControl.NS.Interchange.existsUnique_integral_representation : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] {X : Type u_2} [inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  {f : X → PDEControl.NS.Interchange.CK K},
  MeasureTheory.Integrable f μ →
    ∀ (L : PDEControl.NS.Interchange.CK K →L[ℂ] ℂ),
      ∃! g, (∀ (k : K), g k = ∫ (x : X), (f x) k ∂μ) ∧ ∫ (x : X), L (f x) ∂μ = L g
```

## PDEControl.NS.Interchange.integrable_L1_multiplier

Integrability with an L¹ multiplier

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L181) · theorem

```lean
@PDEControl.NS.Interchange.integrable_L1_multiplier : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] (ν : MeasureTheory.Measure ℝ) (φ : ℝ → ℂ) (H : ℝ → PDEControl.NS.Interchange.CK K),
  MeasureTheory.Integrable φ ν → HasCompactSupport φ → Continuous H → MeasureTheory.Integrable (fun x => φ x • H x) ν
```

## PDEControl.NS.Interchange.integrable_continuous_multiplier

Integrability with a continuous multiplier

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L164) · theorem

```lean
@PDEControl.NS.Interchange.integrable_continuous_multiplier : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsFiniteMeasureOnCompacts ν] (φ : ℝ → ℂ)
  (H : ℝ → PDEControl.NS.Interchange.CK K),
  Continuous φ → HasCompactSupport φ → Continuous H → MeasureTheory.Integrable (fun x => φ x • H x) ν
```

## PDEControl.NS.Interchange.integrable_eval

Integrability after evaluation

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L63) · theorem

```lean
@PDEControl.NS.Interchange.integrable_eval : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  {X : Type u_2} [inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} {f : X → PDEControl.NS.Interchange.CK K},
  MeasureTheory.Integrable f μ → ∀ (k : K), MeasureTheory.Integrable (fun x => (f x) k) μ
```

## PDEControl.NS.Interchange.integrable_functional

Integrability after applying a functional

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L70) · theorem

```lean
@PDEControl.NS.Interchange.integrable_functional : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] {X : Type u_2} [inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  {f : X → PDEControl.NS.Interchange.CK K},
  MeasureTheory.Integrable f μ →
    ∀ (L : PDEControl.NS.Interchange.CK K →L[ℂ] ℂ), MeasureTheory.Integrable (fun x => L (f x)) μ
```

## PDEControl.NS.Interchange.integrable_of_common_bound

Integrability from a common majorant

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L33) · theorem

```lean
@PDEControl.NS.Interchange.integrable_of_common_bound : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] {X : Type u_2} [inst_2 : TopologicalSpace X] [SecondCountableTopology X]
  [inst_4 : MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) (f : X → PDEControl.NS.Interchange.CK K)
  (B : X → ℝ),
  Continuous f →
    MeasureTheory.Integrable B μ → (∀ᵐ (x : X) ∂μ, ∀ (k : K), ‖(f x) k‖ ≤ B x) → MeasureTheory.Integrable f μ
```

## PDEControl.NS.Interchange.integral_eval

Evaluation commutes with integration

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L80) · theorem

```lean
@PDEControl.NS.Interchange.integral_eval : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  {X : Type u_2} [inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} {f : X → PDEControl.NS.Interchange.CK K},
  MeasureTheory.Integrable f μ → ∀ (k : K), (∫ (x : X), f x ∂μ) k = ∫ (x : X), (f x) k ∂μ
```

## PDEControl.NS.Interchange.integral_functional

Move a continuous functional through the integral

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L86) · theorem

```lean
@PDEControl.NS.Interchange.integral_functional : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  {X : Type u_2} [inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X} {f : X → PDEControl.NS.Interchange.CK K},
  MeasureTheory.Integrable f μ →
    ∀ (L : PDEControl.NS.Interchange.CK K →L[ℂ] ℂ), ∫ (x : X), L (f x) ∂μ = L (∫ (x : X), f x ∂μ)
```

## PDEControl.NS.Interchange.integral_functional_of_representation

Apply a functional to an integral representative

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L111) · theorem

```lean
@PDEControl.NS.Interchange.integral_functional_of_representation : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] {X : Type u_2} [inst_2 : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  {f : X → PDEControl.NS.Interchange.CK K},
  MeasureTheory.Integrable f μ →
    ∀ (L : PDEControl.NS.Interchange.CK K →L[ℂ] ℂ) (g : PDEControl.NS.Interchange.CK K),
      (∀ (k : K), g k = ∫ (x : X), (f x) k ∂μ) → ∫ (x : X), L (f x) ∂μ = L g
```

## PDEControl.NS.Interchange.jointKernel_integral_interchange

Interchange for a jointly continuous kernel

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L315) · theorem

```lean
@PDEControl.NS.Interchange.jointKernel_integral_interchange : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] {X : Type u_2} [inst_2 : TopologicalSpace X] [SecondCountableTopology X]
  [inst_4 : MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X) (F : X × K → ℂ) (hF : Continuous F)
  (B : X → ℝ),
  MeasureTheory.Integrable B μ →
    (∀ᵐ (x : X) ∂μ, ∀ (k : K), ‖F (x, k)‖ ≤ B x) →
      ∀ (L : PDEControl.NS.Interchange.CK K →L[ℂ] ℂ),
        MeasureTheory.Integrable (PDEControl.NS.Interchange.curryKernel F hF) μ ∧
          (∀ (k : K), MeasureTheory.Integrable (fun x => F (x, k)) μ) ∧
            MeasureTheory.Integrable (fun x => L (PDEControl.NS.Interchange.curryKernel F hF x)) μ ∧
              ∃! g,
                (∀ (k : K), g k = ∫ (x : X), F (x, k) ∂μ) ∧
                  ∫ (x : X), L (PDEControl.NS.Interchange.curryKernel F hF x) ∂μ = L g
```

## PDEControl.NS.Interchange.multiplier_integral_interchange

Interchange with a multiplier

[PDEControl.NS.Interchange](PDEControl/NS/Interchange.lean#L229) · theorem

```lean
@PDEControl.NS.Interchange.multiplier_integral_interchange : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] (ν : MeasureTheory.Measure ℝ) (φ : ℝ → ℂ) (H : ℝ → PDEControl.NS.Interchange.CK K)
  (L : PDEControl.NS.Interchange.CK K →L[ℂ] ℂ),
  MeasureTheory.Integrable φ ν →
    HasCompactSupport φ →
      Continuous H →
        MeasureTheory.Integrable (fun x => φ x • H x) ν ∧
          (∀ (k : K), MeasureTheory.Integrable (fun x => φ x * (H x) k) ν) ∧
            MeasureTheory.Integrable (fun x => φ x * L (H x)) ν ∧
              ∃! g, (∀ (k : K), g k = ∫ (x : ℝ), φ x * (H x) k ∂ν) ∧ ∫ (x : ℝ), φ x * L (H x) ∂ν = L g
```

## PDEControl.NS.JetExtension.complexify

Complex extension of a real functional

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L362) · def

```lean
@PDEControl.NS.JetExtension.complexify : {K : Type u_1} →
  [inst : TopologicalSpace K] → [CompactSpace K] → (C(K, ℝ) →L[ℝ] ℝ) → C(K, ℂ) →L[ℂ] ℂ
```

## PDEControl.NS.JetExtension.complexify_norm

Norm estimate for complexification

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L380) · theorem

```lean
@PDEControl.NS.JetExtension.complexify_norm : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (L : C(K, ℝ) →L[ℝ] ℝ), ‖PDEControl.NS.JetExtension.complexify L‖ = ‖L‖
```

## PDEControl.NS.JetExtension.complexify_real

Recover the real functional on real inputs

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L368) · theorem

```lean
@PDEControl.NS.JetExtension.complexify_real : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (L : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ)),
  (PDEControl.NS.JetExtension.complexify L) (PDEControl.NS.JetExtension.realEmbed f) = ↑(L f)
```

## PDEControl.NS.JetExtension.coordinateFunctional

Restriction to one coordinate

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L92) · def

```lean
@PDEControl.NS.JetExtension.coordinateFunctional : {ι : Type u_1} →
  {E : Type u_2} →
    [Fintype ι] →
      [DecidableEq ι] → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → ((ι → E) →L[ℝ] ℝ) → ι → E →L[ℝ] ℝ
```

## PDEControl.NS.JetExtension.coordinateFunctional_apply

Evaluate the coordinate functional

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L104) · theorem

```lean
@PDEControl.NS.JetExtension.coordinateFunctional_apply : ∀ {ι : Type u_1} {E : Type u_2} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace ℝ E] (G : (ι → E) →L[ℝ] ℝ) (i : ι)
  (x : E), (PDEControl.NS.JetExtension.coordinateFunctional G i) x = G (Pi.single i x)
```

## PDEControl.NS.JetExtension.coordinateFunctional_norm_le

Bound one coordinate norm

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L110) · theorem

```lean
@PDEControl.NS.JetExtension.coordinateFunctional_norm_le : ∀ {ι : Type u_1} {E : Type u_2} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace ℝ E] (G : (ι → E) →L[ℝ] ℝ) (i : ι),
  ‖PDEControl.NS.JetExtension.coordinateFunctional G i‖ ≤ ‖G‖
```

## PDEControl.NS.JetExtension.coordinate_sum

Reconstruct a functional by summing coordinates

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L120) · theorem

```lean
@PDEControl.NS.JetExtension.coordinate_sum : ∀ {ι : Type u_1} {E : Type u_2} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace ℝ E] (G : (ι → E) →L[ℝ] ℝ) (z : ι → E),
  G z = ∑ i, (PDEControl.NS.JetExtension.coordinateFunctional G i) (z i)
```

## PDEControl.NS.JetExtension.coordinate_sum_norm_le

Control the sum of coordinate norms by the operator norm

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L166) · theorem

```lean
@PDEControl.NS.JetExtension.coordinate_sum_norm_le : ∀ {ι : Type u_1} {E : Type u_2} [inst : Fintype ι]
  [inst_1 : DecidableEq ι] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace ℝ E] (G : (ι → E) →L[ℝ] ℝ),
  ∑ i, ‖PDEControl.NS.JetExtension.coordinateFunctional G i‖ ≤ ‖G‖
```

## PDEControl.NS.JetExtension.exists_factor_extension

Extend a dominated functional through a linear map

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L31) · theorem

```lean
@PDEControl.NS.JetExtension.exists_factor_extension : ∀ {V : Type u_1} {E : Type u_2} [inst : AddCommGroup V]
  [inst_1 : Module ℝ V] [inst_2 : NormedAddCommGroup E] [inst_3 : NormedSpace ℝ E] (A : V →ₗ[ℝ] E) (L : V →ₗ[ℝ] ℝ)
  (C : ℝ), 0 ≤ C → (∀ (v : V), ‖L v‖ ≤ C * ‖A v‖) → ∃ G, ‖G‖ ≤ C ∧ ∀ (v : V), G (A v) = L v
```

## PDEControl.NS.JetExtension.exists_unit_approx

Approximate a functional norm on the unit ball

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L139) · theorem

```lean
@PDEControl.NS.JetExtension.exists_unit_approx : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (F : E →L[ℝ] ℝ) {ε : ℝ}, 0 < ε → ∃ x, ‖x‖ ≤ 1 ∧ ‖F‖ - ε < F x
```

## PDEControl.NS.JetExtension.jet_hahn_banach

Hahn–Banach representation on a finite family of jets

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L229) · theorem

```lean
@PDEControl.NS.JetExtension.jet_hahn_banach : ∀ {K : Type u_1} {V : Type u_2} {ι : Type u_3} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] [inst_2 : AddCommGroup V] [inst_3 : Module ℝ V] [inst_4 : Fintype ι] (L : V →ₗ[ℝ] ℝ)
  (J : ι → V →ₗ[ℝ] C(K, ℝ)) (C : ℝ),
  0 ≤ C →
    (∀ (v : V) (B : ℝ), 0 ≤ B → (∀ (i : ι) (x : K), |((J i) v) x| ≤ B) → |L v| ≤ C * B) →
      ∃ Li, (∀ (v : V), L v = ∑ i, (Li i) ((J i) v)) ∧ ∑ i, ‖Li i‖ ≤ C ∧ ∀ (i : ι), ‖Li i‖ ≤ C
```

## PDEControl.NS.JetExtension.jet_hahn_banach_complex

Complex functional representation for a real jet bound

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L403) · theorem

```lean
@PDEControl.NS.JetExtension.jet_hahn_banach_complex : ∀ {K : Type u_1} {V : Type u_2} {ι : Type u_3}
  [inst : TopologicalSpace K] [inst_1 : CompactSpace K] [inst_2 : AddCommGroup V] [inst_3 : Module ℝ V]
  [inst_4 : Fintype ι] (L : V →ₗ[ℝ] ℝ) (J : ι → V →ₗ[ℝ] C(K, ℝ)) (C : ℝ),
  0 ≤ C →
    (∀ (v : V) (B : ℝ), 0 ≤ B → (∀ (i : ι) (x : K), |((J i) v) x| ≤ B) → |L v| ≤ C * B) →
      ∃ Li Mi,
        (∀ (v : V), L v = ∑ i, (Li i) ((J i) v)) ∧
          (∀ (i : ι) (f : C(K, ℝ)), (Mi i) (PDEControl.NS.JetExtension.realEmbed f) = ↑((Li i) f)) ∧
            (∀ (i : ι), ‖Mi i‖ = ‖Li i‖) ∧ ∑ i, ‖Mi i‖ ≤ C ∧ ∀ (i : ι), ‖Mi i‖ ≤ C
```

## PDEControl.NS.JetExtension.realEmbed

Embed real functions into complex functions

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L322) · def

```lean
@PDEControl.NS.JetExtension.realEmbed : {K : Type u_1} → [inst : TopologicalSpace K] → C(K, ℝ) → C(K, ℂ)
```

## PDEControl.NS.JetExtension.realEmbed_apply

Evaluate the real embedding

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L328) · theorem

```lean
@PDEControl.NS.JetExtension.realEmbed_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] (f : C(K, ℝ)) (x : K),
  (PDEControl.NS.JetExtension.realEmbed f) x = ↑(f x)
```

## PDEControl.NS.JetExtension.realEmbed_norm

The embedding preserves the norm

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L348) · theorem

```lean
@PDEControl.NS.JetExtension.realEmbed_norm : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (f : C(K, ℝ)), ‖PDEControl.NS.JetExtension.realEmbed f‖ = ‖f‖
```

## PDEControl.NS.JetExtension.realPart

Continuous real part map

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L298) · def

```lean
@PDEControl.NS.JetExtension.realPart : {K : Type u_1} →
  [inst : TopologicalSpace K] → [CompactSpace K] → C(K, ℂ) →L[ℝ] C(K, ℝ)
```

## PDEControl.NS.JetExtension.realPartLM

Real part as a real linear map

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L285) · def

```lean
@PDEControl.NS.JetExtension.realPartLM : {K : Type u_1} → [inst : TopologicalSpace K] → C(K, ℂ) →ₗ[ℝ] C(K, ℝ)
```

## PDEControl.NS.JetExtension.realPart_I_embed

Imaginary multiples have zero real part

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L340) · theorem

```lean
@PDEControl.NS.JetExtension.realPart_I_embed : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (f : C(K, ℝ)), PDEControl.NS.JetExtension.realPart (Complex.I • PDEControl.NS.JetExtension.realEmbed f) = 0
```

## PDEControl.NS.JetExtension.realPart_apply

Evaluate the real part map

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L310) · theorem

```lean
@PDEControl.NS.JetExtension.realPart_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (f : C(K, ℂ)) (x : K), (PDEControl.NS.JetExtension.realPart f) x = (f x).re
```

## PDEControl.NS.JetExtension.realPart_embed

Real part recovers the embedded function

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L333) · theorem

```lean
@PDEControl.NS.JetExtension.realPart_embed : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (f : C(K, ℝ)), PDEControl.NS.JetExtension.realPart (PDEControl.NS.JetExtension.realEmbed f) = f
```

## PDEControl.NS.JetExtension.realPart_norm_le

Operator bound for the real part

[PDEControl.NS.JetExtension](PDEControl/NS/JetExtension.lean#L314) · theorem

```lean
@PDEControl.NS.JetExtension.realPart_norm_le : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (f : C(K, ℂ)), ‖PDEControl.NS.JetExtension.realPart f‖ ≤ ‖f‖
```

## PDEControl.NS.Moment.cauchy_kernel_laplace

Laplace representation of the Cauchy kernel

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L339) · theorem

```lean
@PDEControl.NS.Moment.cauchy_kernel_laplace : ∀ (z : ℂ),
  ∀ y < z.re,
    MeasureTheory.IntegrableOn (fun s => Complex.exp (-↑s * z) * Complex.exp (↑s * ↑y)) (Set.Ioi 0)
        MeasureTheory.MeasureSpace.volume ∧
      ∫ (s : ℝ) in Set.Ioi 0, Complex.exp (-↑s * z) * Complex.exp (↑s * ↑y) = 1 / (z - ↑y)
```

## PDEControl.NS.Moment.complex_laplace_moment

Complex Laplace moment formula

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L267) · theorem

```lean
@PDEControl.NS.Moment.complex_laplace_moment : ∀ (n : ℕ) {z : ℂ},
  0 < z.re →
    MeasureTheory.IntegrableOn (fun s => ↑s ^ n * Complex.exp (-↑s * z)) (Set.Ioi 0) MeasureTheory.MeasureSpace.volume ∧
      ∫ (s : ℝ) in Set.Ioi 0, ↑s ^ n * Complex.exp (-↑s * z) = ↑n.factorial / z ^ (n + 1)
```

## PDEControl.NS.Moment.complex_laplace_moment_shifted

Shifted complex moment formula

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L299) · theorem

```lean
@PDEControl.NS.Moment.complex_laplace_moment_shifted : ∀ (n : ℕ) (z y : ℂ),
  y.re < z.re →
    MeasureTheory.IntegrableOn (fun s => PDEControl.NS.Moment.laplaceMoment n z s * Complex.exp (↑s * y)) (Set.Ioi 0)
        MeasureTheory.MeasureSpace.volume ∧
      ∫ (s : ℝ) in Set.Ioi 0, PDEControl.NS.Moment.laplaceMoment n z s * Complex.exp (↑s * y) =
        ↑n.factorial / (z - y) ^ (n + 1)
```

## PDEControl.NS.Moment.exp_absorb

Absorb polynomial growth into exponential decay

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L283) · theorem

```lean
@PDEControl.NS.Moment.exp_absorb : ∀ (s : ℝ) (z y : ℂ),
  Complex.exp (-↑s * z) * Complex.exp (↑s * y) = Complex.exp (-↑s * (z - y))
```

## PDEControl.NS.Moment.integrableOn_complex_laplace_moment

Integrability on the positive half-line

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L114) · theorem

```lean
@PDEControl.NS.Moment.integrableOn_complex_laplace_moment : ∀ (n : ℕ) {z : ℂ},
  0 < z.re →
    MeasureTheory.IntegrableOn (fun s => ↑s ^ n * Complex.exp (-↑s * z)) (Set.Ioi 0) MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.Moment.integral_complex_laplace_moment

Evaluate the complex exponential moment

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L260) · theorem

```lean
@PDEControl.NS.Moment.integral_complex_laplace_moment : ∀ (n : ℕ) {z : ℂ},
  0 < z.re → ∫ (s : ℝ) in Set.Ioi 0, ↑s ^ n * Complex.exp (-↑s * z) = ↑n.factorial / z ^ (n + 1)
```

## PDEControl.NS.Moment.integral_laplaceMoment

Evaluate the moment integral

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L224) · theorem

```lean
@PDEControl.NS.Moment.integral_laplaceMoment : ∀ (n : ℕ) {z : ℂ},
  0 < z.re → ∫ (s : ℝ) in Set.Ioi 0, PDEControl.NS.Moment.laplaceMoment n z s = ↑n.factorial / z ^ (n + 1)
```

## PDEControl.NS.Moment.laplaceMoment

Polynomial moment integrand

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L74) · def

```lean
@PDEControl.NS.Moment.laplaceMoment : ℕ → ℂ → ℝ → ℂ
```

## PDEControl.NS.Moment.laplaceMoment_integrable

Integrability of the moment

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L95) · theorem

```lean
@PDEControl.NS.Moment.laplaceMoment_integrable : ∀ (n : ℕ) {z : ℂ},
  0 < z.re →
    MeasureTheory.IntegrableOn (PDEControl.NS.Moment.laplaceMoment n z) (Set.Ioi 0) MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.Moment.laplaceMoment_norm

Absolute value of the moment integrand

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L77) · theorem

```lean
@PDEControl.NS.Moment.laplaceMoment_norm : ∀ (n : ℕ) (z : ℂ) {s : ℝ},
  0 ≤ s → ‖PDEControl.NS.Moment.laplaceMoment n z s‖ = Real.exp (-(z.re * s)) * s ^ n
```

## PDEControl.NS.Moment.laplaceMoment_recurrence

Integration by parts recurrence

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L184) · theorem

```lean
@PDEControl.NS.Moment.laplaceMoment_recurrence : ∀ (n : ℕ) {z : ℂ},
  0 < z.re →
    z * ∫ (s : ℝ) in Set.Ioi 0, PDEControl.NS.Moment.laplaceMoment (n + 1) z s =
      (↑n + 1) * ∫ (s : ℝ) in Set.Ioi 0, PDEControl.NS.Moment.laplaceMoment n z s
```

## PDEControl.NS.Moment.laplaceMoment_shift

Shift identity for the moment

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L292) · theorem

```lean
@PDEControl.NS.Moment.laplaceMoment_shift : ∀ (n : ℕ) (s : ℝ) (z y : ℂ),
  PDEControl.NS.Moment.laplaceMoment n z s * Complex.exp (↑s * y) = PDEControl.NS.Moment.laplaceMoment n (z - y) s
```

## PDEControl.NS.Moment.laplaceMoment_succ_hasDerivAt

Derivative for the next moment

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L126) · theorem

```lean
@PDEControl.NS.Moment.laplaceMoment_succ_hasDerivAt : ∀ (n : ℕ) (z : ℂ) (s : ℝ),
  HasDerivAt (PDEControl.NS.Moment.laplaceMoment (n + 1) z)
    ((↑n + 1) * PDEControl.NS.Moment.laplaceMoment n z s - z * PDEControl.NS.Moment.laplaceMoment (n + 1) z s) s
```

## PDEControl.NS.Moment.laplaceMoment_succ_tendsto_zero

Positive-order moment decays at infinity

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L168) · theorem

```lean
@PDEControl.NS.Moment.laplaceMoment_succ_tendsto_zero : ∀ (n : ℕ) {z : ℂ},
  0 < z.re → Filter.Tendsto (PDEControl.NS.Moment.laplaceMoment (n + 1) z) Filter.atTop (nhds 0)
```

## PDEControl.NS.Moment.laplaceMoment_succ_zero

Positive-order moment vanishes at zero

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L159) · theorem

```lean
@PDEControl.NS.Moment.laplaceMoment_succ_zero : ∀ (n : ℕ) (z : ℂ), PDEControl.NS.Moment.laplaceMoment (n + 1) z 0 = 0
```

## PDEControl.NS.Moment.real_shifted_laplace_moment

Real shifted moment formula

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L322) · theorem

```lean
@PDEControl.NS.Moment.real_shifted_laplace_moment : ∀ (n : ℕ) (z : ℂ),
  ∀ y < z.re,
    MeasureTheory.IntegrableOn (fun s => ↑s ^ n * Complex.exp (-↑s * z) * Complex.exp (↑s * ↑y)) (Set.Ioi 0)
        MeasureTheory.MeasureSpace.volume ∧
      ∫ (s : ℝ) in Set.Ioi 0, ↑s ^ n * Complex.exp (-↑s * z) * Complex.exp (↑s * ↑y) = ↑n.factorial / (z - ↑y) ^ (n + 1)
```

## PDEControl.NS.Moment.real_weight_integrable

Integrability of a real exponential weight

[PDEControl.NS.Moment](PDEControl/NS/Moment.lean#L31) · theorem

```lean
@PDEControl.NS.Moment.real_weight_integrable : ∀ (n : ℕ) {a : ℝ},
  0 < a →
    MeasureTheory.IntegrableOn (fun s => Real.exp (-(a * s)) * s ^ n) (Set.Ioi 0) MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.ObserveAverage.average_third

Average an observation estimate over a time window

[PDEControl.NS.ObserveAverage](PDEControl/NS/ObserveAverage.lean#L32) · theorem

```lean
@PDEControl.NS.ObserveAverage.average_third : ∀ {a l A X P C Z : ℝ} {W : ℝ → ℝ},
  0 < l →
    l ≤ 1 →
      0 ≤ P →
        0 ≤ C →
          0 ≤ Z →
            MeasureTheory.IntegrableOn W (Set.Ioc a (a + l / 3)) MeasureTheory.MeasureSpace.volume →
              (∀ (t : ℝ), 0 ≤ W t) →
                (∀ t ∈ Set.Ioc (a + l / 12) (a + l / 4), Real.exp (-(A / l ^ 4)) * X ≤ P * W t) →
                  ∫ (r : ℝ) in Set.Ioc a (a + l / 3), W r ≤ C * Z → X ≤ Real.exp ((A + 6 * (P * C)) / l ^ 4) * Z
```

## PDEControl.NS.ObserveAverage.duration_cost

Absorb reciprocal duration into the observation cost

[PDEControl.NS.ObserveAverage](PDEControl/NS/ObserveAverage.lean#L15) · theorem

```lean
@PDEControl.NS.ObserveAverage.duration_cost : ∀ {A l C X Z : ℝ},
  0 < l → l ≤ 1 → 0 ≤ C → 0 ≤ Z → l / 6 * (Real.exp (-(A / l ^ 4)) * X) ≤ C * Z → X ≤ Real.exp ((A + 6 * C) / l ^ 4) * Z
```

## PDEControl.NS.ObserveReversePoint.reverse_algebra

Combine reverse pointwise estimates

[PDEControl.NS.ObserveReversePoint](PDEControl/NS/ObserveReversePoint.lean#L22) · theorem

```lean
@PDEControl.NS.ObserveReversePoint.reverse_algebra : ∀ {q y κ M g F V U : ℝ},
  0 ≤ q →
    0 ≤ y →
      0 < κ →
        0 ≤ M →
          κ ≤ g + y →
            0 ≤ F →
              0 ≤ V →
                U ≤ Real.exp (-q * y) ^ 2 * (V + (q * M - q ^ 2 * g) * F) →
                  U + 2 * κ * q * √q * F ≤ V + (κ + M + 1) * q * (Real.exp (q * y) ^ 2 * F)
```

## PDEControl.NS.ObserveReversePoint.reverse_pair

Pair opposite exponential weights

[PDEControl.NS.ObserveReversePoint](PDEControl/NS/ObserveReversePoint.lean#L15) · theorem

```lean
@PDEControl.NS.ObserveReversePoint.reverse_pair : ∀ {q : ℝ},
  0 ≤ q → ∀ (y : ℝ), 2 * q * √q ≤ q * Real.exp (q * y) ^ 2 + q ^ 2 * Real.exp (-q * y) ^ 2
```

## PDEControl.NS.ObserveTime.time_cross

Weighted cross term bound

[PDEControl.NS.ObserveTime](PDEControl/NS/ObserveTime.lean#L18) · theorem

```lean
@PDEControl.NS.ObserveTime.time_cross : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  {a b r : ℝ}, 0 < a → r ^ 2 ≤ a * b → ∀ (x y : E), -(a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) ≤ 2 * (r * Inner.inner ℝ x y)
```

## PDEControl.NS.ObserveTime.time_elimination

Eliminate an interior time derivative by integration by parts

[PDEControl.NS.ObserveTime](PDEControl/NS/ObserveTime.lean#L29) · theorem

```lean
@PDEControl.NS.ObserveTime.time_elimination : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] {u v z : ℝ → E} {a A B da : ℝ → ℝ} {L K ε : ℝ},
  0 ≤ L →
    0 < ε →
      a 0 = 0 →
        a L = 0 →
          ContinuousOn (fun t => a t * Inner.inner ℝ (v t) (u t)) (Set.Icc 0 L) →
            (∀ t ∈ Set.Ioo 0 L, HasDerivAt u (v t) t ∧ HasDerivAt v (z t) t ∧ HasDerivAt a (da t) t) →
              (∀ t ∈ Set.Ioo 0 L, 0 < a t ∧ 0 < A t ∧ a t ^ 2 ≤ A t * B t ∧ da t ^ 2 ≤ a t * (K * B t)) →
                MeasureTheory.IntegrableOn (fun t => a t * ‖v t‖ ^ 2) (Set.Icc 0 L) MeasureTheory.MeasureSpace.volume →
                  MeasureTheory.IntegrableOn (fun t => A t * ‖z t‖ ^ 2) (Set.Icc 0 L)
                      MeasureTheory.MeasureSpace.volume →
                    MeasureTheory.IntegrableOn (fun t => B t * ‖u t‖ ^ 2) (Set.Icc 0 L)
                        MeasureTheory.MeasureSpace.volume →
                      ∫ (t : ℝ) in Set.Ioc 0 L, a t * ‖v t‖ ^ 2 ≤
                        (ε * ∫ (t : ℝ) in Set.Ioc 0 L, A t * ‖z t‖ ^ 2) +
                          (K + ε⁻¹) * ∫ (t : ℝ) in Set.Ioc 0 L, B t * ‖u t‖ ^ 2
```

## PDEControl.NS.Oseen.alpha

Carleman phase

[PDEControl.NS.CarlemanWeights](PDEControl/NS/CarlemanWeights.lean#L13) · def

```lean
@PDEControl.NS.Oseen.alpha : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
```

## PDEControl.NS.Oseen.alphaMax

Upper phase coefficient

[PDEControl.NS.OseenParameters](PDEControl/NS/OseenParameters.lean#L14) · def

```lean
@PDEControl.NS.Oseen.alphaMax : ℝ → ℝ → ℝ → ℝ
```

## PDEControl.NS.Oseen.alphaMin

Lower phase coefficient

[PDEControl.NS.OseenParameters](PDEControl/NS/OseenParameters.lean#L15) · def

```lean
@PDEControl.NS.Oseen.alphaMin : ℝ → ℝ → ℝ → ℝ
```

## PDEControl.NS.Oseen.choose_frequency

Choose the spatial frequency

[PDEControl.NS.OseenParameters](PDEControl/NS/OseenParameters.lean#L17) · theorem

```lean
@PDEControl.NS.Oseen.choose_frequency : ∀ {m R : ℝ},
  4 < m →
    0 < R →
      ∀ (threshold : ℝ),
        ∃ k > Max.max threshold 0,
          0 < PDEControl.NS.Oseen.alphaMax k m R ∧
            15 / 16 * PDEControl.NS.Oseen.alphaMax k m R < PDEControl.NS.Oseen.alphaMin k m R
```

## PDEControl.NS.Oseen.choose_parameters

Choose admissible weight parameters

[PDEControl.NS.OseenParameters](PDEControl/NS/OseenParameters.lean#L39) · theorem

```lean
@PDEControl.NS.Oseen.choose_parameters : ∀ {m R ν L S M N T : ℝ},
  4 < m →
    0 < R →
      0 < ν →
        0 < L →
          0 < S →
            0 ≤ M →
              0 ≤ N →
                0 < T →
                  ∃ k > L,
                    0 < PDEControl.NS.Oseen.alphaMax k m R ∧
                      15 / 16 * PDEControl.NS.Oseen.alphaMax k m R < PDEControl.NS.Oseen.alphaMin k m R ∧
                        ∃ l ∈ Set.Ioo 0 T,
                          k * (ν * l) * (1 + M / ν) ^ 2 ≤ 1 ∧
                            (∀ u ∈ Set.Icc 0 (M / ν),
                                ∀ w ∈ Set.Icc 0 N, L * (1 + u + Real.exp (L * (ν * l) * u ^ 2) + w ^ 2) ≤ k) ∧
                              ∃ s > 0, S * ((ν * l) ^ 4 + (ν * l) ^ 8) ≤ s
```

## PDEControl.NS.Oseen.compare_weights

Uniform comparison of the two observation weights

[PDEControl.NS.CarlemanWeights](PDEControl/NS/CarlemanWeights.lean#L57) · theorem

```lean
@PDEControl.NS.Oseen.compare_weights : ∀ {k m R s l : ℝ},
  0 < k →
    0 < s →
      0 < l →
        0 < PDEControl.NS.Oseen.alphaMax k m R →
          15 / 16 * PDEControl.NS.Oseen.alphaMax k m R < PDEControl.NS.Oseen.alphaMin k m R →
            have a := PDEControl.NS.Oseen.alphaMin k m R;
            have b := PDEControl.NS.Oseen.alphaMax k m R;
            have c := s * b / 4;
            0 < c ∧
              ∃ C > 0,
                ∀ t ∈ Set.Ioo 0 l,
                  (∀ y ∈ Set.Icc 0 R,
                      PDEControl.NS.WeightedPole.theta c l t ^ 8 ≤
                        Real.exp (-2 * s * PDEControl.NS.Oseen.alpha k m R l t y)) ∧
                    Real.exp
                            (-4 * s * (a / PDEControl.NS.WeightedPole.gap l t ^ 4) +
                              2 * s * (b / PDEControl.NS.WeightedPole.gap l t ^ 4)) *
                          PDEControl.NS.Oseen.xi k m R l t R ^ (15 / 2) ≤
                        C * PDEControl.NS.WeightedPole.theta c l t ^ 6 ∧
                      Real.exp
                            (-8 * s * (a / PDEControl.NS.WeightedPole.gap l t ^ 4) +
                              6 * s * (b / PDEControl.NS.WeightedPole.gap l t ^ 4)) *
                          PDEControl.NS.Oseen.xi k m R l t R ^ 16 ≤
                        C * PDEControl.NS.WeightedPole.theta c l t ^ 6
```

## PDEControl.NS.Oseen.cost

Weight comparison constant

[PDEControl.NS.CarlemanWeights](PDEControl/NS/CarlemanWeights.lean#L18) · def

```lean
@PDEControl.NS.Oseen.cost : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ
```

## PDEControl.NS.Oseen.lower_comparison

Lower weight comparison

[PDEControl.NS.CarlemanWeights](PDEControl/NS/CarlemanWeights.lean#L40) · theorem

```lean
@PDEControl.NS.Oseen.lower_comparison : ∀ {k m R l t y s : ℝ},
  0 < k →
    0 ≤ y →
      0 < s →
        0 < l →
          t ∈ Set.Ioo 0 l →
            PDEControl.NS.WeightedPole.theta (s * PDEControl.NS.Oseen.alphaMax k m R / 4) l t ^ 8 ≤
              Real.exp (-2 * s * PDEControl.NS.Oseen.alpha k m R l t y)
```

## PDEControl.NS.Oseen.margins

Strict margins between phase coefficients

[PDEControl.NS.OseenParameters](PDEControl/NS/OseenParameters.lean#L73) · theorem

```lean
@PDEControl.NS.Oseen.margins : ∀ {a b s : ℝ},
  0 < b →
    15 / 16 * b < a →
      0 < s → 0 < s * b / 4 ∧ 6 * (s * b / 4) < 4 * s * a - 2 * s * b ∧ 6 * (s * b / 4) < 8 * s * a - 6 * s * b
```

## PDEControl.NS.Oseen.power_absorption

Absorb a power in the exponential

[PDEControl.NS.CarlemanWeights](PDEControl/NS/CarlemanWeights.lean#L20) · theorem

```lean
@PDEControl.NS.Oseen.power_absorption : ∀ {A c X l t : ℝ},
  6 * c < A →
    0 < X →
      0 < l →
        t ∈ Set.Ioo 0 l →
          ∀ (q : ℝ) (n : ℕ),
            4 * q = ↑n →
              Real.exp (-(A / PDEControl.NS.WeightedPole.gap l t ^ 4)) *
                  (X / PDEControl.NS.WeightedPole.gap l t ^ 4) ^ q ≤
                PDEControl.NS.Oseen.cost A c X l q n * PDEControl.NS.WeightedPole.theta c l t ^ 6
```

## PDEControl.NS.Oseen.viscosity_scale

Viscosity scaling

[PDEControl.NS.OseenParameters](PDEControl/NS/OseenParameters.lean#L78) · theorem

```lean
@PDEControl.NS.Oseen.viscosity_scale : ∀ {ν : ℝ},
  0 < ν →
    ∀ (c l t : ℝ),
      PDEControl.NS.WeightedPole.gap (ν * l) (ν * t) = ν ^ 2 * PDEControl.NS.WeightedPole.gap l t ∧
        PDEControl.NS.WeightedPole.theta c (ν * l) (ν * t) = PDEControl.NS.WeightedPole.theta (c / ν ^ 8) l t
```

## PDEControl.NS.Oseen.xi

Carleman amplitude

[PDEControl.NS.CarlemanWeights](PDEControl/NS/CarlemanWeights.lean#L16) · def

```lean
@PDEControl.NS.Oseen.xi : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
```

## PDEControl.NS.PrimitiveDerivative.c15_ae_deriv_setIntegral

Identify the derivative of the primitive almost everywhere

[PDEControl.NS.PrimitiveDerivative](PDEControl/NS/PrimitiveDerivative.lean#L41) · theorem

```lean
@PDEControl.NS.PrimitiveDerivative.c15_ae_deriv_setIntegral : ∀ {a b : ℝ},
  a < b →
    ∀ (G : ℝ → ℝ),
      MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        ∀ᵐ (t : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b),
          deriv (fun s => ∫ (r : ℝ) in Set.Ioc a s, G r) t = G t
```

## PDEControl.NS.PrimitiveDerivative.c15_ae_hasDerivAt_setIntegral

Differentiate an indefinite integral almost everywhere

[PDEControl.NS.PrimitiveDerivative](PDEControl/NS/PrimitiveDerivative.lean#L17) · theorem

```lean
@PDEControl.NS.PrimitiveDerivative.c15_ae_hasDerivAt_setIntegral : ∀ {F : Type u_1} [inst : NormedAddCommGroup F]
  [inst_1 : NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ},
  a < b →
    ∀ (G : ℝ → F),
      MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        ∀ᵐ (t : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b),
          HasDerivAt (fun s => ∫ (r : ℝ) in Set.Ioc a s, G r) (G t) t
```

## PDEControl.NS.Resolvent.R

Scalar reciprocal kernel

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L119) · def

```lean
@PDEControl.NS.Resolvent.R : {K : Type u_1} → [inst : TopologicalSpace K] → C(K, ℝ) → ℕ → ℂ → C(K, ℂ)
```

## PDEControl.NS.Resolvent.R_analyticOnNhd

Analyticity on the regular set

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L225) · theorem

```lean
@PDEControl.NS.Resolvent.R_analyticOnNhd : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (n : ℕ), AnalyticOnNhd ℂ (PDEControl.NS.Resolvent.R p n) (PDEControl.NS.Resolvent.regularSet p)
```

## PDEControl.NS.Resolvent.R_apply

Evaluate the reciprocal kernel

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L123) · theorem

```lean
@PDEControl.NS.Resolvent.R_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] (p : C(K, ℝ)) (n : ℕ) (z : ℂ),
  (∀ (x : K), z ≠ ↑(p x)) → ∀ (x : K), (PDEControl.NS.Resolvent.R p n z) x = ↑n.factorial / (z - ↑(p x)) ^ (n + 1)
```

## PDEControl.NS.Resolvent.R_eq_zero_of_pole

Value under the zero convention at a pole

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L133) · theorem

```lean
@PDEControl.NS.Resolvent.R_eq_zero_of_pole : ∀ {K : Type u_1} [inst : TopologicalSpace K] (p : C(K, ℝ)) (n : ℕ) (z : ℂ),
  (∃ x, z = ↑(p x)) → PDEControl.NS.Resolvent.R p n z = 0
```

## PDEControl.NS.Resolvent.R_hasDerivAt

Differentiate the reciprocal kernel

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L191) · theorem

```lean
@PDEControl.NS.Resolvent.R_hasDerivAt : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K] (p : C(K, ℝ))
  (n : ℕ) (z : ℂ),
  (∀ (x : K), z ≠ ↑(p x)) → HasDerivAt (PDEControl.NS.Resolvent.R p n) (-PDEControl.NS.Resolvent.R p (n + 1) z) z
```

## PDEControl.NS.Resolvent.cauchy

Cauchy transform

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L232) · def

```lean
@PDEControl.NS.Resolvent.cauchy : {K : Type u_1} → [inst : TopologicalSpace K] → C(K, ℝ) → (C(K, ℂ) →L[ℂ] ℂ) → ℕ → ℂ → ℂ
```

## PDEControl.NS.Resolvent.cauchy_analyticOnNhd

Analyticity of the Cauchy transform

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L253) · theorem

```lean
@PDEControl.NS.Resolvent.cauchy_analyticOnNhd : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K]
  (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ) (n : ℕ),
  AnalyticOnNhd ℂ (PDEControl.NS.Resolvent.cauchy p L n) (PDEControl.NS.Resolvent.regularSet p)
```

## PDEControl.NS.Resolvent.cauchy_analytic_lower

Analyticity in the lower half-plane

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L280) · theorem

```lean
@PDEControl.NS.Resolvent.cauchy_analytic_lower : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K]
  (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ) (n : ℕ), AnalyticOnNhd ℂ (PDEControl.NS.Resolvent.cauchy p L n) {z | z.im < 0}
```

## PDEControl.NS.Resolvent.cauchy_analytic_upper

Analyticity in the upper half-plane

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L271) · theorem

```lean
@PDEControl.NS.Resolvent.cauchy_analytic_upper : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K]
  (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ) (n : ℕ), AnalyticOnNhd ℂ (PDEControl.NS.Resolvent.cauchy p L n) {z | 0 < z.im}
```

## PDEControl.NS.Resolvent.cauchy_deriv

Formula for the Cauchy derivative

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L246) · theorem

```lean
@PDEControl.NS.Resolvent.cauchy_deriv : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K] (p : C(K, ℝ))
  (L : C(K, ℂ) →L[ℂ] ℂ) (n : ℕ) (z : ℂ),
  (∀ (x : K), z ≠ ↑(p x)) →
    deriv (PDEControl.NS.Resolvent.cauchy p L n) z = -PDEControl.NS.Resolvent.cauchy p L (n + 1) z
```

## PDEControl.NS.Resolvent.cauchy_hasDerivAt

Derivative of the Cauchy transform

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L237) · theorem

```lean
@PDEControl.NS.Resolvent.cauchy_hasDerivAt : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K] (p : C(K, ℝ))
  (L : C(K, ℂ) →L[ℂ] ℂ) (n : ℕ) (z : ℂ),
  (∀ (x : K), z ≠ ↑(p x)) →
    HasDerivAt (PDEControl.NS.Resolvent.cauchy p L n) (-PDEControl.NS.Resolvent.cauchy p L (n + 1) z) z
```

## PDEControl.NS.Resolvent.cauchy_realShift_deriv

Real shift derivative formula

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L312) · theorem

```lean
@PDEControl.NS.Resolvent.cauchy_realShift_deriv : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K]
  (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ) (n : ℕ) (ε w : ℝ),
  ε ≠ 0 →
    deriv (fun t => L (PDEControl.NS.Resolvent.R p n (↑t + ↑ε * Complex.I))) w =
      -L (PDEControl.NS.Resolvent.R p (n + 1) (↑w + ↑ε * Complex.I))
```

## PDEControl.NS.Resolvent.cauchy_realShift_hasDerivAt

Differentiate a real shift

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L289) · theorem

```lean
@PDEControl.NS.Resolvent.cauchy_realShift_hasDerivAt : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K]
  (p : C(K, ℝ)) (L : C(K, ℂ) →L[ℂ] ℂ) (n : ℕ) (ε w : ℝ),
  ε ≠ 0 →
    HasDerivAt (fun t => L (PDEControl.NS.Resolvent.R p n (↑t + ↑ε * Complex.I)))
      (-L (PDEControl.NS.Resolvent.R p (n + 1) (↑w + ↑ε * Complex.I))) w
```

## PDEControl.NS.Resolvent.complexify

Embed a real continuous profile

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L26) · def

```lean
@PDEControl.NS.Resolvent.complexify : {K : Type u_1} → [inst : TopologicalSpace K] → C(K, ℝ) → C(K, ℂ)
```

## PDEControl.NS.Resolvent.complexify_apply

Pointwise complexification

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L32) · theorem

```lean
@PDEControl.NS.Resolvent.complexify_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] (p : C(K, ℝ)) (x : K),
  (PDEControl.NS.Resolvent.complexify p) x = ↑(p x)
```

## PDEControl.NS.Resolvent.denom

Resolvent denominator

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L36) · def

```lean
@PDEControl.NS.Resolvent.denom : {K : Type u_1} → [inst : TopologicalSpace K] → C(K, ℝ) → ℂ → C(K, ℂ)
```

## PDEControl.NS.Resolvent.denom_apply

Evaluate the denominator

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L41) · theorem

```lean
@PDEControl.NS.Resolvent.denom_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] (p : C(K, ℝ)) (z : ℂ) (x : K),
  (PDEControl.NS.Resolvent.denom p z) x = z - ↑(p x)
```

## PDEControl.NS.Resolvent.denom_hasDerivAt

Differentiate the denominator

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L144) · theorem

```lean
@PDEControl.NS.Resolvent.denom_hasDerivAt : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K] (p : C(K, ℝ))
  (z : ℂ), HasDerivAt (PDEControl.NS.Resolvent.denom p) 1 z
```

## PDEControl.NS.Resolvent.denom_isUnit_iff

Characterize invertibility of the denominator

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L81) · theorem

```lean
@PDEControl.NS.Resolvent.denom_isUnit_iff : ∀ {K : Type u_1} [inst : TopologicalSpace K] (p : C(K, ℝ)) (z : ℂ),
  IsUnit (PDEControl.NS.Resolvent.denom p z) ↔ z ∈ PDEControl.NS.Resolvent.regularSet p
```

## PDEControl.NS.Resolvent.isOpen_regularSet

The regular set is open

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L151) · theorem

```lean
@PDEControl.NS.Resolvent.isOpen_regularSet : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K]
  (p : C(K, ℝ)), IsOpen (PDEControl.NS.Resolvent.regularSet p)
```

## PDEControl.NS.Resolvent.regularSet

Regular parameters

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L47) · def

```lean
@PDEControl.NS.Resolvent.regularSet : {K : Type u_1} → [inst : TopologicalSpace K] → C(K, ℝ) → Set ℂ
```

## PDEControl.NS.Resolvent.regular_of_im_ne_zero

Nonreal parameters are regular

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L264) · theorem

```lean
@PDEControl.NS.Resolvent.regular_of_im_ne_zero : ∀ {K : Type u_1} [inst : TopologicalSpace K] (p : C(K, ℝ)) (z : ℂ),
  z.im ≠ 0 → z ∈ PDEControl.NS.Resolvent.regularSet p
```

## PDEControl.NS.Resolvent.resolvent

Resolvent of the profile

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L100) · def

```lean
@PDEControl.NS.Resolvent.resolvent : {K : Type u_1} → [inst : TopologicalSpace K] → C(K, ℝ) → ℂ → C(K, ℂ)
```

## PDEControl.NS.Resolvent.resolvent_apply

Pointwise resolvent formula

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L111) · theorem

```lean
@PDEControl.NS.Resolvent.resolvent_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] (p : C(K, ℝ)) (z : ℂ),
  (∀ (x : K), z ≠ ↑(p x)) → ∀ (x : K), (PDEControl.NS.Resolvent.resolvent p z) x = (z - ↑(p x))⁻¹
```

## PDEControl.NS.Resolvent.resolvent_hasDerivAt

Differentiate the resolvent

[PDEControl.NS.Resolvent](PDEControl/NS/Resolvent.lean#L166) · theorem

```lean
@PDEControl.NS.Resolvent.resolvent_hasDerivAt : ∀ {K : Type u_1} [inst : TopologicalSpace K] [CompactSpace K]
  (p : C(K, ℝ)) (z : ℂ),
  (∀ (x : K), z ≠ ↑(p x)) →
    HasDerivAt (PDEControl.NS.Resolvent.resolvent p) (-PDEControl.NS.Resolvent.resolvent p z ^ 2) z
```

## PDEControl.NS.ScalarTraces.c15_ae_countable_integral_identities

Choose one full measure set for countably many weak identities

[PDEControl.NS.ScalarTraces](PDEControl/NS/ScalarTraces.lean#L49) · theorem

```lean
@PDEControl.NS.ScalarTraces.c15_ae_countable_integral_identities : ∀ {κ : Type u_1} [Countable κ] {a b : ℝ},
  a < b →
    ∀ (A G : κ → ℝ → ℝ),
      (∀ (j : κ), MeasureTheory.IntegrableOn (G j) (Set.Ioc a b) MeasureTheory.MeasureSpace.volume) →
        (∀ (j : κ), ∀ r ∈ Set.Icc a b, A j r - A j a = ∫ (s : ℝ) in Set.Ioc a r, G j s) →
          ∀ᵐ (t : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), ∀ (j : κ), HasDerivAt (A j) (G j t) t
```

## PDEControl.NS.ScalarTraces.c15_ae_hasDerivAt_of_integral_identity

Recover a scalar derivative from an integral identity

[PDEControl.NS.ScalarTraces](PDEControl/NS/ScalarTraces.lean#L18) · theorem

```lean
@PDEControl.NS.ScalarTraces.c15_ae_hasDerivAt_of_integral_identity : ∀ {a b : ℝ},
  a < b →
    ∀ (A G : ℝ → ℝ),
      MeasureTheory.IntegrableOn G (Set.Ioc a b) MeasureTheory.MeasureSpace.volume →
        (∀ r ∈ Set.Icc a b, A r - A a = ∫ (s : ℝ) in Set.Ioc a r, G s) →
          ∀ᵐ (t : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc a b), HasDerivAt A (G t) t
```

## PDEControl.NS.StokesModes.derivEnergy

Time derivative energy

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L215) · def

```lean
@PDEControl.NS.StokesModes.derivEnergy : (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.NS.StokesModes.derivative_memLp_two

Square integrability of the derivative

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L159) · theorem

```lean
@PDEControl.NS.StokesModes.derivative_memLp_two : ∀ {u f : ℝ → ℝ} {b T : ℝ},
  0 ≤ T →
    AbsolutelyContinuousOnInterval u 0 T →
      MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
        (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T), deriv u s + b * u s = f s) →
          MeasureTheory.MemLp (deriv u) 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T))
```

## PDEControl.NS.StokesModes.endpointEnergy

Endpoint energy

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L221) · def

```lean
@PDEControl.NS.StokesModes.endpointEnergy : ℝ → (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.NS.StokesModes.forceEnergy

Forcing energy

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L224) · def

```lean
@PDEControl.NS.StokesModes.forceEnergy : (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.NS.StokesModes.forceEnergy_mono

Monotonicity of forcing energy

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L228) · theorem

```lean
@PDEControl.NS.StokesModes.forceEnergy_mono : ∀ {f : ℝ → ℝ} {t T : ℝ},
  0 ≤ t →
    t ≤ T →
      MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
        PDEControl.NS.StokesModes.forceEnergy f t ≤ PDEControl.NS.StokesModes.forceEnergy f T
```

## PDEControl.NS.StokesModes.operatorEnergy

Operator energy

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L218) · def

```lean
@PDEControl.NS.StokesModes.operatorEnergy : ℝ → (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.NS.StokesModes.scalarSolution

Scalar forced orbit

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L375) · def

```lean
@PDEControl.NS.StokesModes.scalarSolution : ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ
```

## PDEControl.NS.StokesModes.scalarSolution_spec

Verify the scalar solution formula

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L380) · theorem

```lean
@PDEControl.NS.StokesModes.scalarSolution_spec : ∀ (b z T : ℝ) (f : ℝ → ℝ),
  0 ≤ T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      AbsolutelyContinuousOnInterval (PDEControl.NS.StokesModes.scalarSolution b z f) 0 T ∧
        PDEControl.NS.StokesModes.scalarSolution b z f 0 = z ∧
          ∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T),
            deriv (PDEControl.NS.StokesModes.scalarSolution b z f) s +
                b * PDEControl.NS.StokesModes.scalarSolution b z f s =
              f s
```

## PDEControl.NS.StokesModes.scalar_energy_identity

Integrated scalar energy identity

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L177) · theorem

```lean
@PDEControl.NS.StokesModes.scalar_energy_identity : ∀ {u f : ℝ → ℝ} {b T t : ℝ},
  AbsolutelyContinuousOnInterval u 0 T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T), deriv u s + b * u s = f s) →
        0 ≤ t →
          t ≤ T →
            (∫ (s : ℝ) in 0..t, deriv u s ^ 2 + b ^ 2 * u s ^ 2) + b * u t ^ 2 =
              (∫ (s : ℝ) in 0..t, f s ^ 2) + b * u 0 ^ 2
```

## PDEControl.NS.StokesModes.scalar_energy_split

Split scalar energy terms

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L63) · theorem

```lean
@PDEControl.NS.StokesModes.scalar_energy_split : ∀ {u f : ℝ → ℝ} {b T t : ℝ},
  AbsolutelyContinuousOnInterval u 0 T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T), deriv u s + b * u s = f s) →
        0 ≤ t →
          t ≤ T →
            IntervalIntegrable (fun s => deriv u s ^ 2) MeasureTheory.MeasureSpace.volume 0 t ∧
              IntervalIntegrable (fun s => u s ^ 2) MeasureTheory.MeasureSpace.volume 0 t ∧
                ((∫ (s : ℝ) in 0..t, deriv u s ^ 2) + b ^ 2 * ∫ (s : ℝ) in 0..t, u s ^ 2) + b * u t ^ 2 =
                  (∫ (s : ℝ) in 0..t, f s ^ 2) + b * u 0 ^ 2
```

## PDEControl.NS.StokesModes.scalar_exists

Solve a scalar evolution with square integrable forcing

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L465) · theorem

```lean
@PDEControl.NS.StokesModes.scalar_exists : ∀ (b z T : ℝ) (f : ℝ → ℝ),
  0 ≤ T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      ∃ u,
        AbsolutelyContinuousOnInterval u 0 T ∧
          u 0 = z ∧
            MeasureTheory.MemLp (deriv u) 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) ∧
              ∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T), deriv u s + b * u s = f s
```

## PDEControl.NS.StokesModes.spectral_maximal_regularity

Spectral maximal regularity under positive modal rates

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L249) · theorem

```lean
@PDEControl.NS.StokesModes.spectral_maximal_regularity : ∀ {J : Type u_1} (ν T : ℝ) (eig : J → ℝ) (u f : J → ℝ → ℝ),
  0 < ν →
    (∀ (j : J), 0 < eig j) →
      (∀ (j : J), AbsolutelyContinuousOnInterval (u j) 0 T) →
        (∀ (j : J), MeasureTheory.MemLp (f j) 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T))) →
          (∀ (j : J),
              ∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T),
                deriv (u j) s + ν * eig j * u j s = f j s) →
            (Summable fun j => PDEControl.NS.StokesModes.endpointEnergy (eig j) (u j) 0) →
              (Summable fun j => PDEControl.NS.StokesModes.forceEnergy (f j) T) →
                ∀ (t : ℝ),
                  0 ≤ t →
                    t ≤ T →
                      (Summable fun j => PDEControl.NS.StokesModes.derivEnergy (u j) t) ∧
                        (Summable fun j => PDEControl.NS.StokesModes.operatorEnergy (eig j) (u j) t) ∧
                          (Summable fun j => PDEControl.NS.StokesModes.endpointEnergy (eig j) (u j) t) ∧
                            (Summable fun j => PDEControl.NS.StokesModes.forceEnergy (f j) t) ∧
                              ∑' (j : J), PDEControl.NS.StokesModes.derivEnergy (u j) t +
                                      ν ^ 2 * ∑' (j : J), PDEControl.NS.StokesModes.operatorEnergy (eig j) (u j) t +
                                    ν * ∑' (j : J), PDEControl.NS.StokesModes.endpointEnergy (eig j) (u j) t =
                                  ∑' (j : J), PDEControl.NS.StokesModes.forceEnergy (f j) t +
                                    ν * ∑' (j : J), PDEControl.NS.StokesModes.endpointEnergy (eig j) (u j) 0 ∧
                                ∑' (j : J), PDEControl.NS.StokesModes.derivEnergy (u j) t +
                                      ν ^ 2 * ∑' (j : J), PDEControl.NS.StokesModes.operatorEnergy (eig j) (u j) t +
                                    ν * ∑' (j : J), PDEControl.NS.StokesModes.endpointEnergy (eig j) (u j) t ≤
                                  ∑' (j : J), PDEControl.NS.StokesModes.forceEnergy (f j) T +
                                    ν * ∑' (j : J), PDEControl.NS.StokesModes.endpointEnergy (eig j) (u j) 0
```

## PDEControl.NS.StokesModes.square_integrable_of_L2

Integrability of a square from L² membership

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L51) · theorem

```lean
@PDEControl.NS.StokesModes.square_integrable_of_L2 : ∀ {f : ℝ → ℝ} {T : ℝ},
  0 ≤ T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      IntervalIntegrable (fun s => f s ^ 2) MeasureTheory.MeasureSpace.volume 0 T
```

## PDEControl.NS.StokesModes.stokes_mode_identity

Energy identity for a Stokes mode

[PDEControl.NS.StokesModes](PDEControl/NS/StokesModes.lean#L195) · theorem

```lean
@PDEControl.NS.StokesModes.stokes_mode_identity : ∀ {u f : ℝ → ℝ} {ν eig T t : ℝ},
  AbsolutelyContinuousOnInterval u 0 T →
    MeasureTheory.MemLp f 2 (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T)) →
      (∀ᵐ (s : ℝ) ∂MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 T), deriv u s + ν * eig * u s = f s) →
        0 ≤ t →
          t ≤ T →
            (∫ (s : ℝ) in 0..t, deriv u s ^ 2 + ν ^ 2 * eig ^ 2 * u s ^ 2) + ν * eig * u t ^ 2 =
              (∫ (s : ℝ) in 0..t, f s ^ 2) + ν * eig * u 0 ^ 2
```

## PDEControl.NS.SupportLaplace.kernel

Laplace integrand

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L100) · def

```lean
@PDEControl.NS.SupportLaplace.kernel : (ℝ → ℂ) → ℂ → ℝ → ℂ
```

## PDEControl.NS.SupportLaplace.kernelDeriv

Derivative integrand

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L103) · def

```lean
@PDEControl.NS.SupportLaplace.kernelDeriv : (ℝ → ℂ) → ℂ → ℝ → ℂ
```

## PDEControl.NS.SupportLaplace.kernelDeriv_continuous

Continuity of the derivative kernel

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L129) · theorem

```lean
@PDEControl.NS.SupportLaplace.kernelDeriv_continuous : ∀ (f : ℝ → ℂ),
  Continuous f → ∀ (z : ℂ), Continuous (PDEControl.NS.SupportLaplace.kernelDeriv f z)
```

## PDEControl.NS.SupportLaplace.kernelDeriv_norm

Norm formula for its derivative

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L142) · theorem

```lean
@PDEControl.NS.SupportLaplace.kernelDeriv_norm : ∀ (f : ℝ → ℂ) (z : ℂ) {s : ℝ},
  0 ≤ s → ‖PDEControl.NS.SupportLaplace.kernelDeriv f z s‖ = s * ‖PDEControl.NS.SupportLaplace.kernel f z s‖
```

## PDEControl.NS.SupportLaplace.kernel_bounds

Common bounds for differentiation

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L147) · theorem

```lean
@PDEControl.NS.SupportLaplace.kernel_bounds : ∀ (f : ℝ → ℂ) {C h a : ℝ} {m : ℕ},
  0 ≤ C →
    (∀ (s : ℝ), 0 ≤ s → ‖f s‖ ≤ C * (1 + s) ^ m * Real.exp (h * s)) →
      ∀ {z : ℂ} {s : ℝ},
        0 ≤ s →
          h + a ≤ z.re →
            ‖PDEControl.NS.SupportLaplace.kernel f z s‖ ≤ PDEControl.NS.SupportLaplace.majorant C a m s ∧
              ‖PDEControl.NS.SupportLaplace.kernelDeriv f z s‖ ≤ PDEControl.NS.SupportLaplace.majorant C a m s
```

## PDEControl.NS.SupportLaplace.kernel_continuous

Continuity of the kernel

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L121) · theorem

```lean
@PDEControl.NS.SupportLaplace.kernel_continuous : ∀ (f : ℝ → ℂ),
  Continuous f → ∀ (z : ℂ), Continuous (PDEControl.NS.SupportLaplace.kernel f z)
```

## PDEControl.NS.SupportLaplace.kernel_hasDerivAt

Differentiate the kernel in its complex parameter

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L109) · theorem

```lean
@PDEControl.NS.SupportLaplace.kernel_hasDerivAt : ∀ (f : ℝ → ℂ) (s : ℝ) (z : ℂ),
  HasDerivAt (fun w => PDEControl.NS.SupportLaplace.kernel f w s) (PDEControl.NS.SupportLaplace.kernelDeriv f z s) z
```

## PDEControl.NS.SupportLaplace.kernel_norm

Norm formula for the kernel

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L135) · theorem

```lean
@PDEControl.NS.SupportLaplace.kernel_norm : ∀ (f : ℝ → ℂ) (z : ℂ) (s : ℝ),
  ‖PDEControl.NS.SupportLaplace.kernel f z s‖ = Real.exp (-s * z.re) * ‖f s‖
```

## PDEControl.NS.SupportLaplace.laplace

One-sided Laplace transform

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L106) · def

```lean
@PDEControl.NS.SupportLaplace.laplace : (ℝ → ℂ) → ℂ → ℂ
```

## PDEControl.NS.SupportLaplace.laplace_analytic

Analyticity to the right of the exponential growth rate

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L293) · theorem

```lean
@PDEControl.NS.SupportLaplace.laplace_analytic : ∀ (f : ℝ → ℂ),
  Continuous f →
    ∀ (C h : ℝ) (m : ℕ),
      (∀ (s : ℝ), 0 ≤ s → ‖f s‖ ≤ C * (1 + s) ^ m * Real.exp (h * s)) →
        AnalyticOnNhd ℂ (PDEControl.NS.SupportLaplace.laplace f) {z | h < z.re}
```

## PDEControl.NS.SupportLaplace.laplace_differentiation

Differentiate under the Laplace integral

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L198) · theorem

```lean
@PDEControl.NS.SupportLaplace.laplace_differentiation : ∀ (f : ℝ → ℂ),
  Continuous f →
    ∀ (C h : ℝ) (m : ℕ),
      (∀ (s : ℝ), 0 ≤ s → ‖f s‖ ≤ C * (1 + s) ^ m * Real.exp (h * s)) →
        ∀ (z : ℂ),
          h < z.re →
            MeasureTheory.IntegrableOn (PDEControl.NS.SupportLaplace.kernel f z) (Set.Ioi 0)
                MeasureTheory.MeasureSpace.volume ∧
              MeasureTheory.IntegrableOn (PDEControl.NS.SupportLaplace.kernelDeriv f z) (Set.Ioi 0)
                  MeasureTheory.MeasureSpace.volume ∧
                HasDerivAt (PDEControl.NS.SupportLaplace.laplace f)
                  (∫ (s : ℝ) in Set.Ioi 0, PDEControl.NS.SupportLaplace.kernelDeriv f z s) z
```

## PDEControl.NS.SupportLaplace.laplace_hasDerivAt

Derivative of the Laplace transform

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L279) · theorem

```lean
@PDEControl.NS.SupportLaplace.laplace_hasDerivAt : ∀ (f : ℝ → ℂ),
  Continuous f →
    ∀ (C h : ℝ) (m : ℕ),
      (∀ (s : ℝ), 0 ≤ s → ‖f s‖ ≤ C * (1 + s) ^ m * Real.exp (h * s)) →
        ∀ (z : ℂ),
          h < z.re →
            HasDerivAt (fun w => ∫ (s : ℝ) in Set.Ioi 0, Complex.exp (-↑s * w) * f s)
              (∫ (s : ℝ) in Set.Ioi 0, -↑s * (Complex.exp (-↑s * z) * f s)) z
```

## PDEControl.NS.SupportLaplace.majorant

Majorant for the Laplace integrand

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L90) · def

```lean
@PDEControl.NS.SupportLaplace.majorant : ℝ → ℝ → ℕ → ℝ → ℝ
```

## PDEControl.NS.SupportLaplace.majorant_integrable

Integrability of the majorant

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L93) · theorem

```lean
@PDEControl.NS.SupportLaplace.majorant_integrable : ∀ (C a : ℝ) (m : ℕ),
  0 < a →
    MeasureTheory.Integrable (PDEControl.NS.SupportLaplace.majorant C a m) PDEControl.NS.SupportLaplace.positiveMeasure
```

## PDEControl.NS.SupportLaplace.polynomialExp_integrable

Integrability of a polynomial times a decaying exponential

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L33) · theorem

```lean
@PDEControl.NS.SupportLaplace.polynomialExp_integrable : ∀ (a : ℝ),
  0 < a →
    ∀ (n : ℕ),
      MeasureTheory.Integrable (fun s => (1 + s) ^ n * Real.exp (-a * s)) PDEControl.NS.SupportLaplace.positiveMeasure
```

## PDEControl.NS.SupportLaplace.positiveMeasure

Lebesgue measure restricted to positive times

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L26) · def

```lean
@PDEControl.NS.SupportLaplace.positiveMeasure : MeasureTheory.Measure ℝ
```

## PDEControl.NS.SupportLaplace.tiltConstant

Growth constant for a tilt

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L315) · def

```lean
@PDEControl.NS.SupportLaplace.tiltConstant : {E : Type u_1} → [NormedAddCommGroup E] → ℝ → ℝ → ℕ → E → ℝ
```

## PDEControl.NS.SupportLaplace.tilted_growth

Growth bound along a tilted path

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L318) · theorem

```lean
@PDEControl.NS.SupportLaplace.tilted_growth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (L : E → ℂ) (C h : ℝ) (m : ℕ),
  0 ≤ C →
    0 ≤ h →
      (∀ (v : E), ‖L v‖ ≤ C * (1 + ‖v‖) ^ m * Real.exp (h * ‖v‖)) →
        ∀ (θ ζ : E),
          ‖θ‖ = 1 →
            ∀ (s : ℝ),
              0 ≤ s →
                ‖L (s • θ + ζ)‖ ≤ PDEControl.NS.SupportLaplace.tiltConstant C h m ζ * (1 + s) ^ m * Real.exp (h * s)
```

## PDEControl.NS.SupportLaplace.tilted_laplace_analytic

Analyticity of the tilted transform

[PDEControl.NS.Laplace](PDEControl/NS/Laplace.lean#L354) · theorem

```lean
@PDEControl.NS.SupportLaplace.tilted_laplace_analytic : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (L : E → ℂ),
  Continuous L →
    ∀ (C h : ℝ) (m : ℕ),
      0 ≤ C →
        0 ≤ h →
          (∀ (v : E), ‖L v‖ ≤ C * (1 + ‖v‖) ^ m * Real.exp (h * ‖v‖)) →
            ∀ (θ ζ : E),
              ‖θ‖ = 1 →
                AnalyticOnNhd ℂ (fun z => ∫ (s : ℝ) in Set.Ioi 0, Complex.exp (-↑s * z) * L (s • θ + ζ)) {z | h < z.re}
```

## PDEControl.NS.TestFunctions.d20Test

Time test function

[PDEControl.NS.TestFunctions](PDEControl/NS/TestFunctions.lean#L15) · def

```lean
@PDEControl.NS.TestFunctions.d20Test : ℝ → ℝ → (ℝ → ℝ) → Prop
```

## PDEControl.NS.TestFunctions.d20_test_endpoints

Zero endpoint values

[PDEControl.NS.TestFunctions](PDEControl/NS/TestFunctions.lean#L24) · theorem

```lean
@PDEControl.NS.TestFunctions.d20_test_endpoints : ∀ {a b : ℝ} {φ : ℝ → ℝ},
  PDEControl.NS.TestFunctions.d20Test a b φ → φ a = 0 ∧ φ b = 0
```

## PDEControl.NS.TestFunctions.d20_test_integrable

Integrability of the test function

[PDEControl.NS.TestFunctions](PDEControl/NS/TestFunctions.lean#L30) · theorem

```lean
@PDEControl.NS.TestFunctions.d20_test_integrable : ∀ {a b : ℝ} {φ : ℝ → ℝ},
  PDEControl.NS.TestFunctions.d20Test a b φ → MeasureTheory.Integrable φ MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.TestFunctions.d20_test_pair_integrable

Integrability of the tested pairing

[PDEControl.NS.TestFunctions](PDEControl/NS/TestFunctions.lean#L36) · theorem

```lean
@PDEControl.NS.TestFunctions.d20_test_pair_integrable : ∀ {a b : ℝ} {w ψ : ℝ → ℝ},
  a ≤ b →
    ContinuousOn w (Set.Icc a b) →
      PDEControl.NS.TestFunctions.d20Test a b ψ →
        MeasureTheory.Integrable (fun x => w x * ψ x) MeasureTheory.MeasureSpace.volume
```

## PDEControl.NS.TestFunctions.d20_test_pair_interval_eq_global

Replace an interval integral by the global pairing

[PDEControl.NS.TestFunctions](PDEControl/NS/TestFunctions.lean#L47) · theorem

```lean
@PDEControl.NS.TestFunctions.d20_test_pair_interval_eq_global : ∀ {a b : ℝ} {w ψ : ℝ → ℝ},
  PDEControl.NS.TestFunctions.d20Test a b ψ → ∫ (x : ℝ) in a..b, w x * ψ x = ∫ (x : ℝ), w x * ψ x
```

## PDEControl.NS.TestFunctions.d20_test_zero_outside

Vanishing outside the time window

[PDEControl.NS.TestFunctions](PDEControl/NS/TestFunctions.lean#L18) · theorem

```lean
@PDEControl.NS.TestFunctions.d20_test_zero_outside : ∀ {a b : ℝ} {φ : ℝ → ℝ},
  PDEControl.NS.TestFunctions.d20Test a b φ → ∀ {x : ℝ}, x ∉ Set.Ioo a b → φ x = 0
```

## PDEControl.NS.TimeDilationTrace.iteratedDerivWithin_comp_mul_right

Transport iterated derivatives under dilation

[PDEControl.NS.TimeDilationTrace](PDEControl/NS/TimeDilationTrace.lean#L28) · theorem

```lean
@PDEControl.NS.TimeDilationTrace.iteratedDerivWithin_comp_mul_right : ∀ {V : Type u_1} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] {s : Set ℝ},
  UniqueDiffOn ℝ s →
    ∀ {c x : ℝ} (hc : c ≠ 0),
      x * c ∈ s →
        ∀ (f : ℝ → V) (k : ℕ),
          iteratedDerivWithin k (fun y => f (y * c)) (⇑(PDEControl.NS.TimeDilationTrace.scalarDilation c hc) ⁻¹' s) x =
            c ^ k • iteratedDerivWithin k f s (x * c)
```

## PDEControl.NS.TimeDilationTrace.scalarDilation

Scalar time dilation as a linear equivalence

[PDEControl.NS.TimeDilationTrace](PDEControl/NS/TimeDilationTrace.lean#L19) · def

```lean
@PDEControl.NS.TimeDilationTrace.scalarDilation : (c : ℝ) → c ≠ 0 → ℝ ≃L[ℝ] ℝ
```

## PDEControl.NS.TimeDilationTrace.timeDilationTrace

Recover one-sided trace derivatives by time scaling

[PDEControl.NS.TimeDilationTrace](PDEControl/NS/TimeDilationTrace.lean#L70) · theorem

```lean
@PDEControl.NS.TimeDilationTrace.timeDilationTrace : ∀ {E : Type u_1} {V : Type u_2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup V] [inst_3 : NormedSpace ℝ V] {n : ℕ} {a b T : ℝ},
  0 < a →
    a < 1 →
      1 < b →
        ∀ (ev : ℝ → E →L[ℝ] V) (u : ℝ → E) (w : ℝ → V),
          ContDiffOn ℝ (↑n) u (Set.Ioo a b) →
            (∀ {t r : ℝ}, 0 < t → t ≤ T → a < r → r ≤ 1 → (ev t) (u r) = w (r * t)) →
              ∀ {t : ℝ},
                0 < t → t ≤ T → ∀ k ≤ n, t ^ k • iteratedDerivWithin k w (Set.Iic t) t = (ev t) (iteratedDeriv k u 1)
```

## PDEControl.NS.TraceRank.four_trace_combination

Combine four traces subject to three constraints

[PDEControl.NS.TraceRank](PDEControl/NS/TraceRank.lean#L56) · theorem

```lean
@PDEControl.NS.TraceRank.four_trace_combination : ∀ {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3}
  [inst : NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [inst_2 : AddCommGroup E] [inst_3 : Module 𝕜 E]
  [inst_4 : AddCommGroup F] [inst_5 : Module 𝕜 F] [inst_6 : TopologicalSpace F] [inst_7 : IsTopologicalAddGroup F]
  [inst_8 : ContinuousSMul 𝕜 F] (P : E →ₗ[𝕜] F) (M : E →ₗ[𝕜] Fin 3 → 𝕜) (v : Fin 4 → F),
  (∀ (i : Fin 4), v i ∈ P.range.topologicalClosure) →
    LinearIndependent 𝕜 v → ∃ a, ∑ i, a i • v i ≠ 0 ∧ ∑ i, a i • v i ∈ PDEControl.NS.TraceRank.traceKernel P M
```

## PDEControl.NS.TraceRank.traceKernel

Closure of traces satisfying moment constraints

[PDEControl.NS.TraceRank](PDEControl/NS/TraceRank.lean#L19) · def

```lean
@PDEControl.NS.TraceRank.traceKernel : {𝕜 : Type u_1} →
  {E : Type u_2} →
    {F : Type u_3} →
      [inst : NontriviallyNormedField 𝕜] →
        [inst_1 : AddCommGroup E] →
          [inst_2 : Module 𝕜 E] →
            [inst_3 : AddCommGroup F] →
              [inst_4 : Module 𝕜 F] →
                [inst_5 : TopologicalSpace F] →
                  [IsTopologicalAddGroup F] →
                    [ContinuousSMul 𝕜 F] → {n : ℕ} → (E →ₗ[𝕜] F) → (E →ₗ[𝕜] Fin n → 𝕜) → Submodule 𝕜 F
```

## PDEControl.NS.TraceRank.trace_codimension

Finite codimension bound for constrained traces

[PDEControl.NS.TraceRank](PDEControl/NS/TraceRank.lean#L22) · theorem

```lean
@PDEControl.NS.TraceRank.trace_codimension : ∀ {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3}
  [inst : NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [inst_2 : AddCommGroup E] [inst_3 : Module 𝕜 E]
  [inst_4 : AddCommGroup F] [inst_5 : Module 𝕜 F] [inst_6 : TopologicalSpace F] [inst_7 : IsTopologicalAddGroup F]
  [inst_8 : ContinuousSMul 𝕜 F] {n : ℕ} (P : E →ₗ[𝕜] F) (M : E →ₗ[𝕜] Fin n → 𝕜),
  PDEControl.NS.TraceRank.traceKernel P M ≤ P.range.topologicalClosure ∧
    FiniteDimensional 𝕜 ↥(Submodule.map (PDEControl.NS.TraceRank.traceKernel P M).mkQ P.range.topologicalClosure) ∧
      Module.finrank 𝕜 ↥(Submodule.map (PDEControl.NS.TraceRank.traceKernel P M).mkQ P.range.topologicalClosure) ≤ n
```

## PDEControl.NS.VerticalIteration.raise_weight

Increase the weight

[PDEControl.NS.VerticalIteration](PDEControl/NS/VerticalIteration.lean#L31) · theorem

```lean
@PDEControl.NS.VerticalIteration.raise_weight : ∀ {ι : Type u_1} {X : ι → ℕ → ℕ → ℝ} {M : ι → ℝ} {m : ℕ},
  (∀ (i : ι) (l n : ℕ), 0 ≤ X i l n) →
    (∀ (i : ι) (l : ℕ), X i l m ≤ M i) →
      (∀ (l n : ℕ), ∃ C, 0 < C ∧ ∀ (i : ι), X i l n ≤ X i l (n + 1) + C * X i l 0) →
        (∀ (l n : ℕ), ∃ C, 0 < C ∧ ∀ (i : ι), X i l n ≤ C * (X i l (n + 1) + X i (l + 1) n)) →
          ∀ (l n : ℕ), n ≤ m → ∃ K, 0 < K ∧ ∀ (i : ι), X i l n ≤ K * (M i + X i (l + 1) 0)
```

## PDEControl.NS.VerticalIteration.same_weight

Compare matching weights

[PDEControl.NS.VerticalIteration](PDEControl/NS/VerticalIteration.lean#L15) · theorem

```lean
@PDEControl.NS.VerticalIteration.same_weight : ∀ {ι : Type u_1} {X : ι → ℕ → ℕ → ℝ} {M : ι → ℝ} {m : ℕ},
  (∀ (i : ι) (l n : ℕ), 0 ≤ X i l n) →
    (∀ (i : ι) (l : ℕ), X i l m ≤ M i) →
      (∀ (l n : ℕ), ∃ C, 0 < C ∧ ∀ (i : ι), X i l n ≤ X i l (n + 1) + C * X i l 0) →
        ∀ (l n : ℕ), n ≤ m → ∃ K, 0 < K ∧ ∀ (i : ι), X i l n ≤ M i + K * X i l 0
```

## PDEControl.NS.VerticalIteration.wall_iteration

Eliminate terms in the wall estimate

[PDEControl.NS.VerticalIteration](PDEControl/NS/VerticalIteration.lean#L55) · theorem

```lean
@PDEControl.NS.VerticalIteration.wall_iteration : ∀ {ι : Type u_1} {X : ι → ℕ → ℕ → ℝ} {M : ι → ℝ} {m : ℕ},
  (∀ (i : ι) (l n : ℕ), 0 ≤ X i l n) →
    (∀ (i : ι) (l : ℕ), X i l m ≤ M i) →
      (∀ (l n : ℕ), ∃ C, 0 < C ∧ ∀ (i : ι), X i l n ≤ X i l (n + 1) + C * X i l 0) →
        (∀ (l n : ℕ), ∃ C, 0 < C ∧ ∀ (i : ι), X i l n ≤ C * (X i l (n + 1) + X i (l + 1) n)) →
          ∀ (N : ℕ), ∃ K, 0 < K ∧ ∀ (i : ι), X i 0 0 ≤ K * (M i + X i N 0)
```

## PDEControl.NS.Wave.complexify

Complexification of a real profile

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L32) · def

```lean
@PDEControl.NS.Wave.complexify : {K : Type u_1} → [inst : TopologicalSpace K] → C(K, ℝ) → C(K, ℂ)
```

## PDEControl.NS.Wave.complexify_apply

Pointwise complexification

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L38) · theorem

```lean
@PDEControl.NS.Wave.complexify_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] (p : C(K, ℝ)) (x : K),
  (PDEControl.NS.Wave.complexify p) x = ↑(p x)
```

## PDEControl.NS.Wave.entire_eq_zero_of_real

Uniqueness of an entire function from real zeros

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L251) · theorem

```lean
@PDEControl.NS.Wave.entire_eq_zero_of_real : ∀ {F : ℂ → ℂ},
  AnalyticOnNhd ℂ F Set.univ → (∀ (s : ℝ), F ↑s = 0) → ∀ (z : ℂ), F z = 0
```

## PDEControl.NS.Wave.functional_two_wave_entire_left

Analytic dependence on the first parameter

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L129) · theorem

```lean
@PDEControl.NS.Wave.functional_two_wave_entire_left : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] (p q : C(K, ℝ)) (g : C(K, ℂ)) (L : C(K, ℂ) →L[ℂ] ℂ) (w : ℂ),
  AnalyticOnNhd ℂ (fun z => L (g * PDEControl.NS.Wave.wave p z * PDEControl.NS.Wave.wave q w)) Set.univ
```

## PDEControl.NS.Wave.functional_two_wave_entire_right

Analytic dependence on the second parameter

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L137) · theorem

```lean
@PDEControl.NS.Wave.functional_two_wave_entire_right : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] (p q : C(K, ℝ)) (g : C(K, ℂ)) (L : C(K, ℂ) →L[ℂ] ℂ) (z : ℂ),
  AnalyticOnNhd ℂ (fun w => L (g * PDEControl.NS.Wave.wave p z * PDEControl.NS.Wave.wave q w)) Set.univ
```

## PDEControl.NS.Wave.functional_two_wave_eq_zero_of_real

Two-wave functional vanishes by real-axis uniqueness

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L327) · theorem

```lean
@PDEControl.NS.Wave.functional_two_wave_eq_zero_of_real : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] (p q : C(K, ℝ)) (g : C(K, ℂ)) (L : C(K, ℂ) →L[ℂ] ℂ),
  (∀ (s t : ℝ), L (g * PDEControl.NS.Wave.wave p ↑s * PDEControl.NS.Wave.wave q ↑t) = 0) →
    ∀ (z w : ℂ), L (g * PDEControl.NS.Wave.wave p z * PDEControl.NS.Wave.wave q w) = 0
```

## PDEControl.NS.Wave.functional_wave_entire

Entire scalar functional of a wave

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L121) · theorem

```lean
@PDEControl.NS.Wave.functional_wave_entire : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (g : C(K, ℂ)) (L : C(K, ℂ) →L[ℂ] ℂ),
  AnalyticOnNhd ℂ (fun z => L (g * PDEControl.NS.Wave.wave p z)) Set.univ
```

## PDEControl.NS.Wave.functional_wave_norm_le

Exponential bound after applying a functional

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L195) · theorem

```lean
@PDEControl.NS.Wave.functional_wave_norm_le : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (g : C(K, ℂ)) (L : C(K, ℂ) →L[ℂ] ℂ) (s R : ℝ),
  0 ≤ s → (∀ (x : K), p x ≤ R) → ‖L (g * PDEControl.NS.Wave.wave p ↑s)‖ ≤ ‖L‖ * ‖g‖ * Real.exp (s * R)
```

## PDEControl.NS.Wave.norm_wave_apply

Pointwise norm formula

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L148) · theorem

```lean
@PDEControl.NS.Wave.norm_wave_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (z : ℂ) (x : K), ‖(PDEControl.NS.Wave.wave p z) x‖ = Real.exp (z.re * p x)
```

## PDEControl.NS.Wave.polynomialWaveSum

Polynomial wave combination

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L272) · def

```lean
@PDEControl.NS.Wave.polynomialWaveSum : {K : Type u_1} →
  [inst : TopologicalSpace K] →
    [CompactSpace K] →
      {ι : Type u_2} → Finset ι → (ι → Polynomial ℂ) → (ι → C(K, ℝ)) → (ι → C(K, ℂ)) → (ι → C(K, ℂ) →L[ℂ] ℂ) → ℂ → ℂ
```

## PDEControl.NS.Wave.polynomialWaveSum_entire

Entire polynomial wave combination

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L281) · theorem

```lean
@PDEControl.NS.Wave.polynomialWaveSum_entire : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  {ι : Type u_2} (S : Finset ι) (P : ι → Polynomial ℂ) (p : ι → C(K, ℝ)) (g : ι → C(K, ℂ)) (L : ι → C(K, ℂ) →L[ℂ] ℂ),
  AnalyticOnNhd ℂ (PDEControl.NS.Wave.polynomialWaveSum S P p g L) Set.univ
```

## PDEControl.NS.Wave.polynomialWaveSum_eq_zero_of_real

Uniqueness from real values for wave combinations

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L295) · theorem

```lean
@PDEControl.NS.Wave.polynomialWaveSum_eq_zero_of_real : ∀ {K : Type u_1} [inst : TopologicalSpace K]
  [inst_1 : CompactSpace K] {ι : Type u_2} (S : Finset ι) (P : ι → Polynomial ℂ) (p : ι → C(K, ℝ)) (g : ι → C(K, ℂ))
  (L : ι → C(K, ℂ) →L[ℂ] ℂ),
  (∀ (s : ℝ), PDEControl.NS.Wave.polynomialWaveSum S P p g L ↑s = 0) →
    ∀ (z : ℂ), PDEControl.NS.Wave.polynomialWaveSum S P p g L z = 0
```

## PDEControl.NS.Wave.separately_entire_eq_zero_of_real

Two-variable uniqueness by separate analyticity

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L311) · theorem

```lean
@PDEControl.NS.Wave.separately_entire_eq_zero_of_real : ∀ (F : ℂ → ℂ → ℂ),
  (∀ (w : ℂ), AnalyticOnNhd ℂ (fun z => F z w) Set.univ) →
    (∀ (z : ℂ), AnalyticOnNhd ℂ (F z) Set.univ) → (∀ (s t : ℝ), F ↑s ↑t = 0) → ∀ (z w : ℂ), F z w = 0
```

## PDEControl.NS.Wave.wave

Exponential wave

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L42) · def

```lean
@PDEControl.NS.Wave.wave : {K : Type u_1} → [inst : TopologicalSpace K] → [CompactSpace K] → C(K, ℝ) → ℂ → C(K, ℂ)
```

## PDEControl.NS.Wave.wave_add

Wave addition law

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L64) · theorem

```lean
@PDEControl.NS.Wave.wave_add : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] (p : C(K, ℝ))
  (z w : ℂ), PDEControl.NS.Wave.wave p (z + w) = PDEControl.NS.Wave.wave p z * PDEControl.NS.Wave.wave p w
```

## PDEControl.NS.Wave.wave_add_profile

Wave of a sum of profiles

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L70) · theorem

```lean
@PDEControl.NS.Wave.wave_add_profile : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p q : C(K, ℝ)) (z : ℂ), PDEControl.NS.Wave.wave (p + q) z = PDEControl.NS.Wave.wave p z * PDEControl.NS.Wave.wave q z
```

## PDEControl.NS.Wave.wave_analyticAt

Analyticity at a parameter

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L81) · theorem

```lean
@PDEControl.NS.Wave.wave_analyticAt : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (z : ℂ), AnalyticAt ℂ (PDEControl.NS.Wave.wave p) z
```

## PDEControl.NS.Wave.wave_apply

Pointwise wave formula

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L46) · theorem

```lean
@PDEControl.NS.Wave.wave_apply : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] (p : C(K, ℝ))
  (z : ℂ) (x : K), (PDEControl.NS.Wave.wave p z) x = Complex.exp (z * ↑(p x))
```

## PDEControl.NS.Wave.wave_continuous

Continuity of the wave

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L103) · theorem

```lean
@PDEControl.NS.Wave.wave_continuous : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)), Continuous (PDEControl.NS.Wave.wave p)
```

## PDEControl.NS.Wave.wave_entire

The wave is entire

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L99) · theorem

```lean
@PDEControl.NS.Wave.wave_entire : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] (p : C(K, ℝ)),
  AnalyticOnNhd ℂ (PDEControl.NS.Wave.wave p) Set.univ
```

## PDEControl.NS.Wave.wave_norm_apply_of_re_zero

Unit modulus for imaginary parameters

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L175) · theorem

```lean
@PDEControl.NS.Wave.wave_norm_apply_of_re_zero : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (z : ℂ), z.re = 0 → ∀ (x : K), ‖(PDEControl.NS.Wave.wave p z) x‖ = 1
```

## PDEControl.NS.Wave.wave_norm_le

Uniform wave bound

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L155) · theorem

```lean
@PDEControl.NS.Wave.wave_norm_le : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] (p : C(K, ℝ))
  (z : ℂ) (R : ℝ), 0 ≤ z.re → (∀ (x : K), p x ≤ R) → ‖PDEControl.NS.Wave.wave p z‖ ≤ Real.exp (z.re * R)
```

## PDEControl.NS.Wave.wave_norm_le_imag

Bound on the imaginary axis

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L189) · theorem

```lean
@PDEControl.NS.Wave.wave_norm_le_imag : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (s : ℝ), ‖PDEControl.NS.Wave.wave p (↑s * Complex.I)‖ ≤ 1
```

## PDEControl.NS.Wave.wave_norm_le_of_re_zero

Bound for zero real part

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L181) · theorem

```lean
@PDEControl.NS.Wave.wave_norm_le_of_re_zero : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (z : ℂ), z.re = 0 → ‖PDEControl.NS.Wave.wave p z‖ ≤ 1
```

## PDEControl.NS.Wave.wave_norm_le_real

Bound on the real axis

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L166) · theorem

```lean
@PDEControl.NS.Wave.wave_norm_le_real : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (s R : ℝ), 0 ≤ s → (∀ (x : K), p x ≤ R) → ‖PDEControl.NS.Wave.wave p ↑s‖ ≤ Real.exp (s * R)
```

## PDEControl.NS.Wave.wave_zero

Wave at parameter zero

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L59) · theorem

```lean
@PDEControl.NS.Wave.wave_zero : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K] (p : C(K, ℝ)),
  PDEControl.NS.Wave.wave p 0 = 1
```

## PDEControl.NS.Wave.weighted_wave_entire

Entire dependence with a fixed weight

[PDEControl.NS.Wave](PDEControl/NS/Wave.lean#L113) · theorem

```lean
@PDEControl.NS.Wave.weighted_wave_entire : ∀ {K : Type u_1} [inst : TopologicalSpace K] [inst_1 : CompactSpace K]
  (p : C(K, ℝ)) (g : C(K, ℂ)), AnalyticOnNhd ℂ (fun z => g * PDEControl.NS.Wave.wave p z) Set.univ
```

## PDEControl.NS.WeightedPole.exterior_jets

Vanishing exterior derivatives

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L157) · theorem

```lean
@PDEControl.NS.WeightedPole.exterior_jets : ∀ {f : ℝ → ℝ} {l : ℝ},
  ContDiff ℝ (↑⊤) f → (∀ t ∉ Set.Ioo 0 l, f t = 0) → ∀ (m : ℕ) {t : ℝ}, t ∉ Set.Ioo 0 l → iteratedDeriv m f t = 0
```

## PDEControl.NS.WeightedPole.gap

Time gap t times the remaining time

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L25) · def

```lean
@PDEControl.NS.WeightedPole.gap : ℝ → ℝ → ℝ
```

## PDEControl.NS.WeightedPole.gap_hasDerivAt

Differentiate the time gap

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L76) · theorem

```lean
@PDEControl.NS.WeightedPole.gap_hasDerivAt : ∀ (l t : ℝ), HasDerivAt (PDEControl.NS.WeightedPole.gap l) (l - 2 * t) t
```

## PDEControl.NS.WeightedPole.gap_le

Upper bound on the gap

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L57) · theorem

```lean
@PDEControl.NS.WeightedPole.gap_le : ∀ {l t : ℝ}, 0 < l → t ∈ Set.Ioo 0 l → PDEControl.NS.WeightedPole.gap l t ≤ l ^ 2
```

## PDEControl.NS.WeightedPole.gap_pos_iff

Positive gap characterizes the open interval

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L40) · theorem

```lean
@PDEControl.NS.WeightedPole.gap_pos_iff : ∀ {l t : ℝ},
  0 < l → (0 < PDEControl.NS.WeightedPole.gap l t ↔ t ∈ Set.Ioo 0 l)
```

## PDEControl.NS.WeightedPole.inv_pow_theta_absorb

Absorb an inverse power with exponential slack

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L71) · theorem

```lean
@PDEControl.NS.WeightedPole.inv_pow_theta_absorb : ∀ {a l : ℝ},
  0 < a →
    0 < l →
      ∀ (c : ℝ) (n : ℕ) (t : ℝ),
        |(PDEControl.NS.WeightedPole.gap l t)⁻¹ ^ n * PDEControl.NS.WeightedPole.theta (c + a) l t| ≤
          PDEControl.NS.WeightedPole.poleConstant a l n * PDEControl.NS.WeightedPole.theta c l t
```

## PDEControl.NS.WeightedPole.logSlope

Logarithmic slope of the cutoff

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L38) · def

```lean
@PDEControl.NS.WeightedPole.logSlope : ℝ → ℝ → ℝ → ℝ
```

## PDEControl.NS.WeightedPole.log_theta_deriv

Logarithmic derivative formula

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L99) · theorem

```lean
@PDEControl.NS.WeightedPole.log_theta_deriv : ∀ (c : ℝ) {l t : ℝ},
  0 < l →
    t ∈ Set.Ioo 0 l →
      deriv (fun r => Real.log (PDEControl.NS.WeightedPole.theta c l r)) t = PDEControl.NS.WeightedPole.logSlope c l t
```

## PDEControl.NS.WeightedPole.log_theta_hasDerivAt

Derivative of the log cutoff

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L93) · theorem

```lean
@PDEControl.NS.WeightedPole.log_theta_hasDerivAt : ∀ (c : ℝ) {l t : ℝ},
  0 < l →
    t ∈ Set.Ioo 0 l →
      HasDerivAt (fun r => Real.log (PDEControl.NS.WeightedPole.theta c l r))
        (PDEControl.NS.WeightedPole.logSlope c l t) t
```

## PDEControl.NS.WeightedPole.phase_hasDerivAt

Differentiate the phase

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L83) · theorem

```lean
@PDEControl.NS.WeightedPole.phase_hasDerivAt : ∀ (c : ℝ) {l t : ℝ},
  0 < l →
    t ∈ Set.Ioo 0 l →
      HasDerivAt (fun r => -(c / PDEControl.NS.WeightedPole.gap l r ^ 4)) (PDEControl.NS.WeightedPole.logSlope c l t) t
```

## PDEControl.NS.WeightedPole.poleConstant

Explicit pole constant

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L14) · def

```lean
@PDEControl.NS.WeightedPole.poleConstant : ℝ → ℝ → ℕ → ℝ
```

## PDEControl.NS.WeightedPole.poleConstant_nonneg

Nonnegative pole constant

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L16) · theorem

```lean
@PDEControl.NS.WeightedPole.poleConstant_nonneg : ∀ {a : ℝ},
  0 < a → ∀ (l : ℝ) (n : ℕ), 0 ≤ PDEControl.NS.WeightedPole.poleConstant a l n
```

## PDEControl.NS.WeightedPole.poleWeight

Time weight with a polynomial pole

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L32) · def

```lean
@PDEControl.NS.WeightedPole.poleWeight : ℝ → ℝ → ℕ → ℝ → ℝ
```

## PDEControl.NS.WeightedPole.poleWeight_abs_le

Absolute bound on the pole weight

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L49) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_abs_le : ∀ {a l : ℝ},
  0 < a →
    0 < l →
      ∀ (n : ℕ) (t : ℝ), |PDEControl.NS.WeightedPole.poleWeight a l n t| ≤ PDEControl.NS.WeightedPole.poleConstant a l n
```

## PDEControl.NS.WeightedPole.poleWeight_absorb

Absorb a polynomial pole

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L58) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_absorb : ∀ {a l : ℝ},
  0 < a →
    0 < l →
      ∀ (c : ℝ) (n : ℕ) (t : ℝ),
        |PDEControl.NS.WeightedPole.poleWeight (c + a) l n t| ≤
          PDEControl.NS.WeightedPole.poleConstant a l n * PDEControl.NS.WeightedPole.theta c l t
```

## PDEControl.NS.WeightedPole.poleWeight_add

Product law for pole weights

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L207) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_add : ∀ (c a l : ℝ) (n : ℕ) (t : ℝ),
  PDEControl.NS.WeightedPole.poleWeight (c + a) l n t =
    PDEControl.NS.WeightedPole.theta c l t * PDEControl.NS.WeightedPole.poleWeight a l n t
```

## PDEControl.NS.WeightedPole.poleWeight_compact

Compact support

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L202) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_compact : ∀ {c l : ℝ},
  0 < l → ∀ (n : ℕ), HasCompactSupport (PDEControl.NS.WeightedPole.poleWeight c l n)
```

## PDEControl.NS.WeightedPole.poleWeight_endpoint_jets

All endpoint derivatives vanish

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L190) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_endpoint_jets : ∀ {c l : ℝ},
  0 < c →
    0 < l →
      ∀ (n m : ℕ),
        iteratedDeriv m (PDEControl.NS.WeightedPole.poleWeight c l n) 0 = 0 ∧
          iteratedDeriv m (PDEControl.NS.WeightedPole.poleWeight c l n) l = 0
```

## PDEControl.NS.WeightedPole.poleWeight_eq_inv_pow

Interior formula for the weighted inverse power

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L65) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_eq_inv_pow : ∀ (c : ℝ) {l : ℝ},
  0 < l →
    ∀ (n : ℕ) (t : ℝ),
      PDEControl.NS.WeightedPole.poleWeight c l n t =
        (PDEControl.NS.WeightedPole.gap l t)⁻¹ ^ n * PDEControl.NS.WeightedPole.theta c l t
```

## PDEControl.NS.WeightedPole.poleWeight_flat

Flatness outside the open interval

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L186) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_flat : ∀ {c l : ℝ},
  0 < c →
    0 < l → ∀ (n m : ℕ) {t : ℝ}, t ∉ Set.Ioo 0 l → iteratedDeriv m (PDEControl.NS.WeightedPole.poleWeight c l n) t = 0
```

## PDEControl.NS.WeightedPole.poleWeight_inside

Interior formula for the pole weight

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L62) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_inside : ∀ {c l t : ℝ} (n : ℕ),
  0 < l →
    t ∈ Set.Ioo 0 l →
      PDEControl.NS.WeightedPole.poleWeight c l n t =
        (PDEControl.NS.WeightedPole.gap l t)⁻¹ ^ n * Real.exp (-(c / PDEControl.NS.WeightedPole.gap l t ^ 4))
```

## PDEControl.NS.WeightedPole.poleWeight_outside

Exterior vanishing of the pole weight

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L66) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_outside : ∀ {c l t : ℝ} (n : ℕ),
  0 < l → t ∉ Set.Ioo 0 l → PDEControl.NS.WeightedPole.poleWeight c l n t = 0
```

## PDEControl.NS.WeightedPole.poleWeight_smooth

Smoothness of the time weight

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L147) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_smooth : ∀ {c : ℝ},
  0 < c → ∀ (l : ℝ) (n : ℕ), ContDiff ℝ (↑⊤) (PDEControl.NS.WeightedPole.poleWeight c l n)
```

## PDEControl.NS.WeightedPole.poleWeight_tsupport

Topological support of the weight

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L195) · theorem

```lean
@PDEControl.NS.WeightedPole.poleWeight_tsupport : ∀ {c l : ℝ},
  0 < l → ∀ (n : ℕ), tsupport (PDEControl.NS.WeightedPole.poleWeight c l n) ⊆ Set.Icc 0 l
```

## PDEControl.NS.WeightedPole.profile

Exponential profile with an inverse power

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L28) · def

```lean
@PDEControl.NS.WeightedPole.profile : ℝ → ℕ → ℝ → ℝ
```

## PDEControl.NS.WeightedPole.profile_factor

Factorization of the profile

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L99) · theorem

```lean
@PDEControl.NS.WeightedPole.profile_factor : ∀ {c r : ℝ} (n : ℕ),
  0 < c - r ^ 3 →
    PDEControl.NS.WeightedPole.profile c n r = r⁻¹ ^ n * expNegInvGlue r * expNegInvGlue (r ^ 4 / (c - r ^ 3))
```

## PDEControl.NS.WeightedPole.profile_smooth

Smoothness at the singularity

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L114) · theorem

```lean
@PDEControl.NS.WeightedPole.profile_smooth : ∀ {c : ℝ},
  0 < c → ∀ (n : ℕ), ContDiff ℝ (↑⊤) (PDEControl.NS.WeightedPole.profile c n)
```

## PDEControl.NS.WeightedPole.rpow_logSlope_flat

Flatness of the power weighted slope

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L203) · theorem

```lean
@PDEControl.NS.WeightedPole.rpow_logSlope_flat : ∀ {c l q : ℝ},
  0 < c →
    0 < l →
      0 < q →
        ∀ (n : ℕ) {t : ℝ},
          t ∉ Set.Ioo 0 l →
            iteratedDeriv n
                (fun r => PDEControl.NS.WeightedPole.theta c l r ^ q * PDEControl.NS.WeightedPole.logSlope c l r) t =
              0
```

## PDEControl.NS.WeightedPole.rpow_logSlope_smooth

Smoothness of the power weighted slope

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L198) · theorem

```lean
@PDEControl.NS.WeightedPole.rpow_logSlope_smooth : ∀ {c l q : ℝ},
  0 < c →
    0 < l →
      0 < q →
        ContDiff ℝ ↑⊤ fun t => PDEControl.NS.WeightedPole.theta c l t ^ q * PDEControl.NS.WeightedPole.logSlope c l t
```

## PDEControl.NS.WeightedPole.scalar_pole_bound

Scalar pole bound

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L20) · theorem

```lean
@PDEControl.NS.WeightedPole.scalar_pole_bound : ∀ {a r l : ℝ},
  0 < a →
    0 < r → r ≤ l ^ 2 → ∀ (n : ℕ), r⁻¹ ^ n * Real.exp (-(a / r ^ 4)) ≤ PDEControl.NS.WeightedPole.poleConstant a l n
```

## PDEControl.NS.WeightedPole.slopeConstant

Slope constant

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L173) · def

```lean
@PDEControl.NS.WeightedPole.slopeConstant : ℝ → ℝ → ℝ → ℝ
```

## PDEControl.NS.WeightedPole.slopeConstant_nonneg

Nonnegative slope constant

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L175) · theorem

```lean
@PDEControl.NS.WeightedPole.slopeConstant_nonneg : ∀ {a l : ℝ},
  0 < a → 0 < l → ∀ (c : ℝ), 0 ≤ PDEControl.NS.WeightedPole.slopeConstant a c l
```

## PDEControl.NS.WeightedPole.theta

Flat exponential cutoff

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L34) · def

```lean
@PDEControl.NS.WeightedPole.theta : ℝ → ℝ → ℝ → ℝ
```

## PDEControl.NS.WeightedPole.theta_add

Product law for cutoffs

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L215) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_add : ∀ (c a l t : ℝ),
  PDEControl.NS.WeightedPole.theta (c + a) l t =
    PDEControl.NS.WeightedPole.theta c l t * PDEControl.NS.WeightedPole.theta a l t
```

## PDEControl.NS.WeightedPole.theta_deriv_absorb

Absorb the cutoff derivative

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L191) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_deriv_absorb : ∀ {a c l : ℝ},
  0 < a →
    0 < c →
      0 < l →
        ∀ (t : ℝ),
          |deriv (PDEControl.NS.WeightedPole.theta (c + a) l) t| ≤
            PDEControl.NS.WeightedPole.slopeConstant a (c + a) l * PDEControl.NS.WeightedPole.theta c l t
```

## PDEControl.NS.WeightedPole.theta_deriv_eq

Derivative formula for the cutoff

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L112) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_deriv_eq : ∀ {c l : ℝ},
  0 < c →
    0 < l →
      ∀ (t : ℝ),
        deriv (PDEControl.NS.WeightedPole.theta c l) t =
          PDEControl.NS.WeightedPole.theta c l t * PDEControl.NS.WeightedPole.logSlope c l t
```

## PDEControl.NS.WeightedPole.theta_hasDerivAt

Derivative with endpoint branches

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L121) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_hasDerivAt : ∀ {c l : ℝ},
  0 < c →
    0 < l →
      ∀ (t : ℝ),
        HasDerivAt (PDEControl.NS.WeightedPole.theta c l)
          (PDEControl.NS.WeightedPole.theta c l t * PDEControl.NS.WeightedPole.logSlope c l t) t
```

## PDEControl.NS.WeightedPole.theta_hasDerivAt_inside

Interior derivative of the cutoff

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L103) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_hasDerivAt_inside : ∀ (c : ℝ) {l t : ℝ},
  0 < l →
    t ∈ Set.Ioo 0 l →
      HasDerivAt (PDEControl.NS.WeightedPole.theta c l)
        (PDEControl.NS.WeightedPole.theta c l t * PDEControl.NS.WeightedPole.logSlope c l t) t
```

## PDEControl.NS.WeightedPole.theta_indicator

Indicator representation of the cutoff

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L74) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_indicator : ∀ (c : ℝ) {l : ℝ},
  0 < l → PDEControl.NS.WeightedPole.theta c l = (Set.Ioo 0 l).indicator fun t => Real.exp (-(c / (t * (l - t)) ^ 4))
```

## PDEControl.NS.WeightedPole.theta_inside

Interior cutoff formula

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L70) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_inside : ∀ {c l t : ℝ},
  0 < l →
    t ∈ Set.Ioo 0 l → PDEControl.NS.WeightedPole.theta c l t = Real.exp (-(c / PDEControl.NS.WeightedPole.gap l t ^ 4))
```

## PDEControl.NS.WeightedPole.theta_inv_hasDerivAt_inside

Interior derivative of the reciprocal

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L127) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_inv_hasDerivAt_inside : ∀ (c : ℝ) {l t : ℝ},
  0 < l →
    t ∈ Set.Ioo 0 l →
      HasDerivAt (fun r => (PDEControl.NS.WeightedPole.theta c l r)⁻¹)
        (-PDEControl.NS.WeightedPole.logSlope c l t * (PDEControl.NS.WeightedPole.theta c l t)⁻¹) t
```

## PDEControl.NS.WeightedPole.theta_inv_pow_hasDerivAt_inside

Interior derivative of an inverse power

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L138) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_inv_pow_hasDerivAt_inside : ∀ (c : ℝ) {l t : ℝ},
  0 < l →
    t ∈ Set.Ioo 0 l →
      ∀ (n : ℕ),
        HasDerivAt (fun r => (PDEControl.NS.WeightedPole.theta c l r)⁻¹ ^ n)
          (-↑n * PDEControl.NS.WeightedPole.logSlope c l t * (PDEControl.NS.WeightedPole.theta c l t)⁻¹ ^ n) t
```

## PDEControl.NS.WeightedPole.theta_le_one

Upper bound by one

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L89) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_le_one : ∀ {c : ℝ}, 0 ≤ c → ∀ (l t : ℝ), PDEControl.NS.WeightedPole.theta c l t ≤ 1
```

## PDEControl.NS.WeightedPole.theta_logSlope_bound

Weighted slope bound

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L180) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_logSlope_bound : ∀ {a l : ℝ},
  0 < a →
    0 < l →
      ∀ (c t : ℝ),
        |PDEControl.NS.WeightedPole.theta a l t * PDEControl.NS.WeightedPole.logSlope c l t| ≤
          PDEControl.NS.WeightedPole.slopeConstant a c l
```

## PDEControl.NS.WeightedPole.theta_logSlope_eq

Logarithmic slope identity

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L152) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_logSlope_eq : ∀ (a c : ℝ) {l : ℝ},
  0 < l →
    ∀ (t : ℝ),
      PDEControl.NS.WeightedPole.theta a l t * PDEControl.NS.WeightedPole.logSlope c l t =
        4 * c * (l - 2 * t) * PDEControl.NS.WeightedPole.poleWeight a l 5 t
```

## PDEControl.NS.WeightedPole.theta_logSlope_flat

Flatness of the weighted slope

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L165) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_logSlope_flat : ∀ {a l : ℝ},
  0 < a →
    0 < l →
      ∀ (c : ℝ) (n : ℕ) {t : ℝ},
        t ∉ Set.Ioo 0 l →
          iteratedDeriv n (fun r => PDEControl.NS.WeightedPole.theta a l r * PDEControl.NS.WeightedPole.logSlope c l r)
              t =
            0
```

## PDEControl.NS.WeightedPole.theta_logSlope_smooth

Smooth weighted slope

[PDEControl.NS.WeightedPoleBounds](PDEControl/NS/WeightedPoleBounds.lean#L157) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_logSlope_smooth : ∀ {a l : ℝ},
  0 < a →
    0 < l →
      ∀ (c : ℝ),
        ContDiff ℝ ↑⊤ fun t => PDEControl.NS.WeightedPole.theta a l t * PDEControl.NS.WeightedPole.logSlope c l t
```

## PDEControl.NS.WeightedPole.theta_nonneg

Nonnegativity

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L85) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_nonneg : ∀ (c l t : ℝ), 0 ≤ PDEControl.NS.WeightedPole.theta c l t
```

## PDEControl.NS.WeightedPole.theta_pos

Interior positivity

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L81) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_pos : ∀ {c l t : ℝ},
  0 < l → t ∈ Set.Ioo 0 l → 0 < PDEControl.NS.WeightedPole.theta c l t
```

## PDEControl.NS.WeightedPole.theta_rpow

Rescale the exponent by a positive power

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L220) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_rpow : ∀ (c l : ℝ) {q : ℝ},
  0 < q → ∀ (t : ℝ), PDEControl.NS.WeightedPole.theta (q * c) l t = PDEControl.NS.WeightedPole.theta c l t ^ q
```

## PDEControl.NS.WeightedPole.theta_rpow_flat

All exterior jets vanish for positive real powers

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L237) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_rpow_flat : ∀ {c l q : ℝ},
  0 < c →
    0 < l →
      0 < q →
        ∀ (m : ℕ) {t : ℝ}, t ∉ Set.Ioo 0 l → iteratedDeriv m (fun r => PDEControl.NS.WeightedPole.theta c l r ^ q) t = 0
```

## PDEControl.NS.WeightedPole.theta_rpow_smooth

Smoothness of positive real powers

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L230) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_rpow_smooth : ∀ {c q : ℝ},
  0 < c → 0 < q → ∀ (l : ℝ), ContDiff ℝ ↑⊤ fun t => PDEControl.NS.WeightedPole.theta c l t ^ q
```

## PDEControl.NS.WeightedPole.theta_smooth

Smoothness of the cutoff

[PDEControl.NS.WeightedPole](PDEControl/NS/WeightedPole.lean#L152) · theorem

```lean
@PDEControl.NS.WeightedPole.theta_smooth : ∀ {c : ℝ},
  0 < c → ∀ (l : ℝ), ContDiff ℝ (↑⊤) (PDEControl.NS.WeightedPole.theta c l)
```

## PDEControl.NS.WindowB.expNeg_dx

Exponential decay derivative

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L48) · theorem

```lean
@PDEControl.NS.WindowB.expNeg_dx : ∀ (a x : ℝ), HasDerivAt (fun z => Real.exp (-a * z)) (-a * Real.exp (-a * x)) x
```

## PDEControl.NS.WindowB.modeC

Cosine heat profile

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L30) · def

```lean
@PDEControl.NS.WindowB.modeC : ℝ → ℝ → ℝ → ℝ → ℝ
```

## PDEControl.NS.WindowB.modeC_ds

Cosine time derivative

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L89) · theorem

```lean
@PDEControl.NS.WindowB.modeC_ds : ∀ (k a s x : ℝ),
  HasDerivAt (fun t => PDEControl.NS.WindowB.modeC k a t x) (-k * PDEControl.NS.WindowB.modeS k a s x) s
```

## PDEControl.NS.WindowB.modeC_dx

Cosine spatial derivative

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L71) · theorem

```lean
@PDEControl.NS.WindowB.modeC_dx : ∀ (k a s x : ℝ),
  HasDerivAt (PDEControl.NS.WindowB.modeC k a s)
    (a * (PDEControl.NS.WindowB.modeS k a s x - PDEControl.NS.WindowB.modeC k a s x)) x
```

## PDEControl.NS.WindowB.modeC_dxx

Cosine second spatial derivative

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L107) · theorem

```lean
@PDEControl.NS.WindowB.modeC_dxx : ∀ (k a s x : ℝ),
  HasDerivAt (fun z => deriv (PDEControl.NS.WindowB.modeC k a s) z) (-2 * a ^ 2 * PDEControl.NS.WindowB.modeS k a s x) x
```

## PDEControl.NS.WindowB.modeC_heat

Cosine heat equation

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L140) · theorem

```lean
@PDEControl.NS.WindowB.modeC_heat : ∀ (nu k a s x : ℝ),
  k = 2 * nu * a ^ 2 →
    deriv (fun t => PDEControl.NS.WindowB.modeC k a t x) s -
        nu * deriv (fun z => deriv (PDEControl.NS.WindowB.modeC k a s) z) x =
      0
```

## PDEControl.NS.WindowB.modeS

Sine heat profile

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L33) · def

```lean
@PDEControl.NS.WindowB.modeS : ℝ → ℝ → ℝ → ℝ → ℝ
```

## PDEControl.NS.WindowB.modeS_ds

Sine time derivative

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L98) · theorem

```lean
@PDEControl.NS.WindowB.modeS_ds : ∀ (k a s x : ℝ),
  HasDerivAt (fun t => PDEControl.NS.WindowB.modeS k a t x) (k * PDEControl.NS.WindowB.modeC k a s x) s
```

## PDEControl.NS.WindowB.modeS_dx

Sine spatial derivative

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L80) · theorem

```lean
@PDEControl.NS.WindowB.modeS_dx : ∀ (k a s x : ℝ),
  HasDerivAt (PDEControl.NS.WindowB.modeS k a s)
    (-a * (PDEControl.NS.WindowB.modeC k a s x + PDEControl.NS.WindowB.modeS k a s x)) x
```

## PDEControl.NS.WindowB.modeS_dxx

Sine second spatial derivative

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L123) · theorem

```lean
@PDEControl.NS.WindowB.modeS_dxx : ∀ (k a s x : ℝ),
  HasDerivAt (fun z => deriv (PDEControl.NS.WindowB.modeS k a s) z) (2 * a ^ 2 * PDEControl.NS.WindowB.modeC k a s x) x
```

## PDEControl.NS.WindowB.modeS_heat

Sine heat equation

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L150) · theorem

```lean
@PDEControl.NS.WindowB.modeS_heat : ∀ (nu k a s x : ℝ),
  k = 2 * nu * a ^ 2 →
    deriv (fun t => PDEControl.NS.WindowB.modeS k a t x) s -
        nu * deriv (fun z => deriv (PDEControl.NS.WindowB.modeS k a s) z) x =
      0
```

## PDEControl.NS.WindowB.mode_boundary

Boundary values of both heat modes

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L159) · theorem

```lean
@PDEControl.NS.WindowB.mode_boundary : ∀ (k a s : ℝ),
  PDEControl.NS.WindowB.modeC k a s 0 = Real.cos (k * s) ∧ PDEControl.NS.WindowB.modeS k a s 0 = Real.sin (k * s)
```

## PDEControl.NS.WindowB.phase_ds

Temporal phase derivative

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L64) · theorem

```lean
@PDEControl.NS.WindowB.phase_ds : ∀ (k a s x : ℝ), HasDerivAt (fun t => k * t - a * x) k s
```

## PDEControl.NS.WindowB.phase_dx

Spatial phase derivative

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L57) · theorem

```lean
@PDEControl.NS.WindowB.phase_dx : ∀ (k a s x : ℝ), HasDerivAt (fun z => k * s - a * z) (-a) x
```

## PDEControl.NS.WindowB.positive_heat_rate

Positive decay rate

[PDEControl.NS.HeatModes](PDEControl/NS/HeatModes.lean#L37) · theorem

```lean
@PDEControl.NS.WindowB.positive_heat_rate : ∀ (nu k : ℝ),
  0 < nu →
    0 < k →
      have a := √(k / (2 * nu));
      0 < a ∧ k = 2 * nu * a ^ 2
```

## exists_gaussianTailMoment_gt_of_lt

Sharpness witness for the threshold `1 / (2 * δ) ≤ n` in `Real.gaussianTailMoment_le_of_le`: when `n < 1 / (2 * δ)`, the bound `gaussianTailMoment n j δ ≤ ((j : ℝ) * δ + 1) * exp (-n * δ ^ 2)` can fail (witnessed at `n = 1 / 16`, `j = 0`, `δ = 1 / 2`).

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L623) · theorem

```lean
@Real.exists_gaussianTailMoment_gt_of_lt : ∃ n j δ,
  0 < n ∧ 0 < δ ∧ δ < 1 ∧ ↑j ≤ n ∧ n < 1 / (2 * δ) ∧ (↑j * δ + 1) * Real.exp (-n * δ ^ 2) < n.gaussianTailMoment j δ
```

## exists_gaussianTailMoment_gt_of_lt_nat

Sharpness witness for the threshold `(j : ℝ) ≤ n` in `Real.gaussianTailMoment_le_of_le`: even when `1 / (2 * δ) ≤ n`, the bound can fail if `n < (j : ℝ)` (witnessed at `n = 1`, `j = 10`, `δ = 1 / 2`).

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L661) · theorem

```lean
@Real.exists_gaussianTailMoment_gt_of_lt_nat : ∃ n j δ,
  0 < n ∧ 0 < δ ∧ δ < 1 ∧ 1 / (2 * δ) ≤ n ∧ n < ↑j ∧ (↑j * δ + 1) * Real.exp (-n * δ ^ 2) < n.gaussianTailMoment j δ
```

## gaussianTailMoment

The Gaussian tail moment `I_{j, δ}(n) = ∫ u in Set.Ioi δ, Real.exp (-n * u ^ 2) * u ^ (2 * j)`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L162) · def

```lean
@Real.gaussianTailMoment : ℝ → ℕ → ℝ → ℝ
```

## gaussianTailMoment_antitone

Antitonicity of `δ ↦ gaussianTailMoment n j δ` on `ℝ` for `0 < n`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L219) · theorem

```lean
@Real.gaussianTailMoment_antitone : ∀ {n : ℝ}, 0 < n → ∀ (j : ℕ), Antitone (n.gaussianTailMoment j)
```

## gaussianTailMoment_def

Defining formula for `Real.gaussianTailMoment`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L166) · theorem

```lean
@Real.gaussianTailMoment_def : ∀ (n : ℝ) (j : ℕ) (δ : ℝ),
  n.gaussianTailMoment j δ = ∫ (u : ℝ) in Set.Ioi δ, Real.exp (-n * u ^ 2) * u ^ (2 * j)
```

## gaussianTailMoment_le_full

Full-line upper bound on `Real.gaussianTailMoment`: for `0 < n`, `j : ℕ`, and any `δ : ℝ`, `gaussianTailMoment n j δ ≤ Γ(j + 1 / 2) / n ^ (j + 1 / 2)`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L210) · theorem

```lean
@Real.gaussianTailMoment_le_full : ∀ {n : ℝ},
  0 < n → ∀ (j : ℕ) (δ : ℝ), n.gaussianTailMoment j δ ≤ Real.Gamma (↑j + 1 / 2) / n ^ (↑j + 1 / 2)
```

## gaussianTailMoment_le_of_le

Inductive tail bound for `Real.gaussianTailMoment`: for `0 < δ < 1`, `j : ℕ`, and `n : ℝ` satisfying `(j : ℝ) ≤ n` and `1 / (2 * δ) ≤ n`, `gaussianTailMoment n j δ ≤ ((j : ℝ) * δ + 1) * Real.exp (-n * δ ^ 2)`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L465) · theorem

```lean
@Real.gaussianTailMoment_le_of_le : ∀ {δ : ℝ},
  0 < δ →
    δ < 1 →
      ∀ {j : ℕ} {n : ℝ}, ↑j ≤ n → 1 / (2 * δ) ≤ n → n.gaussianTailMoment j δ ≤ (↑j * δ + 1) * Real.exp (-n * δ ^ 2)
```

## gaussianTailMoment_le_zero

Half-line upper bound on `Real.gaussianTailMoment`: for `0 < n` and `0 ≤ δ`, `gaussianTailMoment n j δ ≤ Γ(j + 1 / 2) / (2 * n ^ (j + 1 / 2))`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L261) · theorem

```lean
@Real.gaussianTailMoment_le_zero : ∀ {n : ℝ},
  0 < n → ∀ (j : ℕ) {δ : ℝ}, 0 ≤ δ → n.gaussianTailMoment j δ ≤ Real.Gamma (↑j + 1 / 2) / (2 * n ^ (↑j + 1 / 2))
```

## gaussianTailMoment_nonneg

Nonnegativity of `Real.gaussianTailMoment` for all `n`, `j`, and `δ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L177) · theorem

```lean
@Real.gaussianTailMoment_nonneg : ∀ (n : ℝ) (j : ℕ) (δ : ℝ), 0 ≤ n.gaussianTailMoment j δ
```

## gaussianTailMoment_one_at_zero

Half-line tail moment evaluation at `j = 1`, `δ = 0` for `0 < n`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L599) · theorem

```lean
@Real.gaussianTailMoment_one_at_zero : ∀ {n : ℝ}, 0 < n → n.gaussianTailMoment 1 0 = √Real.pi / (4 * n * √n)
```

## gaussianTailMoment_one_one_zero

Unit-parameter evaluation at `j = 1`, `δ = 0`: `gaussianTailMoment 1 1 0 = √π / 4`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L616) · theorem

```lean
@Real.gaussianTailMoment_one_one_zero : Real.gaussianTailMoment 1 1 0 = √Real.pi / 4
```

## gaussianTailMoment_one_zero_zero

Unit-parameter evaluation at `j = 0`, `δ = 0`: `gaussianTailMoment 1 0 0 = √π / 2`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L611) · theorem

```lean
@Real.gaussianTailMoment_one_zero_zero : Real.gaussianTailMoment 1 0 0 = √Real.pi / 2
```

## gaussianTailMoment_pos

Strict positivity of `Real.gaussianTailMoment` for `0 < n` and every `j : ℕ`, `δ : ℝ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L187) · theorem

```lean
@Real.gaussianTailMoment_pos : ∀ {n : ℝ}, 0 < n → ∀ (j : ℕ) (δ : ℝ), 0 < n.gaussianTailMoment j δ
```

## gaussianTailMoment_strictAnti

Strict antitonicity of `δ ↦ gaussianTailMoment n j δ` on `ℝ` for `0 < n`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L230) · theorem

```lean
@Real.gaussianTailMoment_strictAnti : ∀ {n : ℝ}, 0 < n → ∀ (j : ℕ), StrictAnti (n.gaussianTailMoment j)
```

## gaussianTailMoment_succ

Integration-by-parts recursion for `Real.gaussianTailMoment`: for `0 < n`, `j : ℕ`, and any `δ : ℝ`, `gaussianTailMoment n (j + 1) δ = Real.exp (-n * δ ^ 2) * δ ^ (2 * j + 1) / (2 * n) + ((2 * j + 1) / (2 * n)) * gaussianTailMoment n j δ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L381) · theorem

```lean
@Real.gaussianTailMoment_succ : ∀ {n : ℝ},
  0 < n →
    ∀ (j : ℕ) (δ : ℝ),
      n.gaussianTailMoment (j + 1) δ =
        Real.exp (-n * δ ^ 2) * δ ^ (2 * j + 1) / (2 * n) + (2 * ↑j + 1) / (2 * n) * n.gaussianTailMoment j δ
```

## gaussianTailMoment_zero

At `δ = 0` with `0 < n`, `gaussianTailMoment n j 0` equals half the full-line moment.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L172) · theorem

```lean
@Real.gaussianTailMoment_zero : ∀ {n : ℝ},
  0 < n → ∀ (j : ℕ), n.gaussianTailMoment j 0 = Real.Gamma (↑j + 1 / 2) / (2 * n ^ (↑j + 1 / 2))
```

## gaussianTailMoment_zero_at_zero

Half-line tail moment evaluation at `j = 0`, `δ = 0` for `0 < n`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L593) · theorem

```lean
@Real.gaussianTailMoment_zero_at_zero : ∀ {n : ℝ}, 0 < n → n.gaussianTailMoment 0 0 = √Real.pi / (2 * √n)
```

## gaussianTailMoment_zero_le

Explicit exponential upper bound for the zeroth Gaussian tail moment: for `0 < n` and `0 < δ`, `gaussianTailMoment n 0 δ ≤ Real.exp (-n * δ ^ 2) / (2 * n * δ)`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L426) · theorem

```lean
@Real.gaussianTailMoment_zero_le : ∀ {n : ℝ},
  0 < n → ∀ {δ : ℝ}, 0 < δ → n.gaussianTailMoment 0 δ ≤ Real.exp (-n * δ ^ 2) / (2 * n * δ)
```

## integrable_cexp_neg_mul_sq_mul_pow

For `0 < n` and `k : ℕ`, `u ↦ Complex.exp (-(n : ℂ) * (u : ℂ) ^ 2) * (u : ℂ) ^ k` is Lebesgue integrable on `ℝ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L78) · theorem

```lean
@Real.integrable_cexp_neg_mul_sq_mul_pow : ∀ {n : ℝ},
  0 < n →
    ∀ (k : ℕ), MeasureTheory.Integrable (fun u => Complex.exp (-↑n * ↑u ^ 2) * ↑u ^ k) MeasureTheory.MeasureSpace.volume
```

## integrable_exp_neg_mul_sq_mul_pow

For `0 < n` and `k : ℕ`, `u ↦ Real.exp (-n * u ^ 2) * u ^ k` is Lebesgue integrable on `ℝ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L68) · theorem

```lean
@Real.integrable_exp_neg_mul_sq_mul_pow : ∀ {n : ℝ},
  0 < n → ∀ (k : ℕ), MeasureTheory.Integrable (fun u => Real.exp (-n * u ^ 2) * u ^ k) MeasureTheory.MeasureSpace.volume
```

## integral_Ioi_exp_neg_mul_sq_mul_pow_even

Half-line even scaled Gaussian moment on `(0, ∞)` for `0 < n`: `∫ u in Set.Ioi 0, Real.exp (-n * u ^ 2) * u ^ (2 * j) = Γ(j + 1 / 2) / (2 * n ^ (j + 1 / 2))`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L104) · theorem

```lean
@Real.integral_Ioi_exp_neg_mul_sq_mul_pow_even : ∀ {n : ℝ},
  0 < n →
    ∀ (j : ℕ),
      ∫ (u : ℝ) in Set.Ioi 0, Real.exp (-n * u ^ 2) * u ^ (2 * j) = Real.Gamma (↑j + 1 / 2) / (2 * n ^ (↑j + 1 / 2))
```

## integral_cexp_neg_mul_sq_mul_pow_even

Complex-valued even scaled Gaussian moment on `ℝ` for `0 < n`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L149) · theorem

```lean
@Real.integral_cexp_neg_mul_sq_mul_pow_even : ∀ {n : ℝ},
  0 < n →
    ∀ (j : ℕ), ∫ (u : ℝ), Complex.exp (-↑n * ↑u ^ 2) * ↑u ^ (2 * j) = ↑(Real.Gamma (↑j + 1 / 2)) / ↑(n ^ (↑j + 1 / 2))
```

## integral_cexp_neg_mul_sq_mul_pow_odd

Complex-valued odd scaled Gaussian moment on `ℝ` for all `n : ℝ` and `k : ℕ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L140) · theorem

```lean
@Real.integral_cexp_neg_mul_sq_mul_pow_odd : ∀ (n : ℝ) (k : ℕ),
  ∫ (u : ℝ), Complex.exp (-↑n * ↑u ^ 2) * ↑u ^ (2 * k + 1) = 0
```

## integral_exp_neg_mul_sq_mul_pow_even

Full-line even scaled Gaussian moment on `ℝ` for `0 < n`: `∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ (2 * j) = Γ(j + 1 / 2) / n ^ (j + 1 / 2)`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L125) · theorem

```lean
@Real.integral_exp_neg_mul_sq_mul_pow_even : ∀ {n : ℝ},
  0 < n → ∀ (j : ℕ), ∫ (u : ℝ), Real.exp (-n * u ^ 2) * u ^ (2 * j) = Real.Gamma (↑j + 1 / 2) / n ^ (↑j + 1 / 2)
```

## integral_exp_neg_mul_sq_mul_pow_odd

Every odd scaled Gaussian moment vanishes on `ℝ` for all `n : ℝ` and `k : ℕ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L88) · theorem

```lean
@Real.integral_exp_neg_mul_sq_mul_pow_odd : ∀ (n : ℝ) (k : ℕ), ∫ (u : ℝ), Real.exp (-n * u ^ 2) * u ^ (2 * k + 1) = 0
```

## integral_exp_neg_mul_sq_mul_pow_zero

Positive full-line moment evaluation at `j = 0` for `0 < n`: `∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ (2 * 0) = √π / √n`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L574) · theorem

```lean
@Real.integral_exp_neg_mul_sq_mul_pow_zero : ∀ {n : ℝ},
  0 < n → ∫ (u : ℝ), Real.exp (-n * u ^ 2) * u ^ (2 * 0) = √Real.pi / √n
```

## integral_exp_neg_mul_sq_mul_sq

Positive full-line moment evaluation at `j = 1` for `0 < n`: `∫ u : ℝ, Real.exp (-n * u ^ 2) * u ^ 2 = √π / (2 * n * √n)`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L581) · theorem

```lean
@Real.integral_exp_neg_mul_sq_mul_sq : ∀ {n : ℝ},
  0 < n → ∫ (u : ℝ), Real.exp (-n * u ^ 2) * u ^ 2 = √Real.pi / (2 * n * √n)
```

## integral_neg_to_self_cexp_neg_mul_sq_mul_pow_even

Complex-valued symmetric truncated even Gaussian moment on `(-δ)..δ` for `0 < n` and `0 ≤ δ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L324) · theorem

```lean
@Real.integral_neg_to_self_cexp_neg_mul_sq_mul_pow_even : ∀ {n : ℝ},
  0 < n →
    ∀ (j : ℕ) {δ : ℝ},
      0 ≤ δ →
        ∫ (u : ℝ) in -δ..δ, Complex.exp (-↑n * ↑u ^ 2) * ↑u ^ (2 * j) =
          ↑(Real.Gamma (↑j + 1 / 2)) / ↑(n ^ (↑j + 1 / 2)) - 2 * ↑(n.gaussianTailMoment j δ)
```

## integral_neg_to_self_cexp_neg_mul_sq_mul_pow_odd

Complex-valued symmetric truncated odd Gaussian moment on `(-δ)..δ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L313) · theorem

```lean
@Real.integral_neg_to_self_cexp_neg_mul_sq_mul_pow_odd : ∀ (n : ℝ) (j : ℕ) (δ : ℝ),
  ∫ (u : ℝ) in -δ..δ, Complex.exp (-↑n * ↑u ^ 2) * ↑u ^ (2 * j + 1) = 0
```

## integral_neg_to_self_exp_neg_mul_sq_mul_pow_even

Symmetric truncated even Gaussian moment on `(-δ)..δ` for `0 < n` and `0 ≤ δ`: `∫ u in (-δ)..δ, Real.exp (-n * u ^ 2) * u ^ (2 * j) = Γ(j + 1 / 2) / n ^ (j + 1 / 2) - 2 * gaussianTailMoment n j δ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L282) · theorem

```lean
@Real.integral_neg_to_self_exp_neg_mul_sq_mul_pow_even : ∀ {n : ℝ},
  0 < n →
    ∀ (j : ℕ) {δ : ℝ},
      0 ≤ δ →
        ∫ (u : ℝ) in -δ..δ, Real.exp (-n * u ^ 2) * u ^ (2 * j) =
          Real.Gamma (↑j + 1 / 2) / n ^ (↑j + 1 / 2) - 2 * n.gaussianTailMoment j δ
```

## integral_neg_to_self_exp_neg_mul_sq_mul_pow_odd

Symmetric truncated odd Gaussian moment vanishes on `(-δ)..δ` for all `n`, `j`, and `δ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L266) · theorem

```lean
@Real.integral_neg_to_self_exp_neg_mul_sq_mul_pow_odd : ∀ (n : ℝ) (j : ℕ) (δ : ℝ),
  ∫ (u : ℝ) in -δ..δ, Real.exp (-n * u ^ 2) * u ^ (2 * j + 1) = 0
```

## pow_mul_exp_neg_mul_le

Sharp global upper bound on `t ^ p * Real.exp (-a * t)` for `p : ℕ`, `0 < a`, and `0 ≤ t`: `t ^ p * Real.exp (-a * t) ≤ (p / (a * Real.exp 1)) ^ p`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L523) · theorem

```lean
@Real.pow_mul_exp_neg_mul_le : ∀ (p : ℕ) {a t : ℝ},
  0 < a → 0 ≤ t → t ^ p * Real.exp (-a * t) ≤ (↑p / (a * Real.exp 1)) ^ p
```

## pow_mul_exp_neg_mul_self

Exact attainment of `Real.pow_mul_exp_neg_mul_le` at `t = p / a` for `p : ℕ` and `0 < a`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L560) · theorem

```lean
@Real.pow_mul_exp_neg_mul_self : ∀ (p : ℕ) {a : ℝ},
  0 < a → (↑p / a) ^ p * Real.exp (-a * (↑p / a)) = (↑p / (a * Real.exp 1)) ^ p
```

## tendsto_gaussianTailMoment_atTop

The Gaussian tail moment `gaussianTailMoment n j δ` vanishes as `δ → atTop` for `0 < n`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L355) · theorem

```lean
@Real.tendsto_gaussianTailMoment_atTop : ∀ {n : ℝ},
  0 < n → ∀ (j : ℕ), Filter.Tendsto (n.gaussianTailMoment j) Filter.atTop (nhds 0)
```

## tendsto_integral_neg_to_self_cexp_neg_mul_sq_mul_pow

Complex counterpart of `Real.tendsto_integral_neg_to_self_exp_neg_mul_sq_mul_pow`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L346) · theorem

```lean
@Real.tendsto_integral_neg_to_self_cexp_neg_mul_sq_mul_pow : ∀ {n : ℝ},
  0 < n →
    ∀ (k : ℕ),
      Filter.Tendsto (fun M => ∫ (u : ℝ) in -M..M, Complex.exp (-↑n * ↑u ^ 2) * ↑u ^ k) Filter.atTop
        (nhds (∫ (u : ℝ), Complex.exp (-↑n * ↑u ^ 2) * ↑u ^ k))
```

## tendsto_integral_neg_to_self_exp_neg_mul_sq_mul_pow

Convergence of the symmetric truncated Gaussian moments on `(-M)..M` to the full-line Gaussian moment as `M → atTop` for `0 < n` and any `k : ℕ`.

[PDEControl.Estimates.GaussianMoment](PDEControl/Estimates/GaussianMoment.lean#L339) · theorem

```lean
@Real.tendsto_integral_neg_to_self_exp_neg_mul_sq_mul_pow : ∀ {n : ℝ},
  0 < n →
    ∀ (k : ℕ),
      Filter.Tendsto (fun M => ∫ (u : ℝ) in -M..M, Real.exp (-n * u ^ 2) * u ^ k) Filter.atTop
        (nhds (∫ (u : ℝ), Real.exp (-n * u ^ 2) * u ^ k))
```

## abs_realPeriodicMollify_le

Uniform $L^\infty$ contraction bound `|realPeriodicMollify ε f x| ≤ M`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L508) · theorem

```lean
@UnitAddTorus.abs_realPeriodicMollify_le : ∀ (ε : ℝ) {f : ℝ → ℝ},
  MeasureTheory.AEStronglyMeasurable f MeasureTheory.MeasureSpace.volume →
    ∀ {M : ℝ}, 0 ≤ M → (∀ (y : ℝ), |f y| ≤ M) → ∀ (x : ℝ), |UnitAddTorus.realPeriodicMollify ε f x| ≤ M
```

## contDiff_periodicMollifyKernel

Smoothness (`C^∞`) of `periodicMollifyKernel ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L106) · theorem

```lean
@UnitAddTorus.contDiff_periodicMollifyKernel : ∀ (ε : ℝ), ContDiff ℝ (↑⊤) (UnitAddTorus.periodicMollifyKernel ε)
```

## contDiff_realPeriodicMollify

Smoothness (`C^∞`) of `realPeriodicMollify ε f` for locally integrable `f`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L689) · theorem

```lean
@UnitAddTorus.contDiff_realPeriodicMollify : ∀ (ε : ℝ) {f : ℝ → ℝ},
  MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
    ContDiff ℝ (↑⊤) (UnitAddTorus.realPeriodicMollify ε f)
```

## continuous_realPeriodicMollifyDeriv

Continuity of `realPeriodicMollifyDeriv ε f` for locally integrable `f`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L700) · theorem

```lean
@UnitAddTorus.continuous_realPeriodicMollifyDeriv : ∀ (ε : ℝ) {f : ℝ → ℝ},
  MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
    Continuous (UnitAddTorus.realPeriodicMollifyDeriv ε f)
```

## deriv_realPeriodicMollify

Derivative identity `deriv (realPeriodicMollify ε f) x = realPeriodicMollifyDeriv ε f x`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L726) · theorem

```lean
@UnitAddTorus.deriv_realPeriodicMollify : ∀ (ε : ℝ) {f : ℝ → ℝ},
  MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
    ∀ (x : ℝ), deriv (UnitAddTorus.realPeriodicMollify ε f) x = UnitAddTorus.realPeriodicMollifyDeriv ε f x
```

## exists_const_integral_abs_mul_deriv_periodicMollifyKernel

Scale-invariant $L^1$ bound on `z ↦ z * deriv (periodicMollifyKernel ε) z`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L219) · theorem

```lean
@UnitAddTorus.exists_const_integral_abs_mul_deriv_periodicMollifyKernel : ∃ C > 0,
  ∀ {ε : ℝ}, 0 < ε → ∫ (z : ℝ) in -ε..ε, |z * deriv (UnitAddTorus.periodicMollifyKernel ε) z| ≤ C
```

## exists_const_integral_sq_periodicMollifyKernel

Scale-invariant $L^2$ bound `∫ z in (-ε)..ε, K_ε(z)^2 ≤ C * ε⁻¹`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L237) · theorem

```lean
@UnitAddTorus.exists_const_integral_sq_periodicMollifyKernel : ∃ C > 0,
  ∀ {ε : ℝ}, 0 < ε → ∫ (z : ℝ) in -ε..ε, UnitAddTorus.periodicMollifyKernel ε z ^ 2 ≤ C * ε⁻¹
```

## hasDerivAt_realPeriodicMollify

Pointwise differentiability of `realPeriodicMollify ε f` with derivative `realPeriodicMollifyDeriv`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L713) · theorem

```lean
@UnitAddTorus.hasDerivAt_realPeriodicMollify : ∀ (ε : ℝ) {f : ℝ → ℝ},
  MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
    ∀ (x : ℝ), HasDerivAt (UnitAddTorus.realPeriodicMollify ε f) (UnitAddTorus.realPeriodicMollifyDeriv ε f x) x
```

## integrable_periodicKernelConv_prod

Joint product integrability for `(x, z) ↦ K z * f (x - z) * g x` on `(0, 1] × (-ε, ε]`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L335) · theorem

```lean
@UnitAddTorus.integrable_periodicKernelConv_prod : ∀ {K f g : ℝ → ℝ},
  Continuous K →
    MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
      MeasureTheory.LocallyIntegrable g MeasureTheory.MeasureSpace.volume →
        ∀ {ε : ℝ},
          0 < ε →
            MeasureTheory.Integrable (fun p => K p.2 * f (p.1 - p.2) * g p.1)
              ((MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc 0 1)).prod
                (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (-ε) ε)))
```

## integral_mul_deriv_periodicMollifyKernel

First moment of the derivative kernel: `∫ z in (-ε)..ε, z * K_ε'(z) = -1`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L196) · theorem

```lean
@UnitAddTorus.integral_mul_deriv_periodicMollifyKernel : ∀ {ε : ℝ},
  0 < ε → ∫ (z : ℝ) in -ε..ε, z * deriv (UnitAddTorus.periodicMollifyKernel ε) z = -1
```

## integral_periodicMollifyKernel

Unit mass normalization over `ℝ` for `0 < ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L184) · theorem

```lean
@UnitAddTorus.integral_periodicMollifyKernel : ∀ {ε : ℝ}, 0 < ε → ∫ (y : ℝ), UnitAddTorus.periodicMollifyKernel ε y = 1
```

## intervalIntegral_periodicKernelConv_mul

Fubini exchange for `periodicKernelConv K ε f * g` integrated over `[0, 1]`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L388) · theorem

```lean
@UnitAddTorus.intervalIntegral_periodicKernelConv_mul : ∀ {K f g : ℝ → ℝ},
  Continuous K →
    MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
      MeasureTheory.LocallyIntegrable g MeasureTheory.MeasureSpace.volume →
        ∀ {ε : ℝ},
          0 < ε →
            ∫ (x : ℝ) in 0..1, UnitAddTorus.periodicKernelConv K ε f x * g x =
              ∫ (z : ℝ) in -ε..ε, K z * ∫ (x : ℝ) in 0..1, f (x - z) * g x
```

## intervalIntegral_periodicMollifyKernel

Unit mass normalization on `[-ε, ε]` for `0 < ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L167) · theorem

```lean
@UnitAddTorus.intervalIntegral_periodicMollifyKernel : ∀ {ε : ℝ},
  0 < ε → ∫ (y : ℝ) in -ε..ε, UnitAddTorus.periodicMollifyKernel ε y = 1
```

## periodicKernelConv

Truncated kernel convolution `∫ z in (-ε)..ε, K z * f (x - z)`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L258) · def

```lean
@UnitAddTorus.periodicKernelConv : (ℝ → ℝ) → ℝ → (ℝ → ℝ) → ℝ → ℝ
```

## periodicKernelConv_add

Additivity of `periodicKernelConv K ε` on locally integrable functions.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L318) · theorem

```lean
@UnitAddTorus.periodicKernelConv_add : ∀ {K : ℝ → ℝ},
  Continuous K →
    ∀ (ε : ℝ) {f g : ℝ → ℝ},
      MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
        MeasureTheory.LocallyIntegrable g MeasureTheory.MeasureSpace.volume →
          ∀ (x : ℝ),
            UnitAddTorus.periodicKernelConv K ε (f + g) x =
              UnitAddTorus.periodicKernelConv K ε f x + UnitAddTorus.periodicKernelConv K ε g x
```

## periodicKernelConv_apply

Pointwise evaluation formula for `periodicKernelConv`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L267) · theorem

```lean
@UnitAddTorus.periodicKernelConv_apply : ∀ (K : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ),
  UnitAddTorus.periodicKernelConv K ε f x = ∫ (z : ℝ) in -ε..ε, K z * f (x - z)
```

## periodicKernelConv_congr_ae

Almost-everywhere congruence of `periodicKernelConv K ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L327) · theorem

```lean
@UnitAddTorus.periodicKernelConv_congr_ae : ∀ (K : ℝ → ℝ) (ε : ℝ) {f g : ℝ → ℝ},
  f =ᵐ[MeasureTheory.MeasureSpace.volume] g →
    ∀ (x : ℝ), UnitAddTorus.periodicKernelConv K ε f x = UnitAddTorus.periodicKernelConv K ε g x
```

## periodicKernelConv_def

Unfolding identity for `periodicKernelConv`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L262) · theorem

```lean
@UnitAddTorus.periodicKernelConv_def : ∀ (K : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ),
  UnitAddTorus.periodicKernelConv K ε f = fun x => ∫ (z : ℝ) in -ε..ε, K z * f (x - z)
```

## periodicMollifyKernel

Compactly supported even smooth mollifier kernel on `ℝ` normalized to integral `1` for `0 < ε`, supported in `(-ε, ε)`, and identically `0` for `ε ≤ 0`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L68) · def

```lean
@UnitAddTorus.periodicMollifyKernel : ℝ → ℝ → ℝ
```

## periodicMollifyKernel_apply

Pointwise evaluation formula for `periodicMollifyKernel`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L81) · theorem

```lean
@UnitAddTorus.periodicMollifyKernel_apply : ∀ (ε y : ℝ),
  UnitAddTorus.periodicMollifyKernel ε y =
    if 0 < ε then
      ε⁻¹ *
        { rIn := 2⁻¹, rOut := 1, rIn_pos := inv_pos.mpr zero_lt_two,
              rIn_lt_rOut := inv_lt_one_of_one_lt₀ one_lt_two }.normed
          MeasureTheory.MeasureSpace.volume (ε⁻¹ * y)
    else 0
```

## periodicMollifyKernel_def

Unfolding identity for `periodicMollifyKernel`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L72) · theorem

```lean
@UnitAddTorus.periodicMollifyKernel_def : ∀ (ε : ℝ),
  UnitAddTorus.periodicMollifyKernel ε = fun y =>
    if 0 < ε then
      ε⁻¹ *
        { rIn := 2⁻¹, rOut := 1, rIn_pos := inv_pos.mpr zero_lt_two,
              rIn_lt_rOut := inv_lt_one_of_one_lt₀ one_lt_two }.normed
          MeasureTheory.MeasureSpace.volume (ε⁻¹ * y)
    else 0
```

## periodicMollifyKernel_eq_zero_of_le_abs

Vanishing of `periodicMollifyKernel ε` outside `(-ε, ε)` when `0 < ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L123) · theorem

```lean
@UnitAddTorus.periodicMollifyKernel_eq_zero_of_le_abs : ∀ {ε y : ℝ},
  0 < ε → ε ≤ |y| → UnitAddTorus.periodicMollifyKernel ε y = 0
```

## periodicMollifyKernel_even

Evenness of `periodicMollifyKernel` in the spatial argument.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L99) · theorem

```lean
@UnitAddTorus.periodicMollifyKernel_even : ∀ (ε y : ℝ),
  UnitAddTorus.periodicMollifyKernel ε (-y) = UnitAddTorus.periodicMollifyKernel ε y
```

## periodicMollifyKernel_nonneg

Non-negativity of `periodicMollifyKernel`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L93) · theorem

```lean
@UnitAddTorus.periodicMollifyKernel_nonneg : ∀ (ε y : ℝ), 0 ≤ UnitAddTorus.periodicMollifyKernel ε y
```

## periodic_periodicKernelConv

Periodicity of `periodicKernelConv K ε f` whenever `f` is `1`-periodic.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L312) · theorem

```lean
@UnitAddTorus.periodic_periodicKernelConv : ∀ (K : ℝ → ℝ) (ε : ℝ) {f : ℝ → ℝ},
  Function.Periodic f 1 → Function.Periodic (UnitAddTorus.periodicKernelConv K ε f) 1
```

## periodic_realPeriodicMollify

Periodicity of `realPeriodicMollify ε f` whenever `f` is `1`-periodic.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L449) · theorem

```lean
@UnitAddTorus.periodic_realPeriodicMollify : ∀ (ε : ℝ) {f : ℝ → ℝ},
  Function.Periodic f 1 → Function.Periodic (UnitAddTorus.realPeriodicMollify ε f) 1
```

## periodic_realPeriodicMollifyDeriv

Periodicity of `realPeriodicMollifyDeriv ε f` whenever `f` is `1`-periodic.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L456) · theorem

```lean
@UnitAddTorus.periodic_realPeriodicMollifyDeriv : ∀ (ε : ℝ) {f : ℝ → ℝ},
  Function.Periodic f 1 → Function.Periodic (UnitAddTorus.realPeriodicMollifyDeriv ε f) 1
```

## realPeriodicMollify

Spatial Friedrichs mollifier of `f : ℝ → ℝ` at scale `ε > 0`, defined as the convolution `∫ z in (-ε)..ε, periodicMollifyKernel ε z * f (x - z)` (and `0` when `ε ≤ 0`).

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L408) · def

```lean
@UnitAddTorus.realPeriodicMollify : ℝ → (ℝ → ℝ) → ℝ → ℝ
```

## realPeriodicMollifyDeriv

Spatial derivative convolution `∫ z in (-ε)..ε, deriv (periodicMollifyKernel ε) z * f (x - z)` for `ε > 0` (and `0` when `ε ≤ 0`), matching `deriv (realPeriodicMollify ε f)`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L424) · def

```lean
@UnitAddTorus.realPeriodicMollifyDeriv : ℝ → (ℝ → ℝ) → ℝ → ℝ
```

## realPeriodicMollifyDeriv_add

Additivity of `realPeriodicMollifyDeriv ε` on locally integrable functions.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L472) · theorem

```lean
@UnitAddTorus.realPeriodicMollifyDeriv_add : ∀ (ε : ℝ) {f g : ℝ → ℝ},
  MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
    MeasureTheory.LocallyIntegrable g MeasureTheory.MeasureSpace.volume →
      ∀ (x : ℝ),
        UnitAddTorus.realPeriodicMollifyDeriv ε (f + g) x =
          UnitAddTorus.realPeriodicMollifyDeriv ε f x + UnitAddTorus.realPeriodicMollifyDeriv ε g x
```

## realPeriodicMollifyDeriv_apply

Pointwise evaluation formula for `realPeriodicMollifyDeriv`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L435) · theorem

```lean
@UnitAddTorus.realPeriodicMollifyDeriv_apply : ∀ (ε : ℝ) (f : ℝ → ℝ) (x : ℝ),
  UnitAddTorus.realPeriodicMollifyDeriv ε f x =
    if 0 < ε then ∫ (z : ℝ) in -ε..ε, deriv (UnitAddTorus.periodicMollifyKernel ε) z * f (x - z) else 0
```

## realPeriodicMollifyDeriv_congr_ae

Almost-everywhere congruence of `realPeriodicMollifyDeriv ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L547) · theorem

```lean
@UnitAddTorus.realPeriodicMollifyDeriv_congr_ae : ∀ (ε : ℝ) {f g : ℝ → ℝ},
  f =ᵐ[MeasureTheory.MeasureSpace.volume] g →
    ∀ (x : ℝ), UnitAddTorus.realPeriodicMollifyDeriv ε f x = UnitAddTorus.realPeriodicMollifyDeriv ε g x
```

## realPeriodicMollifyDeriv_def

Unfolding identity for `realPeriodicMollifyDeriv`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L428) · theorem

```lean
@UnitAddTorus.realPeriodicMollifyDeriv_def : ∀ (ε : ℝ) (f : ℝ → ℝ),
  UnitAddTorus.realPeriodicMollifyDeriv ε f = fun x =>
    if 0 < ε then ∫ (z : ℝ) in -ε..ε, deriv (UnitAddTorus.periodicMollifyKernel ε) z * f (x - z) else 0
```

## realPeriodicMollify_add

Additivity of `realPeriodicMollify ε` on locally integrable functions.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L463) · theorem

```lean
@UnitAddTorus.realPeriodicMollify_add : ∀ (ε : ℝ) {f g : ℝ → ℝ},
  MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
    MeasureTheory.LocallyIntegrable g MeasureTheory.MeasureSpace.volume →
      ∀ (x : ℝ),
        UnitAddTorus.realPeriodicMollify ε (f + g) x =
          UnitAddTorus.realPeriodicMollify ε f x + UnitAddTorus.realPeriodicMollify ε g x
```

## realPeriodicMollify_apply

Pointwise evaluation formula for `realPeriodicMollify`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L418) · theorem

```lean
@UnitAddTorus.realPeriodicMollify_apply : ∀ (ε : ℝ) (f : ℝ → ℝ) (x : ℝ),
  UnitAddTorus.realPeriodicMollify ε f x =
    if 0 < ε then ∫ (z : ℝ) in -ε..ε, UnitAddTorus.periodicMollifyKernel ε z * f (x - z) else 0
```

## realPeriodicMollify_congr_ae

Almost-everywhere congruence of `realPeriodicMollify ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L540) · theorem

```lean
@UnitAddTorus.realPeriodicMollify_congr_ae : ∀ (ε : ℝ) {f g : ℝ → ℝ},
  f =ᵐ[MeasureTheory.MeasureSpace.volume] g →
    ∀ (x : ℝ), UnitAddTorus.realPeriodicMollify ε f x = UnitAddTorus.realPeriodicMollify ε g x
```

## realPeriodicMollify_const

Preservation of constants by `realPeriodicMollify ε` when `0 < ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L493) · theorem

```lean
@UnitAddTorus.realPeriodicMollify_const : ∀ {ε : ℝ},
  0 < ε → ∀ (c x : ℝ), UnitAddTorus.realPeriodicMollify ε (fun x => c) x = c
```

## realPeriodicMollify_def

Unfolding identity for `realPeriodicMollify`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L412) · theorem

```lean
@UnitAddTorus.realPeriodicMollify_def : ∀ (ε : ℝ) (f : ℝ → ℝ),
  UnitAddTorus.realPeriodicMollify ε f = fun x =>
    if 0 < ε then ∫ (z : ℝ) in -ε..ε, UnitAddTorus.periodicMollifyKernel ε z * f (x - z) else 0
```

## realPeriodicMollify_deriv

Commutation of mollification and differentiation for `C^1` functions.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L731) · theorem

```lean
@UnitAddTorus.realPeriodicMollify_deriv : ∀ (ε : ℝ) {f f' : ℝ → ℝ},
  (∀ (y : ℝ), HasDerivAt f (f' y) y) →
    Continuous f' → ∀ (x : ℝ), UnitAddTorus.realPeriodicMollifyDeriv ε f x = UnitAddTorus.realPeriodicMollify ε f' x
```

## realPeriodicMollify_nonneg

Positivity preservation of `realPeriodicMollify ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L500) · theorem

```lean
@UnitAddTorus.realPeriodicMollify_nonneg : ∀ (ε : ℝ) {f : ℝ → ℝ},
  (∀ (y : ℝ), 0 ≤ f y) → ∀ (x : ℝ), 0 ≤ UnitAddTorus.realPeriodicMollify ε f x
```

## realPeriodicMollify_self_adjoint

$L^2([0, 1])$ self-adjointness of `realPeriodicMollify ε` on `1`-periodic functions.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L554) · theorem

```lean
@UnitAddTorus.realPeriodicMollify_self_adjoint : ∀ (ε : ℝ) {f g : ℝ → ℝ},
  MeasureTheory.LocallyIntegrable f MeasureTheory.MeasureSpace.volume →
    MeasureTheory.LocallyIntegrable g MeasureTheory.MeasureSpace.volume →
      Function.Periodic f 1 →
        Function.Periodic g 1 →
          ∫ (x : ℝ) in 0..1, UnitAddTorus.realPeriodicMollify ε f x * g x =
            ∫ (x : ℝ) in 0..1, f x * UnitAddTorus.realPeriodicMollify ε g x
```

## realPeriodicMollify_smul

Scalar homogeneity of `realPeriodicMollify ε`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L485) · theorem

```lean
@UnitAddTorus.realPeriodicMollify_smul : ∀ (ε c : ℝ) (f : ℝ → ℝ) (x : ℝ),
  UnitAddTorus.realPeriodicMollify ε (c • f) x = c * UnitAddTorus.realPeriodicMollify ε f x
```

## tendsto_realPeriodicMollify_uniform

Uniform convergence `realPeriodicMollify ε f → f` as `ε → 0⁺` for continuous `1`-periodic `f`.

[PDEControl.Estimates.PeriodicMollifier](PDEControl/Estimates/PeriodicMollifier.lean#L774) · theorem

```lean
@UnitAddTorus.tendsto_realPeriodicMollify_uniform : ∀ {f : ℝ → ℝ},
  Continuous f →
    Function.Periodic f 1 →
      ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ (x : ℝ), |UnitAddTorus.realPeriodicMollify ε f x - f x| < δ
```
