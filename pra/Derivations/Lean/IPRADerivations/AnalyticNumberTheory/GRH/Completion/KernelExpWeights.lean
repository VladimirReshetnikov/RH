import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeArgumentsReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SlackScheduleStage

/-!
# The node weights of the stage family: from the weight comparison to the kernel

Notation as in `PrimeRemainderDyadicLaplaceQuadrature` and `ActualScheduleFamily`. At the base datum
`x` the base grid `g₀` has the node `N_i = b + o + i` over the dyadic denominator `b`, the kernel
clock `q`, the kernel exponent `j₀/w₀`, the shift `u₀/v₀`, and the Taylor argument
`a_i = (u₀/v₀) · logPoint(N_i, b, m, H)` (`argument g₀ i x`). The weight of the node `i` of the
stage family `stageGrid g₀` at the stage datum `(t,x)` is

  `w_i(t) = ρ_i(t) · (1/N_i) · κ(J_t)`,   `κ(J) = sample(q, N_i, b, J, W)`,

with the density `ρ_i(t) = density (stageGrid g₀) i (t,x)`, the common kernel denominator
`W = w₀ · 2v₀` and the stage numerator `J_t = j₀ · 2v₀ ∸ t · u₀w₀`. Every program of the stage family
except the kernel numerator reads only the base datum, so the density and the Jacobian `1/N_i` do
not move with the stage, and while `(t+1)·u₀w₀ ≤ j₀·2v₀` (`kernelUnsaturated g₀ t x`) the
numerators satisfy `J_t = J_(t+1) + c` with `c = u₀w₀` (`ActualScheduleFamily.kernel_step`).

The comparison of the representative (the one statement about the exponential representative
`PrimeRemainderPositiveLaplaceExponentialRepresentative.sample` that the kernel comparison
needs), for a clock `q`, a node `N`, a denominator `b`, numerators `J`, `J+c` over `W`, a rational
`h`, a truncation order `K` and a precision `s`:

  `shiftComparison q N b J c W h K s`:   `|κ(J) - κ(J+c) · E_K(h)| ≤ κ(J+c) / 2^s`

(two-sided, on the real axis: `KernelNodesWeighted.relative`). At `c/W = u₀/(2v₀)` and
`h = a_i/2` it says: lowering the exponent of the kernel by half the shift multiplies it by the
truncated exponential of half the Taylor argument, `(N/b)^(u₀/(2v₀)) = e^(a_i/2)`, up to the
relative error `2^-s`.

Proved here, as object derivations for free terms:

* `stage_kernel`, `stage_node_num`, `stage_density`, `stage_coefficient`: how the kernel, the node,
  the density and the arithmetic coefficient of the stage family read the stage datum `y`
  (syntactically: through `sndT y`, the kernel numerator and denominator, and, for the density,
  the finite prime sum of the stage coefficient at `y`);
* `stage_sum_congr`, `density_step`: the density of the stage family at `(t+1,x)` equals the one
  at `(t,x)` (the finite prime sum by `sum_congr_bounded`, its coefficient through `sndT`);
* `density_positive`: the density is a nonnegative real under `sourceReady` and the near row;
* `node_weight_exp`: one node: from `shiftComparison` at the node `i` with
  `J = J_(t+1)`, `c = u₀w₀`, `W = w₀·2v₀`, `h = a_i(x)/2`, the weight comparison
  `|w_i(t+1) - w_i(t) E_K(a_i(t,x)/2)| ≤ w_i(t)/2^s`, under `sourceReady` at `(t,x)`, the near
  row of the node at `(t,x)` and `kernelUnsaturated g₀ t x`;
* `stage_kernel_exp`: `NodeArgumentsReduction.nodeKernelExp` for `stageGrid g₀` between `(t,x)`
  and `(t+1,x)` on a window `M`, from `windowShift g₀ M t K s x` (the comparison of the
  representative at every node `i < M`), `sourceReady` and `nearRows` at `(t,x)`, and the
  non-saturation of the kernel.

Not proved here: `shiftComparison` itself (the hypothesis `windowShift` of `stage_kernel_exp`).
It is a statement about the representative only: the functional equation
`κ(J) = κ(J+c) · (N/b)^(c/W)` of the sampled exponential at its clock `q`, the identification of
`(N/b)^(c/W)` with `e^h` for the harmonic argument `h`, and the truncation `E_K` of the
exponential, all relative to `κ(J+c)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpWeights

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_congr subst_radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_multiply)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale integerCutoff density kernel
  weight argument weightBody argumentBody weight_body_at argument_body_at sourceReady subst_sourceReady
  nearRows nearAt)
open PrimeRemainderFractionalCenteredBound (fractionalPos fractionalNeg fractionalDen)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderRationalCutoffMonotonicity (numerator body parameters body_at subst_parameters)
open PrimeRemainderPositiveLaplaceDensity (densityPoint dyadic_density_from_near)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleFamily (stageGrid at_datum scalar_congr kernel_step kernel_numerator_at
  kernel_denominator_at)
open KernelNodesTerm (halfPoint subst_halfPoint)
open KernelNodesIdentity (truncatedExp subst_truncatedExp)
open KernelNodesWeighted (relative subst_relative relative_congr relative_scale)
open KernelNodesStage (stage_argument)
open NodeArgumentsReduction (nodeKernelExp)
open SlackScheduleStage (kernelRoom subst_kernelRoom kernelUnsaturated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The comparison of the representative -/

ipra_subst PrimeRemainderPositiveLaplaceExponentialRepresentative.sample
  [PrimeRemainderPositiveLaplaceExponentialRepresentative.data,
   PrimeRemainderPositiveLaplaceRationalExponential.subst_data]

theorem sample_congr {p p' a a' b b' j j' w w' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p') (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b') (hj : Γ ⊢[PRAAx] j ≐ j') (hw : Γ ⊢[PRAAx] w ≐ w') :
    Γ ⊢[PRAAx] sample p a b j w ≐ sample p' a' b' j' w' := by
  ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hp, ha, hb, hj, hw]

/-- The comparison of the representative (named statement): with `κ(J) = sample(q,N,b,J,W)`,
`|κ(J) - κ(J+c) E_K(h)| ≤ κ(J+c)/2^s` on the real axis. -/
def shiftComparison (q N b J c W h K s : PTm n) : Fm PTm n :=
  relative (sample q N b J W) (qmul (sample q N b (J+c) W) (truncatedExp h K)) (sample q N b (J+c) W)
    (radiusPoint one (unit s))
ipra_subst shiftComparison [subst_sample,subst_relative,subst_qmul,subst_truncatedExp,subst_radiusPoint,subst_unit]

/-- The kernel numerator of the stage `t+1`: `j₀ · 2v₀ ∸ (t+1) · u₀w₀`. -/
def stepNumerator (g₀ : Grid) (t x : PTm n) : PTm n :=
  monus (scalarAt g₀.kernelNumerator x*(two*scalarAt g₀.shiftDenominator x))
    (succ t*(scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x))
ipra_subst stepNumerator [subst_scalarAt]

/-- The drop of the kernel numerator per stage: `u₀ w₀`. -/
def stepShift (g₀ : Grid) (x : PTm n) : PTm n := scalarAt g₀.shiftNumerator x*scalarAt g₀.kernelDenominator x
ipra_subst stepShift [subst_scalarAt]

/-- The common kernel denominator: `w₀ · 2v₀`. -/
def stepDenominator (g₀ : Grid) (x : PTm n) : PTm n := scalarAt g₀.kernelDenominator x*(two*scalarAt g₀.shiftDenominator x)
ipra_subst stepDenominator [subst_scalarAt]

/-- The comparison of the representative at every node `i < M` of the base grid at the datum `x`,
for the numerators of the stages `t+1` and `t`. -/
def windowShift (g₀ : Grid) (M t K s x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶
    shiftComparison (scalarAt g₀.kernelClock (Syn.shift x)) (nodeNum g₀ (var 0) (Syn.shift x))
      (nodeDen g₀ (Syn.shift x)) (stepNumerator g₀ (Syn.shift t) (Syn.shift x)) (stepShift g₀ (Syn.shift x))
      (stepDenominator g₀ (Syn.shift x)) (halfPoint (argument g₀ (var 0) (Syn.shift x))) (Syn.shift K)
      (Syn.shift s))

/-! ### How the stage family reads the stage datum -/

theorem stage_node_num (g₀ : Grid) (i y : PTm n) : nodeNum (stageGrid g₀) i y = nodeNum g₀ i (sndT y) := by
  simp only [nodeNum,nodeDen,stageGrid,at_datum]

theorem stage_kernel (g₀ : Grid) (i y : PTm n) :
    kernel (stageGrid g₀) i y = sample (scalarAt g₀.kernelClock (sndT y)) (nodeNum g₀ i (sndT y))
      (nodeDen g₀ (sndT y)) (scalarAt (stageGrid g₀).kernelNumerator y)
      (scalarAt (stageGrid g₀).kernelDenominator y) := by
  simp only [kernel,nodeNum,nodeDen,stageGrid,at_datum]

theorem stage_coefficient (g₀ : Grid) (j y : PTm n) :
    inst2 (arithmeticCoefficient (stageGrid g₀).source) j y = inst2 (arithmeticCoefficient g₀.source) j (sndT y) := by
  show Syn.subst ![j,y] (arithmeticCoefficient (stageGrid g₀).source) =
    Syn.subst ![j,sndT y] (arithmeticCoefficient g₀.source)
  simp [arithmeticCoefficient,PrimeRemainderHarmonicBound.twistedResidue,stageGrid,at_datum,subst_scalarAt]

/-- The density of the base grid at the datum `z` with the finite prime sum replaced by `S`. -/
def densityAt (g₀ : Grid) (i z S : PTm n) : PTm n :=
  densityPoint (nodeNum g₀ i z) (nodeDen g₀ z) (scalarAt g₀.nearOrder z)
    (succ (scalarAt g₀.nearOrder z+succ (scalarAt g₀.nearOrder z))) (unit (scalarAt g₀.barrierClock z))
    (phi (scalarAt g₀.source.modulus z)*
      (S+nodeNum g₀ i z*fact (scalarAt g₀.source.cutoff z)*scalarAt g₀.centerNeg z))
    (fractionalNeg g₀.source (nodeNum g₀ i z) (nodeDen g₀ z) (meshScale g₀ z) z (scalarAt g₀.centerPos z))
    (fractionalDen g₀.source (nodeNum g₀ i z) z)
ipra_subst densityAt [nodeNum,nodeDen,meshScale,subst_scalarAt,densityPoint,PrimeRemainderPositiveLaplaceDensity.gap,
  fractionalNeg,fractionalDen,PrimeRemainderFractionalHarmonicLog.fractionalLog,
  PrimeRemainderDyadicCutoffBound.meshFactor]

/-- The finite prime sum of the stage coefficient in the density of the node `i` at `y`. -/
def stageSum (g₀ : Grid) (i y : PTm n) : PTm n :=
  numerator (arithmeticCoefficient (stageGrid g₀).source) (succ (integerCutoff g₀ i (sndT y)))
    (nodeNum g₀ i (sndT y)) (nodeDen g₀ (sndT y)) y

theorem stage_density (g₀ : Grid) (i y : PTm n) :
    density (stageGrid g₀) i y = densityAt g₀ i (sndT y) (stageSum g₀ i y) := by
  simp only [density,densityAt,stageSum,fractionalPos,fractionalNeg,fractionalDen,integerCutoff,nodeNum,nodeDen,
    meshScale,stageGrid,at_datum]

/-! ### Congruences in the base datum -/

theorem node_den_congr (g : Grid) {z z' : PTm n} (h : Γ ⊢[PRAAx] z ≐ z') : Γ ⊢[PRAAx] nodeDen g z ≐ nodeDen g z' :=
  congrAp2 powF (scalar_congr _ h) (.eqRefl two)

theorem node_num_congr (g : Grid) (i : PTm n) {z z' : PTm n} (h : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] nodeNum g i z ≐ nodeNum g i z' :=
  congrAdd (node_den_congr g h) (congrAdd (scalar_congr _ h) (.eqRefl i))

theorem integer_cutoff_congr (g : Grid) (i : PTm n) {z z' : PTm n} (h : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] integerCutoff g i z ≐ integerCutoff g i z' :=
  congrSucc (congrAp2 quoF (node_num_congr g i h) (node_den_congr g h))

theorem density_at_congr (g₀ : Grid) (i : PTm n) {z z' S S' : PTm n} (hz : Γ ⊢[PRAAx] z ≐ z')
    (hS : Γ ⊢[PRAAx] S ≐ S') : Γ ⊢[PRAAx] densityAt g₀ i z S ≐ densityAt g₀ i z' S' := by
  ipra_congr (densityAt g₀ (var 0) (var 1) (var 2) : PTm 3) with [Prf.eqRefl i, hz, hS]

theorem shift_parameters (c a b x : PTm n) :
    Syn.shift (parameters c a b x) = parameters (Syn.shift c) (Syn.shift a) (Syn.shift b) (Syn.shift x) := by
  simp only [Syn.shift,subst_parameters]

/-- One row of the finite prime sum does not move with the stage. -/
theorem stage_row_congr (g₀ : Grid) (j c a a' b b' y y' : PTm n) (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (hy : Γ ⊢[PRAAx] sndT y ≐ sndT y') :
    Γ ⊢[PRAAx] inst2 (body (arithmeticCoefficient (stageGrid g₀).source)) j (parameters c a b y) ≐
      inst2 (body (arithmeticCoefficient (stageGrid g₀).source)) j (parameters c a' b' y') := by
  have hw : Γ ⊢[PRAAx] inst2 (arithmeticCoefficient (stageGrid g₀).source) j y ≐
      inst2 (arithmeticCoefficient (stageGrid g₀).source) j y' := by
    rw [stage_coefficient,stage_coefficient]
    exact congrInst2 _ (.eqRefl j) hy
  exact (body_at _ j c a b y).eqTrans ((congrMul (.eqRefl c) (congrMul hw (congrMonus ha (congrMul hb (.eqRefl j))))).eqTrans
    (body_at _ j c a' b' y').eqSymm)

/-- The finite prime sum of the stage coefficient reads the stage datum only through `sndT`. -/
theorem stage_sum_congr (g₀ : Grid) (i y y' : PTm n) (h : Γ ⊢[PRAAx] sndT y ≐ sndT y') :
    Γ ⊢[PRAAx] stageSum g₀ i y ≐ stageSum g₀ i y' := by
  let B := body (arithmeticCoefficient (stageGrid g₀).source)
  let a := nodeNum g₀ i (sndT y)
  let a' := nodeNum g₀ i (sndT y')
  let b := nodeDen g₀ (sndT y)
  let b' := nodeDen g₀ (sndT y')
  have hK : Γ ⊢[PRAAx] succ (integerCutoff g₀ i (sndT y)) ≐ succ (integerCutoff g₀ i (sndT y')) :=
    congrSucc (integer_cutoff_congr g₀ i h)
  have ha : Γ ⊢[PRAAx] a ≐ a' := node_num_congr g₀ i h
  have hb : Γ ⊢[PRAAx] b ≐ b' := node_den_congr g₀ h
  have ha' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift a ≐ Syn.shift a' := ha.shift
  have hb' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift b ≐ Syn.shift b' := hb.shift
  have hy' : Γ.map Fm.shift ⊢[PRAAx] sndT (Syn.shift y) ≐ sndT (Syn.shift y') := by
    simpa [Fm.shift,Syn.shift] using h.shift
  unfold stageSum numerator
  refine (congrAp2 (sumF B) hK (.eqRefl _)).eqTrans (sum_congr_bounded B B _ _ _ (.allI (.impI ?_)))
  rw [shift_parameters,shift_parameters]
  exact stage_row_congr g₀ (var 0) _ _ _ _ _ _ _ ha'.wk hb'.wk hy'.wk

/-- The density of the stage family does not move with the stage. -/
theorem density_step (g₀ : Grid) (i t x : PTm n) :
    Γ ⊢[PRAAx] density (stageGrid g₀) i (pairT (succ t) x) ≐ density (stageGrid g₀) i (pairT t x) := by
  have h : Γ ⊢[PRAAx] sndT (pairT (succ t) x) ≐ sndT (pairT t x) := (snd_pair _ _).eqTrans (snd_pair _ _).eqSymm
  rw [stage_density,stage_density]
  exact density_at_congr g₀ i h (stage_sum_congr g₀ i _ _ h)

/-- The density of a node is a nonnegative real under `sourceReady` and its near row. -/
theorem density_positive (g : Grid) (i x : PTm n) (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearAt g i x) :
    Γ ⊢[PRAAx] positive (density g i x) := by
  let a := nodeNum g i x
  let v := scalarAt g.gridClock x
  let p := scalarAt g.logClock x
  let j := scalarAt g.nearOrder x
  let u := scalarAt g.barrierClock x
  let cneg := scalarAt g.centerNeg x
  let cpos := scalarAt g.centerPos x
  have ha : Γ ⊢[PRAAx] le (unit v) a := le_add_right _ _
  have den := dyadic_density_from_near g.source a v p j x cneg cpos (unit u) ha hs.andE₁
    hs.andE₂.andE₁ (unit_positive u) hs.andE₂.andE₂.andE₂ hn.andE₁ hn.andE₂
  exact den.andE₂.andE₁

/-! ### One node -/

/-- `D (R κ) = κ (D R)`. -/
theorem regroup_weight (D R κ : PTm n) : Γ ⊢[PRAAx] qmul D (qmul R κ) ≐ qmul κ (qmul D R) :=
  (qmul_associative D R κ).eqSymm.eqTrans (qmul_commutative _ _)

/-- `(D (R κ)) E = (κ E) (D R)`. -/
theorem regroup_exp (D R κ E : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul D (qmul R κ)) E ≐ qmul (qmul κ E) (qmul D R) :=
  (qmul_congr (regroup_weight D R κ) (.eqRefl E)).eqTrans
    ((qmul_associative κ (qmul D R) E).eqTrans
      ((qmul_congr (.eqRefl κ) (qmul_commutative (qmul D R) E)).eqTrans (qmul_associative κ E (qmul D R)).eqSymm))

/-- One node of the stage family: the weight comparison between the stages `t+1` and `t` from the
comparison of the representative at the node. -/
theorem node_weight_exp (g₀ : Grid) (i t x K s : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT t x))
    (hn : Γ ⊢[PRAAx] nearAt (stageGrid g₀) i (pairT t x))
    (room : Γ ⊢[PRAAx] kernelUnsaturated g₀ t x)
    (shift : Γ ⊢[PRAAx] shiftComparison (scalarAt g₀.kernelClock x) (nodeNum g₀ i x) (nodeDen g₀ x)
      (stepNumerator g₀ t x) (stepShift g₀ x) (stepDenominator g₀ x) (halfPoint (argument g₀ i x)) K s) :
    Γ ⊢[PRAAx] relative (inst2 (weightBody (stageGrid g₀)) i (pairT (succ t) x))
      (qmul (inst2 (weightBody (stageGrid g₀)) i (pairT t x))
        (truncatedExp (halfPoint (inst2 (argumentBody (stageGrid g₀)) i (pairT t x))) K))
      (inst2 (weightBody (stageGrid g₀)) i (pairT t x)) (radiusPoint one (unit s)) := by
  rw [weight_body_at,weight_body_at,argument_body_at]
  let q := scalarAt g₀.kernelClock x
  let N := nodeNum g₀ i x
  let b := nodeDen g₀ x
  let J := stepNumerator g₀ t x
  let c := stepShift g₀ x
  let W := stepDenominator g₀ x
  let κ₁ := sample q N b J W
  let κ₀ := sample q N b (J+c) W
  let E := truncatedExp (halfPoint (argument g₀ i x)) K
  let D := density (stageGrid g₀) i (pairT t x)
  let R := radiusPoint one N
  have h1 : Γ ⊢[PRAAx] sndT (pairT (succ t) x) ≐ x := snd_pair _ _
  have h0 : Γ ⊢[PRAAx] sndT (pairT t x) ≐ x := snd_pair _ _
  have k1 : Γ ⊢[PRAAx] kernel (stageGrid g₀) i (pairT (succ t) x) ≐ κ₁ := by
    rw [stage_kernel]
    exact sample_congr (scalar_congr _ h1) (node_num_congr g₀ i h1) (node_den_congr g₀ h1)
      (kernel_numerator_at g₀ (succ t) x) (kernel_denominator_at g₀ (succ t) x)
  have k0 : Γ ⊢[PRAAx] kernel (stageGrid g₀) i (pairT t x) ≐ κ₀ := by
    rw [stage_kernel]
    exact sample_congr (scalar_congr _ h0) (node_num_congr g₀ i h0) (node_den_congr g₀ h0)
      ((kernel_step g₀ t x room).eqTrans (congrAdd (kernel_numerator_at g₀ (succ t) x) (.eqRefl _)))
      (kernel_denominator_at g₀ t x)
  have r1 : Γ ⊢[PRAAx] radiusPoint one (nodeNum (stageGrid g₀) i (pairT (succ t) x)) ≐ R := by
    rw [stage_node_num]
    exact radius_congr (.eqRefl one) (node_num_congr g₀ i h1)
  have r0 : Γ ⊢[PRAAx] radiusPoint one (nodeNum (stageGrid g₀) i (pairT t x)) ≐ R := by
    rw [stage_node_num]
    exact radius_congr (.eqRefl one) (node_num_congr g₀ i h0)
  have d1 : Γ ⊢[PRAAx] density (stageGrid g₀) i (pairT (succ t) x) ≐ D := density_step g₀ i t x
  have a0 : Γ ⊢[PRAAx] argument (stageGrid g₀) i (pairT t x) ≐ argument g₀ i x := by
    rw [stage_argument]
    have e := congrInst2 (Γ := Γ) (argumentBody g₀) (.eqRefl i) h0
    simpa only [argument_body_at] using e
  have eE : Γ ⊢[PRAAx] truncatedExp (halfPoint (argument (stageGrid g₀) i (pairT t x))) K ≐ E := by
    ipra_congr (truncatedExp (halfPoint (var 0)) (var 1) : PTm 2) with [a0, Prf.eqRefl K]
  have hD : Γ ⊢[PRAAx] positive D := density_positive (stageGrid g₀) i (pairT t x) hs hn
  have hN : Γ ⊢[PRAAx] le one N := le_trans (unit_positive _) (le_add_right _ _)
  have hR : Γ ⊢[PRAAx] positive R := actual_positive_fraction one N hN
  have sh : Γ ⊢[PRAAx] relative κ₁ (qmul κ₀ E) κ₀ (radiusPoint one (unit s)) := shift
  have scaled := relative_scale _ _ _ _ (qmul D R) sh (positive_multiply _ _ hD hR)
  have w0 : Γ ⊢[PRAAx] qmul κ₀ (qmul D R) ≐
      qmul D (qmul (radiusPoint one (nodeNum (stageGrid g₀) i (pairT t x))) (kernel (stageGrid g₀) i (pairT t x))) :=
    (regroup_weight D R κ₀).eqSymm.eqTrans (qmul_congr (.eqRefl D) (qmul_congr r0.eqSymm k0.eqSymm))
  have w1 : Γ ⊢[PRAAx] qmul κ₁ (qmul D R) ≐
      qmul (density (stageGrid g₀) i (pairT (succ t) x))
        (qmul (radiusPoint one (nodeNum (stageGrid g₀) i (pairT (succ t) x))) (kernel (stageGrid g₀) i (pairT (succ t) x))) :=
    (regroup_weight D R κ₁).eqSymm.eqTrans (qmul_congr d1.eqSymm (qmul_congr r1.eqSymm k1.eqSymm))
  have wE : Γ ⊢[PRAAx] qmul (qmul κ₀ E) (qmul D R) ≐
      qmul (qmul D (qmul (radiusPoint one (nodeNum (stageGrid g₀) i (pairT t x))) (kernel (stageGrid g₀) i (pairT t x))))
        (truncatedExp (halfPoint (argument (stageGrid g₀) i (pairT t x))) K) :=
    (regroup_exp D R κ₀ E).eqSymm.eqTrans
      (qmul_congr (qmul_congr (.eqRefl D) (qmul_congr r0.eqSymm k0.eqSymm)) eE.eqSymm)
  exact relative_congr w1 wE w0 (.eqRefl _) scaled

/-! ### The window -/

/-- `nodeKernelExp` for the stage family between `(t,x)` and `(t+1,x)` on the window `M`, from the
comparison of the representative at every node of the window. -/
theorem stage_kernel_exp (g₀ : Grid) (M t K s x : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT t x))
    (hn : Γ ⊢[PRAAx] nearRows (stageGrid g₀) M (pairT t x))
    (room : Γ ⊢[PRAAx] kernelUnsaturated g₀ t x)
    (shift : Γ ⊢[PRAAx] windowShift g₀ M t K s x) :
    Γ ⊢[PRAAx] nodeKernelExp (weightBody (stageGrid g₀)) (argumentBody (stageGrid g₀)) M K
      (pairT t x) (pairT (succ t) x) s := by
  have hs' : Γ.map Fm.shift ⊢[PRAAx] sourceReady (stageGrid g₀) (pairT (Syn.shift t) (Syn.shift x)) := by
    simpa only [Fm.shift,subst_sourceReady,Syn.shift,subst_pairT] using hs.shift
  have room' : Γ.map Fm.shift ⊢[PRAAx] kernelUnsaturated g₀ (Syn.shift t) (Syn.shift x) := by
    simpa only [Fm.shift,kernelUnsaturated,subst_kernelRoom,Syn.shift,ConciseIPRA.PTm.subst_succ] using room.shift
  unfold nodeKernelExp
  refine .allI (.impI ?_)
  have near : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx]
      nearAt (stageGrid g₀) (var 0) (pairT (Syn.shift t) (Syn.shift x)) := by
    have h := hn.allOpen.wk.impE Prf.hyp0
    simpa only [Syn.shift,subst_pairT] using h
  have row := node_weight_exp g₀ (var 0) (Syn.shift t) (Syn.shift x) (Syn.shift K) (Syn.shift s) hs'.wk near room'.wk
    (shift.allOpen.wk.impE Prf.hyp0)
  simpa only [Syn.shift,subst_pairT,ConciseIPRA.PTm.subst_succ] using row

#print axioms density_step
#print axioms node_weight_exp
#print axioms stage_kernel_exp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpWeights
