import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringAssembly
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-!
# The kernel recentring reduced to the recentred coefficients

Notation as in `ChartRecentringHead`: `c_j = c_j(M)` at the datum `y`, `c'_j = c_j(M)` at the datum
`y'`, `r_i` the recentred coefficients of the Taylor polynomial of degree `d` at `y`,
`F'_M(w) = ∑_{j ≤ d'} c'_j w^j` and `H_(d')(v) = ∑_{j ≤ d'} r_j v^j`. Since
`F'_M(v/8) - H_(d')(v) = ∑_{j ≤ d'} (c'_j/8^j - r_j) v^j`, the kernel recentring follows from the
coefficient statement

  `coefficientRecentring … s`:  `|c'_j / 8^j - r_j| ≤ 2^-s` for every `j ≤ d'`.

Proved here, as object derivations for free terms:

* `kernel_of_coefficients`: `ChartRecentringHead.kernelRecentring … k` from
  `coefficientRecentring … s` with the precision `s = (k+3) + (d'+1)`: each summand is at most
  `2^-s` on `|v| ≤ 1`, and `(d'+1) 2^-s ≤ 2^-(k+3)` because `d'+1 ≤ 2^(d'+1)`;
* `coefficient_pole_contradiction`: `ChartRecentringAssembly.chart_pole_contradiction` with the kernel
  recentring replaced by `coefficientRecentring` at every stage of the schedule, at the precision
  `s_t = (k_t+3) + (d'_t+1)`.

What `coefficientRecentring` says about the quadrature. With the nodes `i < M`, weights `w_i`,
`w'_i` (data `y`, `y'`) and arguments `a_i` (the same at both data for the stage family of
`ActualScheduleFamily`, whose argument fields do not read the stage), `c_e = ∑_i w_i a_i^e / e!` and
`r_j = ∑_{l ≤ d-j} c_(j+l) C(j+l,j) 4^l / 8^(j+l)`, so that

  `8^j r_j = ∑_i w_i (a_i^j / j!) E_(d-j)(a_i/2)`,   `E_m(u) = ∑_{l ≤ m} u^l / l!`,

and `c'_j - 8^j r_j = ∑_i (w'_i - w_i E_(d-j)(a_i/2)) a_i^j / j!`. The remaining analytic input is
therefore the comparison, node by node, of the weight of the stage `t+1` (kernel exponent lower by
half the shift) with the weight of the stage `t` times the truncated exponential of half the Taylor
argument; summed against the moments `a_i^j/j!` of the stage `t`, which the wide cap bounds by
`(B+1)/2^j` (`WideCapCoefficients.high_caps`). That node identity and the summation are not done
here.

Not proved here: `coefficientRecentring` (a hypothesis of `kernel_of_coefficients` and, on the
schedule, of `coefficient_pole_contradiction`); `|v| ≤ 1` where displayed. The other hypotheses of
`coefficient_pole_contradiction` are those of `chart_pole_contradiction`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringCoefficients

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_power subst_radiusPoint)
open GaussianRationalHorner (qadd qmul canonical evaluate represents canonical_unique represents_congr
  qmul_represents qmul_canonical subst_qmul subst_evaluate)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical qsub_represents subst_bounded
  subst_distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr rescale_to)
open GaussianRationalReciprocal (power bound_congr bounded_power bounded_product_one_right)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerAlgebra (qmul_commutative power_product)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column subst_column)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRiemannRefinement (termsDistance sum_distance subst_termsDistance)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length subst_buffer)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open ActualScheduleAssembly (densityInputs onSchedule)
open ActualScheduleClock (demand degreeProgram tail)
open ActualScheduleWindow (windowProgram gridGuards)
open FinitePolePilotBox (phaseBody phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement)
open WideCapTruncation (recentred tailBody tailData tail_body_at subst_recentred subst_tailData)
open WideCapAssembly (wideGermInputs)
open ChartRecentringExpansion (tail_term_congr)
open ChartRecentringHead (headValue kernelRecentring subst_headValue subst_kernelRecentring)
open ChartRecentringGuard (constantCap capAt noSlack lengthSum)
open ChartRecentringAssembly (chart_pole_contradiction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The coefficient statement -/

/-- The coefficient recentring (named statement): `|c_j(M,y') / 8^j - r_j(M,d,y)| ≤ 2^-s` for every
`j ≤ d'`. -/
def coefficientRecentring (weight argument : PTm 2) (M d d' y y' s : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift d')) ⟶
    distanceBounded
      (qmul (radiusPoint one (pw (num 8) (var 0))) (column (matrix weight argument) (var 0) (Syn.shift M) (Syn.shift y')))
      (recentred weight argument (Syn.shift M) (Syn.shift d) (Syn.shift y) (var 0)) one (unit (Syn.shift s)))
ipra_subst coefficientRecentring [Syn.shift_subst,Syn.subst_shift]

theorem coefficients_at (weight argument : PTm 2) (M d d' y y' s j : PTm n)
    (h : Γ ⊢[PRAAx] coefficientRecentring weight argument M d d' y y' s) (hj : Γ ⊢[PRAAx] lt j (succ d')) :
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one (pw (num 8) j)) (column (matrix weight argument) j M y'))
      (recentred weight argument M d y j) one (unit s) := by
  ipra_elim h at j with [hj] using [coefficientRecentring]

/-! ### One summand -/

/-- `X V - Y V = (X - Y) V`. -/
theorem qsub_mul_right (X Y V : PTm n) : Γ ⊢[PRAAx] qsub (qmul X V) (qmul Y V) ≐ qmul (qsub X Y) V := by
  let E := rawDen X*rawDen Y
  let F := rawDen V
  have dE : Γ ⊢[PRAAx] le one E := GaussianRationalHorner.positive_product _ _ (raw_den_positive X) (raw_den_positive Y)
  have dF : Γ ⊢[PRAAx] le one F := raw_den_positive V
  have dEF := GaussianRationalHorner.positive_product _ _ dE dF
  have hX := rescale_to X (rawGaussian X) (rawDen X) (rawDen Y) E (raw_represents (Γ := Γ) X) (.eqRefl _)
  have hY := rescale_to Y (rawGaussian Y) (rawDen Y) (rawDen X) E (raw_represents (Γ := Γ) Y) (by unfold E; ipra_ring)
  have hV := raw_represents (Γ := Γ) V
  have left := qsub_represents _ _ _ _ (E*F) dEF (qmul_represents _ _ _ _ _ _ dE dF hX hV)
    (qmul_represents _ _ _ _ _ _ dE dF hY hV)
  have right := qmul_represents _ _ _ _ _ _ dE dF (qsub_represents _ _ _ _ E dE hX hY) hV
  apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qmul_canonical _ _) dEF (hrv := right)
  apply represents_congr (.eqRefl _) (hAB := .eqRefl _) (h := left)
  apply GaussianRootAlgebra.equal_of_values
  all_goals simp only [GaussianRootAlgebra.re_sub,GaussianRootAlgebra.im_sub,GaussianRootAlgebra.re_mul,
    GaussianRootAlgebra.im_mul]; ring

theorem unit_power (v j : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one) : Γ ⊢[PRAAx] bounded (power v j) one one :=
  bound_congr (.eqRefl _) (Order.pw_one_base _) (Order.pw_one_base _) (bounded_power v one one j (le_refl one) hv)

/-- The `j`-th summands of `F'_M(v/8)` and of `H_(d')(v)` differ by `(c'_j/8^j - r_j) v^j`. -/
theorem summand_distance (weight argument : PTm 2) (M d d' y y' s v j : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one)
    (hj : Γ ⊢[PRAAx] lt j (succ d'))
    (hc : Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one (pw (num 8) j)) (column (matrix weight argument) j M y'))
      (recentred weight argument M d y j) one (unit s)) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 GaussianRationalPowerExpansion.termBody j
        (GaussianRationalPowerExpansion.data (buffer weight argument d' M y') d' (qmul (radiusPoint one (num 8)) v)))
      (inst2 (tailBody weight argument) j (tailData zero v d M y)) one (unit s) := by
  let V := power v j
  let R := radiusPoint one (pw (num 8) j)
  let c := column (matrix weight argument) j M y'
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)
  have pu : Γ ⊢[PRAAx] power (qmul (radiusPoint one (num 8)) v) j ≐ qmul R V :=
    (power_product _ _ j).eqTrans (qmul_congr ((radius_power one (num 8) j h8).eqTrans
      (radius_congr (Order.pw_one_base j) (.eqRefl _))) (.eqRefl _))
  have left : Γ ⊢[PRAAx] inst2 GaussianRationalPowerExpansion.termBody j
        (GaussianRationalPowerExpansion.data (buffer weight argument d' M y') d' (qmul (radiusPoint one (num 8)) v)) ≐
      qmul (qmul R c) V := by
    refine (GaussianRationalPowerExpansion.term_body_at _ _ _ _).eqTrans ?_
    unfold GaussianOffDominantTerms.term
    exact (qmul_congr (PrimeRemainderLaplaceCoefficientBuffer.coefficient_at weight argument d' M y' j hj) pu).eqTrans
      ((qmul_associative c R V).eqSymm.eqTrans (qmul_congr (qmul_commutative c R) (.eqRefl V)))
  have right : Γ ⊢[PRAAx] inst2 (tailBody weight argument) j (tailData zero v d M y) ≐
      qmul (recentred weight argument M d y j) V :=
    (tail_body_at weight argument zero v d M y j).eqTrans (tail_term_congr weight argument M d y v (zero_add j))
  have prod := bounded_product_one_right (unit_positive s) hc (unit_power v j hv)
  have moved : Γ ⊢[PRAAx] distanceBounded (qmul (qmul R c) V) (qmul (recentred weight argument M d y j) V) one (unit s) :=
    bound_congr (qsub_mul_right _ _ _).eqSymm (Common.mul_one_right _) (.eqRefl _) prod
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) moved

/-! ### The kernel recentring from the coefficients -/

theorem self_le_power (x : PTm n) : Γ ⊢[PRAAx] le x (pw two x) := by
  have b := binary_length_correct (Γ := Γ) x
  exact le_trans b.andE₁ (pw_le_pw_exp Common.one_le_two b.andE₂)

theorem kernel_point (weight argument : PTm 2) (M d d' y y' k v : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one)
    (h : Γ ⊢[PRAAx] coefficientRecentring weight argument M d d' y y' (succ (k+two)+succ d')) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
      (headValue weight argument M d d' y v) one (unit (succ (k+two))) := by
  have terms : Γ ⊢[PRAAx] termsDistance GaussianRationalPowerExpansion.termBody (tailBody weight argument) (succ d')
      (GaussianRationalPowerExpansion.data (buffer weight argument d' M y') d' (qmul (radiusPoint one (num 8)) v))
      (tailData zero v d M y) one (unit (succ (k+two)+succ d')) := by
    unfold termsDistance
    ipra_enter [hj] with [hv,h] using [GaussianRationalPowerExpansion.subst_data,subst_buffer,subst_qmul,
      subst_radiusPoint,subst_tailData,subst_unit,subst_coefficientRecentring,PTm.subst_num]
    exact summand_distance weight argument (Syn.shift M) (Syn.shift d) (Syn.shift d') (Syn.shift y) (Syn.shift y')
      (succ (Syn.shift k+two)+succ (Syn.shift d')) (Syn.shift v) (var 0) hv hj
      (coefficients_at weight argument (Syn.shift M) (Syn.shift d) (Syn.shift d') (Syn.shift y) (Syn.shift y')
        (succ (Syn.shift k+two)+succ (Syn.shift d')) (var 0) h hj)
  have total := sum_distance GaussianRationalPowerExpansion.termBody (tailBody weight argument) (succ d')
    (GaussianRationalPowerExpansion.data (buffer weight argument d' M y') d' (qmul (radiusPoint one (num 8)) v))
    (tailData zero v d M y) one (unit (succ (k+two)+succ d')) (unit_positive _) terms
  have read : Γ ⊢[PRAAx] sum GaussianRationalPowerExpansion.termBody (succ d')
      (GaussianRationalPowerExpansion.data (buffer weight argument d' M y') d' (qmul (radiusPoint one (num 8)) v)) ≐
      evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v) :=
    (GaussianBivariatePowerExpansion.evaluate_power_sum _ d' _ (buffer_length weight argument d' M y')).eqSymm
  have moved : Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
      (headValue weight argument M d d' y v) (succ d'*one) (unit (succ (k+two)+succ d')) :=
    distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) total
  have small : Γ ⊢[PRAAx] le (succ d'*one*unit (succ (k+two))) (one*unit (succ (k+two)+succ d')) := by
    have base : Γ ⊢[PRAAx] le (unit (succ (k+two))*succ d') (unit (succ (k+two))*pw two (succ d')) :=
      mul_le_mul_left (unit (succ (k+two))) (self_le_power (succ d'))
    have e : Γ ⊢[PRAAx] unit (succ (k+two)+succ d') ≐ unit (succ (k+two))*pw two (succ d') := pw_add two _ _
    exact le_congr (by ipra_ring) (e.eqSymm.eqTrans (one_mul _).eqSymm) base
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _) small moved

/-- The kernel recentring from the coefficient recentring at the precision `(k+3) + (d'+1)`. -/
theorem kernel_of_coefficients (weight argument : PTm 2) (M d d' y y' k : PTm n)
    (h : Γ ⊢[PRAAx] coefficientRecentring weight argument M d d' y y' (succ (k+two)+succ d')) :
    Γ ⊢[PRAAx] kernelRecentring weight argument M d d' y y' k := by
  unfold kernelRecentring
  ipra_enter [hv] with [h] using [subst_coefficientRecentring,subst_buffer,subst_radiusPoint,subst_unit,
    subst_headValue,PTm.subst_num]
  exact kernel_point weight argument _ _ _ _ _ _ (var 0) hv h

/-! ### The finite pole argument from the coefficient recentring -/

/-- `ChartRecentringAssembly.chart_pole_contradiction` with the kernel recentring at every stage
replaced by the coefficient recentring at the precision `s_t = (k_t+3) + (d'_t+1)`. -/
theorem coefficient_pole_contradiction (g : Grid) (phase : PTm 2) (c : PTm 1) (G : PTm 3)
    (T P x B : PTm n) (φ : Fm PTm n)
    (density : Γ ⊢[PRAAx] onSchedule T
      (densityInputs g (windowProgram g (constantCap c)) (demand (constantCap c) noSlack) (var 0)
        (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (germs : Γ ⊢[PRAAx] onSchedule T
      (wideGermInputs G (constantCap c) (demand (constantCap c) noSlack) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))
    (guards : Γ ⊢[PRAAx] onSchedule T
      (gridGuards g (num 32*tail (constantCap c) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (var 0) (Syn.shift x)))
    (coefficients : Γ ⊢[PRAAx] onSchedule T
      (coefficientRecentring (weightBody g) (argumentBody g)
        (inst3 (windowProgram g (constantCap c)) (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (var 0) (ap3 (demand (constantCap c) noSlack) (var 0) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)) (Syn.shift x))
        (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))
        (pairT (var 0) (Syn.shift x)) (pairT (succ (var 0)) (Syn.shift x))
        (succ ((horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))+two)+succ (inst3 degreeProgram (succ (var 0)) (horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x)))))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (horizon (demand (constantCap c) noSlack) T P zero x) x) ≐
      succ (inst3 degreeProgram zero (horizon (demand (constantCap c) noSlack) T P zero x) x))
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (weightBody g) (argumentBody g)
        (inst3 degreeProgram zero (horizon (demand (constantCap c) noSlack) T P zero x) x)
        (inst3 (windowProgram g (constantCap c)) zero (horizon (demand (constantCap c) noSlack) T P zero x) x)
        (pairT zero x))
      (inst3 G zero (horizon (demand (constantCap c) noSlack) T P zero x) x)
      (horizon (demand (constantCap c) noSlack) T P zero x))
    (hs : Γ ⊢[PRAAx] sourceReady g (pairT T x))
    (hn : Γ ⊢[PRAAx] nearRows g (inst3 (windowProgram g (constantCap c)) T P x) (pairT T x))
    (hC : Γ ⊢[PRAAx] length (inst3 G T P x) ≐ succ (inst3 degreeProgram T P x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G T P x) (inst3 degreeProgram T P x)
      (succ (inst3 degreeProgram T P x)))
    (germ : Γ ⊢[PRAAx] diskCap (inst3 G T P x) (num 4) one B one)
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x))) P)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (inst3 (windowProgram g (constantCap c)) T P x) (pairT T x))
    (witness : Γ ⊢[PRAAx] lower
      (sum (phaseBody phase (weightBody g) (argumentBody g)) (inst3 (windowProgram g (constantCap c)) T P x)
        (pairT (succ (inst3 degreeProgram T P x)) (pairT T x)))
      (succ (two*(B+one))) one) :
    Γ ⊢[PRAAx] φ :=
  chart_pole_contradiction g phase c G T P x B φ density germs guards
    (.allI (.impI (kernel_of_coefficients _ _ _ _ _ _ _ _ (coefficients.allOpen.wk.impE Prf.hyp0))))
    hC₀ initial hs hn hC hcan germ final hc witness

#print axioms kernel_of_coefficients
#print axioms coefficient_pole_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartRecentringCoefficients
