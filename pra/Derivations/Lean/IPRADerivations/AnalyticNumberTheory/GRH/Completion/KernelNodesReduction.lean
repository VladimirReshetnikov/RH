import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelNodesWeighted

/-!
# The coefficient recentring from a per-node kernel comparison

Notation as in `ChartRecentringCoefficients` and `KernelNodesIdentity`: nodes `i < M`, weights
`w_i = weight(i,y)`, `w'_i = weight(i,y')`, arguments `a_i = argument(i,y)`, moments
`c_j = ∑_i w_i a_i^j/j!` at `y`, `c'_j` the same at `y'`, recentred coefficients `r_j` at `y` of
degree `d`, `K_j = (d+1) ∸ j`, `E_K(u) = ∑_{l<K} u^l/l!`.

The open analytic input is one named statement:

  `nodeKernelRecentring … s`:  for every `j ≤ d'` and every node `i < M`,
      `|w'_i - w_i E_(K_j)(a_i/2)| ≤ w_i / 2^s`
  (two-sided on the real axis, `KernelNodesWeighted.relative`): the stage-`(t+1)` kernel sample
  against the stage-`t` sample times the truncated exponential of half the Taylor argument. For
  `j ≤ min(d,d')` the truncation order is `K_j - 1 = d - j`, i.e. `d - d' ≤ d - j ≤ d`.

Proved here, as object derivations for free terms:

* `column_relative`: `|c'_j - 8^j r_j| ≤ c_j / 2^s` for `j ≤ d'`, from the node comparison of
  degree `j`, positivity of the arguments at `y`, and `argumentsAgree` (the arguments at `y'` and
  `y` coincide on the window). It is the weighted sum (`KernelNodesWeighted.sum_relative`) of the
  node comparisons multiplied by the moments `a_i^j/j! ≥ 0`, with
  `8^j r_j = ∑_i w_i E_(K_j)(a_i/2) a_i^j/j!` (`KernelNodesIdentity.recentred_nodes`);
* `coefficients_of_nodes`: `ChartRecentringCoefficients.coefficientRecentring … s` from
  `nodeKernelRecentring … (s+L)`, the moment cap `c_j ≤ 2^L` for `j ≤ d'` (`momentCaps`),
  `argumentsAgree`, and positivity of the weights and arguments at `y` on the window:
  `|c'_j/8^j - r_j| ≤ c_j/(8^j 2^(s+L)) ≤ 2^-s`.

Not proved here (hypotheses of `coefficients_of_nodes`): `nodeKernelRecentring` at precision
`s+L`; `momentCaps` (it follows from `WideCapCoefficients.high_caps` given the coefficient table of
the stage-`t` observation, with `2^L ≥ B+1`); `argumentsAgree` (it holds for
`ActualScheduleFamily.stageGrid`, whose argument programs read only the base datum); positivity of
the weights and arguments at `y` (`PrimeRemainderDyadicLaplaceQuadrature.positive_grid`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesReduction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianPositiveRealArithmetic (positive positiveTerms positive_term positive_multiply subst_positiveTerms)
open GaussianRationalHorner (qmul subst_qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded subst_distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (column columnBody column_entry subst_column)
open GaussianScalarExponentialDiagonal (coefficient)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open WideCapTruncation (recentred subst_recentred)
open ChartRecentringCoefficients (coefficientRecentring qsub_mul_right)
open KernelNodesTerm (halfPoint subst_halfPoint)
open KernelNodesIdentity (truncatedExp subst_truncatedExp nodeBody nodeData nodeSum node_body_at matrix_at
  recentred_nodes)
open KernelNodesWeighted (relative subst_relative relative_congr relative_scale termsRelative sum_relative
  relative_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The named statements -/

/-- The node comparison of degree `j`: for every node `i < M`,
`|w_i(y') - w_i(y) E_((d+1)∸j)(a_i(y)/2)| ≤ w_i(y)/2^s`. -/
def nodeRow (weight argument : PTm 2) (M d y y' s j : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶
    relative (inst2 weight (var 0) (Syn.shift y'))
      (qmul (inst2 weight (var 0) (Syn.shift y))
        (truncatedExp (halfPoint (inst2 argument (var 0) (Syn.shift y))) (monus (succ (Syn.shift d)) (Syn.shift j))))
      (inst2 weight (var 0) (Syn.shift y)) (radiusPoint one (unit (Syn.shift s))))
ipra_subst nodeRow [Syn.shift_subst,Syn.subst_shift]

/-- The per-node kernel recentring (named statement): the node comparison of every degree
`j ≤ d'`. -/
def nodeKernelRecentring (weight argument : PTm 2) (M d d' y y' s : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift d')) ⟶
    nodeRow weight argument (Syn.shift M) (Syn.shift d) (Syn.shift y) (Syn.shift y') (Syn.shift s) (var 0))
ipra_subst nodeKernelRecentring [Syn.shift_subst,Syn.subst_shift]

/-- The Taylor arguments at `y'` and at `y` agree on the window. -/
def argumentsAgree (argument : PTm 2) (M y y' : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ inst2 argument (var 0) (Syn.shift y') ≐ inst2 argument (var 0) (Syn.shift y))
ipra_subst argumentsAgree [Syn.shift_subst,Syn.subst_shift]

/-- The moment cap `c_j(M,y) ≤ 2^L` for `j ≤ d'`. -/
def momentCaps (weight argument : PTm 2) (M d' y L : PTm n) : Fm PTm n := .all
  (lt (var 0) (succ (Syn.shift d')) ⟶
    bounded (column (matrix weight argument) (var 0) (Syn.shift M) (Syn.shift y)) (unit (Syn.shift L)) one)
ipra_subst momentCaps [Syn.shift_subst,Syn.subst_shift]

theorem row_at (weight argument : PTm 2) (M d y y' s j i : PTm n)
    (h : Γ ⊢[PRAAx] nodeRow weight argument M d y y' s j) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] relative (inst2 weight i y')
      (qmul (inst2 weight i y) (truncatedExp (halfPoint (inst2 argument i y)) (monus (succ d) j)))
      (inst2 weight i y) (radiusPoint one (unit s)) := by
  ipra_elim h at i with [hi] using [nodeRow]

theorem nodes_at (weight argument : PTm 2) (M d d' y y' s j : PTm n)
    (h : Γ ⊢[PRAAx] nodeKernelRecentring weight argument M d d' y y' s) (hj : Γ ⊢[PRAAx] lt j (succ d')) :
    Γ ⊢[PRAAx] nodeRow weight argument M d y y' s j := by
  ipra_elim h at j with [hj] using [nodeKernelRecentring]

theorem agree_at (argument : PTm 2) (M y y' i : PTm n) (h : Γ ⊢[PRAAx] argumentsAgree argument M y y')
    (hi : Γ ⊢[PRAAx] lt i M) : Γ ⊢[PRAAx] inst2 argument i y' ≐ inst2 argument i y := by
  ipra_elim h at i with [hi] using [argumentsAgree]

theorem caps_at (weight argument : PTm 2) (M d' y L j : PTm n) (h : Γ ⊢[PRAAx] momentCaps weight argument M d' y L)
    (hj : Γ ⊢[PRAAx] lt j (succ d')) :
    Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y) (unit L) one := by
  ipra_elim h at j with [hj] using [momentCaps]

/-! ### One node, one degree -/

theorem node_relative (weight argument : PTm 2) (M d y y' s j i : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (row : Γ ⊢[PRAAx] nodeRow weight argument M d y y' s j)
    (agree : Γ ⊢[PRAAx] argumentsAgree argument M y y') (ha : Γ ⊢[PRAAx] positiveTerms argument M y) :
    Γ ⊢[PRAAx] relative (inst2 (columnBody (matrix weight argument)) i (pairT j y'))
      (inst2 (nodeBody weight argument) i (nodeData j (monus (succ d) j) y))
      (inst2 (columnBody (matrix weight argument)) i (pairT j y)) (radiusPoint one (unit s)) := by
  have f : Γ ⊢[PRAAx] inst2 (columnBody (matrix weight argument)) i (pairT j y') ≐
      qmul (inst2 weight i y') (coefficient (inst2 argument i y) j) := by
    have e := column_entry (Γ := Γ) (matrix weight argument) i j y'
    rw [matrix_at] at e
    exact e.eqTrans (qmul_congr (.eqRefl _)
      (GaussianScalarExponentialDiagonal.coefficient_congr (agree_at argument M y y' i agree hi) (.eqRefl j)))
  have u : Γ ⊢[PRAAx] inst2 (columnBody (matrix weight argument)) i (pairT j y) ≐
      qmul (inst2 weight i y) (coefficient (inst2 argument i y) j) := by
    have e := column_entry (Γ := Γ) (matrix weight argument) i j y; rw [matrix_at] at e; exact e
  exact relative_congr f.eqSymm (node_body_at weight argument i j (monus (succ d) j) y).eqSymm u.eqSymm (.eqRefl _)
    (relative_scale _ _ _ _ _ (row_at weight argument M d y y' s j i row hi)
      (GaussianPositiveExponentialProduct.positive_coefficient _ j (positive_term argument M y i ha hi)))

/-- `|c'_j - 8^j r_j| ≤ c_j / 2^s` (two-sided, real axis), from the node comparison of degree `j`. -/
theorem column_relative (weight argument : PTm 2) (M d y y' s j : PTm n)
    (row : Γ ⊢[PRAAx] nodeRow weight argument M d y y' s j)
    (agree : Γ ⊢[PRAAx] argumentsAgree argument M y y') (ha : Γ ⊢[PRAAx] positiveTerms argument M y) :
    Γ ⊢[PRAAx] relative (column (matrix weight argument) j M y') (nodeSum weight argument M d y j)
      (column (matrix weight argument) j M y) (radiusPoint one (unit s)) := by
  refine sum_relative _ _ _ _ _ _ _ _ ?_
  unfold termsRelative
  ipra_enter [hi] with [row, agree, ha] using [subst_nodeRow, subst_argumentsAgree, subst_positiveTerms]
  simpa [Syn.shift] using node_relative weight argument _ _ _ _ _ _ (var 0) hi row agree ha

/-! ### The coefficient recentring -/

/-- `|c'_j/8^j - r_j| ≤ 2^-s` from `|c'_j - 8^j r_j| ≤ c_j/2^(s+L)` and `c_j ≤ 2^L`. -/
theorem coefficient_at (weight argument : PTm 2) (M d y y' s L j : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight M y) (ha : Γ ⊢[PRAAx] positiveTerms argument M y)
    (cap : Γ ⊢[PRAAx] bounded (column (matrix weight argument) j M y) (unit L) one)
    (rel : Γ ⊢[PRAAx] relative (column (matrix weight argument) j M y') (nodeSum weight argument M d y j)
      (column (matrix weight argument) j M y) (radiusPoint one (unit (s+L)))) :
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one (pw (num 8) j)) (column (matrix weight argument) j M y'))
      (recentred weight argument M d y j) one (unit s) := by
  let c' := column (matrix weight argument) j M y'
  let c := column (matrix weight argument) j M y
  let R := nodeSum weight argument M d y j
  let R8 := radiusPoint one (pw (num 8) j)
  have p8 : Γ ⊢[PRAAx] le one (pw (num 8) j) := by ipra_pow_le
  have hb : Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (unit (s+L))) c) (one*unit L) (unit (s+L)*one) :=
    bounded_product _ _ _ _ _ _ (unit_positive _) (le_refl one) (radius_bounded one _ (unit_positive _)) cap
  have d2 : Γ ⊢[PRAAx] bounded (qmul (qsub c' R) R8) (one*unit L*one) (unit (s+L)*one*pw (num 8) j) :=
    bounded_product _ _ _ _ _ _ (positive_product _ _ (unit_positive _) (le_refl one)) p8
      (relative_distance c' R _ _ _ (positive_product _ _ (unit_positive _) (le_refl one))
        (positive_multiply _ _ (GaussianPositiveExponentialTermBound.actual_positive_fraction one _ (unit_positive _))
          (PrimeRemainderPositiveLaplaceDisk.positive_moment weight argument j M y hw ha))
        (qmul_canonical _ _) hb rel.andE₁ rel.andE₂)
      (radius_bounded one _ p8)
  have rad : Γ ⊢[PRAAx] le (one*unit L*one*unit s) (one*(unit (s+L)*one*pw (num 8) j)) := by
    unfold unit; ipra_pow_le
  have sub : Γ ⊢[PRAAx] qsub (qmul R8 c') (qmul R8 R) ≐ qmul (qsub c' R) R8 := by ipra_gauss_eq
  exact distance_congr (.eqRefl _) (recentred_nodes weight argument M d y j).eqSymm (.eqRefl _) (.eqRefl _)
    (bound_congr sub.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (positive_product _ _ (positive_product _ _ (unit_positive _) (le_refl one)) p8)
        (unit_positive _) rad d2))

/-- `coefficientRecentring … s` from the per-node kernel recentring at precision `s+L`, the
moment caps `c_j ≤ 2^L`, the agreement of the arguments, and positivity at `y`. -/
theorem coefficients_of_nodes (weight argument : PTm 2) (M d d' y y' s L : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight M y) (ha : Γ ⊢[PRAAx] positiveTerms argument M y)
    (agree : Γ ⊢[PRAAx] argumentsAgree argument M y y')
    (caps : Γ ⊢[PRAAx] momentCaps weight argument M d' y L)
    (nodes : Γ ⊢[PRAAx] nodeKernelRecentring weight argument M d d' y y' (s+L)) :
    Γ ⊢[PRAAx] coefficientRecentring weight argument M d d' y y' s := by
  unfold coefficientRecentring
  ipra_enter [hj] with [hw,ha,agree,caps,nodes] using [subst_positiveTerms,subst_argumentsAgree,
    subst_momentCaps,subst_nodeKernelRecentring,subst_unit,PTm.subst_add]
  exact coefficient_at weight argument _ _ _ _ _ _ (var 0 : PTm (n+1)) hw ha (caps_at weight argument _ _ _ _ _ caps hj)
    (column_relative weight argument _ _ _ _ _ _ (nodes_at weight argument _ _ _ _ _ _ _ nodes hj) agree ha)

#print axioms column_relative
#print axioms coefficients_of_nodes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesReduction
