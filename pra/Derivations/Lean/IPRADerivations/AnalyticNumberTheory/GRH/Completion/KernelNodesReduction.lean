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
  have r := row_at weight argument M d y y' s j i row hi
  have hμ : Γ ⊢[PRAAx] positive (coefficient (inst2 argument i y) j) :=
    GaussianPositiveExponentialProduct.positive_coefficient _ j (positive_term argument M y i ha hi)
  have sc := relative_scale _ _ _ _ _ r hμ
  have f : Γ ⊢[PRAAx] inst2 (columnBody (matrix weight argument)) i (pairT j y') ≐
      qmul (inst2 weight i y') (coefficient (inst2 argument i y) j) := by
    have e := column_entry (Γ := Γ) (matrix weight argument) i j y'
    rw [matrix_at] at e
    exact e.eqTrans (qmul_congr (.eqRefl _)
      (GaussianScalarExponentialDiagonal.coefficient_congr (agree_at argument M y y' i agree hi) (.eqRefl j)))
  have u : Γ ⊢[PRAAx] inst2 (columnBody (matrix weight argument)) i (pairT j y) ≐
      qmul (inst2 weight i y) (coefficient (inst2 argument i y) j) := by
    have e := column_entry (Γ := Γ) (matrix weight argument) i j y
    rw [matrix_at] at e
    exact e
  exact relative_congr f.eqSymm (node_body_at weight argument i j (monus (succ d) j) y).eqSymm u.eqSymm
    (.eqRefl _) sc

/-- `|c'_j - 8^j r_j| ≤ c_j / 2^s` (two-sided, real axis), from the node comparison of degree `j`. -/
theorem column_relative (weight argument : PTm 2) (M d y y' s j : PTm n)
    (row : Γ ⊢[PRAAx] nodeRow weight argument M d y y' s j)
    (agree : Γ ⊢[PRAAx] argumentsAgree argument M y y') (ha : Γ ⊢[PRAAx] positiveTerms argument M y) :
    Γ ⊢[PRAAx] relative (column (matrix weight argument) j M y') (nodeSum weight argument M d y j)
      (column (matrix weight argument) j M y) (radiusPoint one (unit s)) := by
  have terms : Γ ⊢[PRAAx] termsRelative (columnBody (matrix weight argument)) (nodeBody weight argument)
      (columnBody (matrix weight argument)) M (pairT j y') (nodeData j (monus (succ d) j) y) (pairT j y)
      (radiusPoint one (unit s)) := by
    unfold termsRelative
    refine .allI (.impI ?_)
    have row' : Γ.map Fm.shift ⊢[PRAAx] nodeRow weight argument (Syn.shift M) (Syn.shift d) (Syn.shift y)
        (Syn.shift y') (Syn.shift s) (Syn.shift j) := by
      simpa only [Fm.shift,subst_nodeRow,Syn.shift] using row.shift
    have agree' : Γ.map Fm.shift ⊢[PRAAx] argumentsAgree argument (Syn.shift M) (Syn.shift y) (Syn.shift y') := by
      simpa only [Fm.shift,subst_argumentsAgree,Syn.shift] using agree.shift
    have ha' : Γ.map Fm.shift ⊢[PRAAx] positiveTerms argument (Syn.shift M) (Syn.shift y) := by
      simpa only [Fm.shift,subst_positiveTerms,Syn.shift] using ha.shift
    have h := node_relative weight argument (Syn.shift M) (Syn.shift d) (Syn.shift y) (Syn.shift y') (Syn.shift s)
      (Syn.shift j) (var 0) Prf.hyp0 row'.wk agree'.wk ha'.wk
    simpa [Syn.shift] using h
  exact sum_relative _ _ _ _ _ _ _ _ terms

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
  let ε := radiusPoint one (unit (s+L))
  let R8 := radiusPoint one (pw (num 8) j)
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := le_of_eq_add (d := num 7) (by ipra_ring)
  have p8 : Γ ⊢[PRAAx] le one (pw (num 8) j) := GaussianPolynomialPerturbation.power_positive (num 8) j h8
  have hX : Γ ⊢[PRAAx] positive (qmul ε c) :=
    positive_multiply _ _ (GaussianPositiveExponentialTermBound.actual_positive_fraction one _ (unit_positive _))
      (PrimeRemainderPositiveLaplaceDisk.positive_moment weight argument j M y hw ha)
  have hb : Γ ⊢[PRAAx] bounded (qmul ε c) (one*unit L) (unit (s+L)*one) :=
    bounded_product _ _ _ _ _ _ (unit_positive _) (le_refl one) (radius_bounded one _ (unit_positive _)) cap
  have d1 : Γ ⊢[PRAAx] distanceBounded c' R (one*unit L) (unit (s+L)*one) :=
    relative_distance c' R (qmul ε c) _ _ (positive_product _ _ (unit_positive _) (le_refl one)) hX
      (qmul_canonical _ _) hb rel.andE₁ rel.andE₂
  have d2 : Γ ⊢[PRAAx] bounded (qmul (qsub c' R) R8) (one*unit L*one) (unit (s+L)*one*pw (num 8) j) :=
    bounded_product _ _ _ _ _ _ (positive_product _ _ (unit_positive _) (le_refl one)) p8 d1
      (radius_bounded one _ p8)
  have e : Γ ⊢[PRAAx] unit (s+L) ≐ unit s*unit L := pw_add two s L
  have rad : Γ ⊢[PRAAx] le (one*unit L*one*unit s) (one*(unit (s+L)*one*pw (num 8) j)) :=
    le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] unit L*unit s*pw (num 8) j ≐
        one*(unit s*unit L*one*pw (num 8) j)).eqTrans
      (congrMul (.eqRefl one) (congrMul (congrMul e.eqSymm (.eqRefl one)) (.eqRefl _))))
      (mul_le_mul_left (unit L*unit s) p8)
  have d3 : Γ ⊢[PRAAx] bounded (qmul (qsub c' R) R8) one (unit s) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ (positive_product _ _ (unit_positive _) (le_refl one)) p8)
      (unit_positive _) rad d2
  have sub : Γ ⊢[PRAAx] qsub (qmul R8 c') (qmul R8 R) ≐ qmul (qsub c' R) R8 :=
    (qsub_congr (qmul_commutative _ _) (qmul_commutative _ _)).eqTrans (qsub_mul_right _ _ _)
  have d4 : Γ ⊢[PRAAx] distanceBounded (qmul R8 c') (qmul R8 R) one (unit s) :=
    bound_congr sub.eqSymm (.eqRefl _) (.eqRefl _) d3
  exact distance_congr (.eqRefl _) (recentred_nodes weight argument M d y j).eqSymm (.eqRefl _) (.eqRefl _) d4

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
