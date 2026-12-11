import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMellinAffinePower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightNamedKernel
import IPRADerivations.Foundations.FiniteQueryDemand
import IPRADerivations.Core.LogicTactics

/-! Compare the stored Mellin polynomial with the original right-edge time column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightMellinPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at)
open GaussianAffineExponentialFold (polynomialFold valueBody valueData valueFold value_at polynomial_fold_evaluation rowValue)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (coefficient powerF powerData)
open GaussianGammaEulerHeadShift (shifted)
open GaussianPositiveRationalLogarithm (logF data)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaMellinAffinePower (affineRow centered weighted_power_distance)
open TwistThetaMellinFrozenPower (cutoff logSample precision)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightNamedKernel (namedCell named_at namedQuadrature)
open TwistThetaRightPhase (rawPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def logCapBody : PTm 2 := GaussianNameBounds.U logF (data (succ (var 0)) (var 1))
def logCap (H V : PTm n) : PTm n := finiteMaximum logCapBody H V
ipra_subst logCap

theorem log_at_le_cap (H V i : PTm n) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] le (GaussianNameBounds.U logF (data (succ i) V)) (logCap H V) := by
  simpa [logCap, logCapBody, inst2] using finiteMaximum_at logCapBody (x := V) hi

def rowWeight (i k V j p z : PTm n) : PTm n :=
  qmul (radiusPoint one V) (sample (succ k*succ i) V j z p)
def polynomialRow (i k V j p z M L r : PTm n) : PTm n :=
  affineRow (rowWeight i k V j p z) (logSample M L r (succ i) V)
ipra_subst rowWeight
ipra_subst polynomialRow

/-- The exact Gaussian sample and time-mesh factor are shared by the
original right-edge name and the computed Taylor row. -/
theorem cell_distance (i k V j p z M L r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hM : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (hL : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF (data (succ i) V)) L) :
    Γ ⊢[PRAAx] distanceBounded (namedCell i k V j p z (precision M r) w B)
      (rowValue (cutoff M L r) (polynomialRow i k V j p z M L r) (centered (shifted w B) B))
      (num 3) (V*unit r) := by
  let t := radiusPoint one V
  let g := sample (succ k*succ i) V j z p
  let e := rawPhase (precision M r) (shifted w B) B (succ i) V
  let a := rowWeight i k V j p z
  have gBound := (sample_bounds (succ k*succ i) V j z p
    (Common.one_le_mul _ _ (Common.one_le_succ k) (Common.one_le_succ i)) hV hj).andE₁
  have weightBound : Γ ⊢[PRAAx] bounded a one V := by
    exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (one_mul one) (.eqRefl _)
      (bounded_product_one_right hV (radius_bounded one V hV) gBound)
  have align : Γ ⊢[PRAAx] qmul a e ≐ namedCell i k V j p z (precision M r) w B :=
    (qmul_associative t g e).eqTrans ((qmul_congr (.eqRefl _) (qmul_commutative g e)).eqTrans
      (qmul_associative t e g).eqSymm)
  have close := weighted_power_distance (shifted w B) B (succ i) V M L r one V a
    (.andI hB (.andI (Common.one_le_succ i) hV)) hM hL hV weightBound
  exact GaussianRationalDistanceOrder.distance_congr align (.eqRefl _) (one_mul _) (.eqRefl _) close

private def sourceRow : PTm 9 := polynomialRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
def rowBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 7 (var 1))) sourceRow
def rowData (k V j p z M L r : PTm n) : PTm n := pairVector 7 ![k,V,j,p,z,M,L,r]
ipra_subst rowData [pairVector]

theorem polynomial_row_at (i k V j p z M L r : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody i (rowData k V j p z M L r) ≐ polynomialRow i k V j p z M L r := by
  have read := subst_pairVector_eq (Γ := Γ) sourceRow i ![k,V,j,p,z,M,L,r]
  change Γ ⊢[PRAAx] inst2 rowBody i (rowData k V j p z M L r) ≐
    Syn.subst (Matrix.vecCons i ![k,V,j,p,z,M,L,r]) sourceRow at read
  simpa only [sourceRow, subst_polynomialRow, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    (show (![i,k,V,j,p,z,M,L,r] : Fin 9 → PTm n) 5 = z from rfl),
    (show (![i,k,V,j,p,z,M,L,r] : Fin 9 → PTm n) 6 = M from rfl),
    (show (![i,k,V,j,p,z,M,L,r] : Fin 9 → PTm n) 7 = L from rfl),
    (show (![i,k,V,j,p,z,M,L,r] : Fin 9 → PTm n) 8 = r from rfl)] using read

/-- The column buffer is fixed before selecting a rectangle query. -/
def columnPolynomial (H k V j p z M L r : PTm n) : PTm n :=
  polynomialFold rowBody (cutoff M L r) H (rowData k V j p z M L r)

/-- The exact original right-edge quadrature is within `3H/(V·2^r)` of the
stored column polynomial at the same centered rational query. -/
theorem named_column_distance (H k V j p z M L r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hM : Γ ⊢[PRAAx] bounded (coefficient (shifted w B) B) M one)
    (hL : Γ ⊢[PRAAx] le (logCap H V) L) :
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V j p z (precision M r) w B)
      (evaluate (columnPolynomial H k V j p z M L r) (centered (shifted w B) B))
      (H*num 3) (V*unit r) := by
  let K := cutoff M L r
  let x := rowData k V j p z M L r
  let q := centered (shifted w B) B
  have hDen : Γ ⊢[PRAAx] le one (V*unit r) := Common.one_le_mul _ _ hV (unit_positive r)
  have dist : Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V j p z (precision M r) w B)
      (valueFold rowBody K H x q) (H*num 3) (V*unit r) := by
    ipra_qsum_dist [hi] with [hB, hV, hj, hM, hL, hDen]
      using [namedQuadrature, valueFold, K, x, q, Syn.shift]
    ipra_scope i sh Δ
    let ℓ := sh L
    let d := cutoff (sh M) ℓ (sh r)
    let Q := centered (shifted (sh w) (sh B)) (sh B)
    have close := cell_distance i (sh k) (sh V) (sh j) (sh p) (sh z) (sh M) ℓ (sh r) (sh w) (sh B)
      hB hV hj hM (le_trans (log_at_le_cap (sh H) (sh V) i hi) hL)
    have a := named_at (Γ := Δ) i (sh k) (sh V) (sh j) (sh p) (sh z) (precision (sh M) (sh r)) (sh w) (sh B)
    have dataRead := polynomial_row_at (Γ := Δ) i (sh k) (sh V) (sh j) (sh p) (sh z) (sh M) ℓ (sh r)
    have rowRead := (value_at (Γ := Δ) rowBody d (rowData (sh k) (sh V) (sh j) (sh p) (sh z) (sh M) ℓ (sh r)) Q i).eqTrans
      (by ipra_congr (rowValue (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl d, dataRead, .eqRefl Q])
    exact GaussianRationalDistanceOrder.distance_congr a.eqSymm rowRead.eqSymm (.eqRefl _) (.eqRefl _) close
  exact GaussianRationalDistanceOrder.distance_congr (.eqRefl _)
    (polynomial_fold_evaluation rowBody K H x q).eqSymm (.eqRefl _) (.eqRefl _) dist

#print axioms named_column_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightMellinPolynomial
