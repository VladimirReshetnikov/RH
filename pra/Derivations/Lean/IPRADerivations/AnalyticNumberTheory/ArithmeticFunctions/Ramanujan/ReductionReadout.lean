import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PowerTrace
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRowIndependence

/-! # Ramanujan row and column reconstruction by companion reduction -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalSyntheticDivision (qmul_congr)
open SourceCoefficientReductionSignedScalar (signed)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumCyclotomicHornerTrace (arithmetic arithmetic_signed)
open TerminalVacuumRamanujanTrace (part)
open TerminalVacuumZetaCoordinate (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j r M s : PTm n}

def dual (q : PTm n) := transpose (reduction q) (phi q) q

ipra_subst dual [subst_transpose,subst_reduction,phi]

-- Keep the positive-conductor argument for existing applications.
set_option linter.unusedVariables false in
theorem in_period (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] lt i q :=
  lt_of_lt_of_le hi (phi_le_self q)

def arithmeticRow (M q i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift q)) ⟶ cell (Syn.shift M) (Syn.shift i) (var 0) ≐
    TerminalVacuumZetaCoordinate.arithmetic (Syn.shift q) (Syn.shift i) (var 0))

def arithmeticColumn (M q j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (phi (Syn.shift q)) ⟶ cell (Syn.shift M) (var 0) (Syn.shift j) ≐
    TerminalVacuumZetaCoordinate.arithmetic (Syn.shift q) (Syn.shift j) (var 0))

ipra_subst arithmeticRow [Syn.subst_shift,Syn.shift_subst,phi,subst_cell,
  TerminalVacuumZetaCoordinate.subst_arithmetic]
ipra_subst arithmeticColumn [Syn.subst_shift,Syn.shift_subst,phi,subst_cell,
  TerminalVacuumZetaCoordinate.subst_arithmetic]

theorem arithmetic_weight (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] lt j q) (hr : Γ ⊢[PRAAx] lt r (phi q)) :
    Γ ⊢[PRAAx] inst2 (TerminalVacuumZetaCoordinate.exactBody coeffBody) r
      (TerminalVacuumZetaCoordinate.data q i (address q j)) ≐
      qmul (cell (reduction q) r j) (TerminalVacuumZetaCoordinate.arithmetic q i r) :=
  (TerminalVacuumZetaCoordinate.coefficient_product (powers q j) (pred (phi q)) q i r).eqTrans
    (qmul_congr (at_power hq hr hj).eqSymm (.eqRefl _))

theorem row_numerator (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j q)
    (row : Γ ⊢[PRAAx] arithmeticRow M q i) :
    Γ ⊢[PRAAx] cell (rightMap M (reduction q) s (phi q) q) i j ≐
      numerator coeffBody q i (phi q) (address q j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  unfold numerator scalarDot
  unfold arithmeticRow at row
  ipra_qsum_congr [hr] with [hq,hj] using [subst_scalarData,subst_reduction,
    subst_address,TerminalVacuumZetaCoordinate.subst_data,phi]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (row.allOpen.wk.impE hr) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (arithmetic_weight (i := Syn.shift i) hq hj hr).eqSymm))

theorem column_numerator (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j s)
    (col : Γ ⊢[PRAAx] arithmeticColumn M q j) :
    Γ ⊢[PRAAx] cell (rightMap (dual q) M q (phi q) s) i j ≐
      numerator coeffBody q j (phi q) (address q i) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  unfold numerator scalarDot
  unfold arithmeticColumn at col
  ipra_qsum_congr [hr] with [hq,hi] using [subst_scalarData,subst_dual,
    subst_address,TerminalVacuumZetaCoordinate.subst_data,phi]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (transpose_lookup _ _ _ _ _ hi hr) (col.allOpen.wk.impE hr)).eqTrans
      (arithmetic_weight (i := Syn.shift j) hq hi hr).eqSymm)

theorem reconstruct_signed (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j q) (leI : Γ ⊢[PRAAx] le i q)
    (row : Γ ⊢[PRAAx] arithmeticRow M q i)
    (eq : Γ ⊢[PRAAx] actual q j (monus q i) ≐ arithmetic q (j+monus q i)) :
    Γ ⊢[PRAAx] cell (rightMap M (reduction q) s (phi q) q) i j ≐
      signed (part true q (j+monus q i)) (part false q (j+monus q i)) :=
  (row_numerator hq hi hj row).eqTrans
    ((numerator_shift j hq leI).eqTrans (eq.eqTrans (arithmetic_signed _ _)))

#print axioms row_numerator
#print axioms column_numerator
#print axioms reconstruct_signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
