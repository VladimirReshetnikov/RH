import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPower

/-! The tower uses five prime-power blocks. Assemble the two
integral bases by recursion on the fixed number of factors, with
the exponents and all matrix dimensions still open object terms. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

open SpreadCodedCyclotomicGramInverse (iterWidth iterForm iterWidth_zero iterForm_zero
  iterWidth_succ iterForm_succ towerAlpha towerBeta)
open SpreadNeighborOrdinaryConductor (bases exponents bases_ge_two)
open SpreadNeighborSplitWeak (tower_width)

def factorBases (E : PTm 2) (x : PTm n) : ℕ → Bases n
  | 0 => trivialBases one
  | l+1 =>
    let p := inst2 bases (num l) x
    let e := inst2 E (num l) x
    join (iterWidth bases E (num l) x) (pw p e * pred p)
      (factorBases E x l) (powerBases p e)

theorem valid_factors (E : PTm 2) (x : PTm n) (l : ℕ) :
    Γ ⊢[PRAAx] valid (iterForm bases E (num l) x)
      (iterWidth bases E (num l) x) (factorBases E x l) := by
  induction l with
  | zero =>
    exact valid_congr (iterForm_zero bases E x) (iterWidth_zero bases E x) (diagonal_basis qone one)
  | succ l ih =>
    exact valid_congr (iterForm_succ bases E (num l) x) (iterWidth_succ bases E (num l) x)
      (valid_join ih (valid_power (inst2 E (num l) x) (bases_ge_two (num l) x)))

def towerBases (s e : PTm n) := factorBases (exponents towerAlpha towerBeta) (pairT s e) 5

theorem valid_tower (s e : PTm n) :
    Γ ⊢[PRAAx] valid (residual s e) (halfRank s e) (towerBases s e) := by
  let E := exponents towerAlpha towerBeta
  have w : Γ ⊢[PRAAx] iterWidth bases E (num 5) (pairT s e) ≐ halfRank s e :=
    Common.mul_cancel_eq (Common.pos_of_one_le Common.one_le_two) (tower_width s e)
  exact valid_congr (.eqRefl _) w.eqSymm (valid_factors E (pairT s e) 5)

#print axioms valid_factors
#print axioms valid_tower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
