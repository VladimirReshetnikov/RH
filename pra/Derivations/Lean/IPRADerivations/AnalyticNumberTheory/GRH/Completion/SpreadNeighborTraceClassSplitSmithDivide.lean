import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryBlock

/-! Exact division by p on ordinary integral cells. Separate the two
signs of the integer numerator and use the exact natural quotient. -/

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

open SpreadNeighborOrdinaryBlock (lt_two_cases)
open RationalArithmetic (select select_zero select_one)
variable {a b x y r : PTm n} {L R H K T : PTm n}
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborSplitWeak (model modelRow supported subst_supported fixed)
open SpreadCodedPAdicIntegrality
open SpreadNeighborSplitWeak (width modulus gram neighbor tower_determinant hensel_of_model)
open SpreadCodedCyclotomicGramInverse (towerLattice)
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells henselLiftOfApprox towerLatticeInv)
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (ofGaussian)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)
open SpreadNeighborSplitWeak (factor middle blocks)
open SpreadCodedLatticeGeometry (splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail
  qDivisible_mul_prime qDivisible_mul_inv_prime)

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open SourceCoefficientReductionSignedScalar (signed signed_congr signed_mul signed_canonical)
open SpreadNeighborCoefficientCount (natural_signed)

private theorem undo_prime_scale (hp : Γ ⊢[PRAAx] prime p) (a b : PTm n)
    (h : Γ ⊢[PRAAx] x ≐ signed (p*a) (p*b)) :
    Γ ⊢[PRAAx] isIntCell (qmul (ofGaussian oneCode p) x) := by
  have u : Γ ⊢[PRAAx] x ≐ qmul (naturalPoint p) (signed a b) := by
    refine h.eqTrans ((qmul_congr (natural_signed p) (.eqRefl _)).eqTrans
      ((signed_mul _ _ _ _).eqTrans (signed_congr ?_))).eqSymm
    ipra_ring
  let c := ofGaussian oneCode p
  let z := signed a b
  have v := (qmul_congr (.eqRefl c) u).eqTrans
    ((qmul_associative c (naturalPoint p) z).eqSymm.eqTrans
      ((qmul_commutative _ _).eqTrans
        ((qmul_congr (.eqRefl z) ((qmul_commutative _ _).eqTrans
          (qmul_naturalPoint_ofGaussian_oneCode (le_trans (le_succ_self one) hp.andE₁)))).eqTrans
          (qmul_one_right _ (signed_canonical _ _)))))
  exact isIntCell_congr v.eqSymm (isIntCell_signed _ _)

private theorem divide_signed (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] x ≐ signed a b)
    (d : Γ ⊢[PRAAx] dvd p (monus a b + monus b a)) :
    Γ ⊢[PRAAx] isIntCell (qmul (ofGaussian oneCode p) x) := by
  let q := quo (monus a b + monus b a) p
  have t := eq_of_dvd' (Common.pos_of_two_le hp.andE₁) d
  refine .orE (le_total a b) ?_ ?_
  · have z : (le a b :: Γ) ⊢[PRAAx] monus a b ≐ zero := Prf.hyp0
    refine undo_prime_scale hp.wk zero q (h.wk.eqTrans (signed_congr ?_))
    unfold q
    ipra_lc natEq z - natEq (eq_add_of_le (Prf.hyp0 (Γ := Γ) (φ := le a b))) - natEq t.wk
  · have z : (le b a :: Γ) ⊢[PRAAx] monus b a ≐ zero := Prf.hyp0
    refine undo_prime_scale hp.wk q zero (h.wk.eqTrans (signed_congr ?_))
    unfold q
    ipra_lc -natEq z + natEq (eq_add_of_le (Prf.hyp0 (Γ := Γ) (φ := le b a))) + natEq t.wk

theorem exact_division (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] isIntCell x)
    (d : Γ ⊢[PRAAx] qDivisible p one x) :
    Γ ⊢[PRAAx] isIntCell (qmul (ofGaussian oneCode p) x) :=
  divide_signed hp (eq_signed_of_isIntCell h) (dvd_congr_left (pw_one p) d.andE₁.andE₂)

#print axioms exact_division

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
