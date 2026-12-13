import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPolar

/-! The scheduled prime exceeds two. Divide the polarized binary
diagonal by two without losing any p-adic precision. -/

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
open GaussianRationalNaturalScale (naturalPoint natural_point_one)
open SpreadCodedAdaptedNeighbor (adaptedSplitForm adaptedSplitInv adaptedSplitForm_eq_pull
  adapted_split_neighbor_gram_inv adapted_split_neighbor_det_nonzero)
open SpreadCodedShellBounds (tower_lattice_inverse_pair_exact)
open SpreadCodedTraceFamily (omegaBlock omegaMat omegaBlock_add_bar block_omega_adjoint
  integerCells_omegaBlock omegaMat_integer)
open SpreadNeighborOrdinaryBlock (block)
open SpreadNeighborPullAdjoint (pull_adjoint)
open SpreadMatrixTrace (reverse_product)
open SpreadCodedTowerHenselSeed (self_adjoint_block)
open SpreadCodedAdaptedNeighbor (isIntCell_point adaptedTracePartner)

open GaussianRationalNaturalScale (natural_point_add)
open GaussianRationalHorner (ofGaussian)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)

private theorem twice_scalar (x : PTm n) :
    Γ ⊢[PRAAx] qmul (naturalPoint two) x ≐ qadd x x := by
  have v : Γ ⊢[PRAAx] naturalPoint two ≐ qadd qone qone :=
    (natural_congr (by ipra_ring : Γ ⊢[PRAAx] two ≐ one + one)).eqTrans
      ((natural_point_add one one).eqSymm.eqTrans (qadd_congr natural_point_one natural_point_one))
  refine (qmul_congr v (.eqRefl _)).eqTrans ?_
  ipra_gauss_eq

theorem halve_valuation (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt (num 9239) p)
    (hx : Γ ⊢[PRAAx] canonical x) (h : Γ ⊢[PRAAx] qDivisible p r (qadd x x)) :
    Γ ⊢[PRAAx] qDivisible p r x := by
  have d : Γ ⊢[PRAAx] neg (dvd p two) := by
    have h : Γ ⊢[PRAAx] lt two p := by ipra_le! with [hl]
    have e := LeanProofs.IPRA.AnalyticNumberTheory.Euler.rem_small hp.andE₁ h
    exact .impI (lt_irrefl zero _
      (le_congr (.eqRefl _) (e.wk.eqSymm.eqTrans Prf.hyp0) Common.one_le_two))
  have a := reciprocal_integral Common.one_le_two hp d
  have b := qDivisible_congr _ _ (twice_scalar x).eqSymm h
  have u := qDivisible_congr_exp _ _ (zero_add r) (qDivisible_qmul hp a b)
  let y := ofGaussian oneCode (two : PTm n)
  have e := (qmul_associative (Γ := Γ) y (naturalPoint two) x).eqSymm.eqTrans
    ((qmul_commutative _ _).eqTrans
      ((qmul_congr (.eqRefl x) ((qmul_commutative _ _).eqTrans
        (qmul_naturalPoint_ofGaussian_oneCode Common.one_le_two))).eqTrans (qmul_one_right x hx)))
  exact qDivisible_congr _ _ e u

theorem mixed_valuation (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt (num 9239) p)
    (hx : Γ ⊢[PRAAx] integerCells X two) (hi : Γ ⊢[PRAAx] lt i two)
    (h : Γ ⊢[PRAAx] qDivisible p r (cell (pull block X two) i i)) :
    Γ ⊢[PRAAx] qDivisible p r (cell (pull mixedBlock X two) i i) :=
  halve_valuation hp hl (canonical_at (rightMap_canonical _ _ _ _ _) hi hi)
    (qDivisible_congr _ _ (mixed_double hx hi).eqSymm h)

#print axioms halve_valuation
#print axioms mixed_valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
