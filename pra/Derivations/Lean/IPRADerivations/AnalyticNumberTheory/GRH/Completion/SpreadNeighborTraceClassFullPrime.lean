import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPowerForm

/-! The redundant exponent is useful for products of conductors.
Retain all p columns, but only the first p blocks of incidence p.
These compute the Gram table pI−J on a full residue system. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SpreadNeighborKronecker (term data subst_data)
open GaussianRationalBlockSums (blockBody sum_blocks)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMatrixFiniteSums (scalarBody)
open GaussianRationalRightMapRank (right_map_cell)
open SpreadNeighborIntegral (integral subst_integer)
open SpreadNeighborNumerator (integer_of_signed)
open GaussianTranslatedNonconstant (recode_eq)

def complete (p : PTm n) := table primeBody p p p

ipra_subst complete [subst_table]

theorem complete_at (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (complete p) i j ≐ signed (p*eqb i j) one := by
  refine (table_lookup primeBody _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [primeBody,subst_signed]

theorem complete_integral (p : PTm n) : Γ ⊢[PRAAx] integral (complete p) p := by
  ipra_enter [hi,hj] using [subst_integer,subst_cell,subst_complete]
  ipra_rw [complete_at hi hj] using [subst_integer]
  exact integer_of_signed (recode_eq _ (signed_canonical _ _))

theorem leading_blocks (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j p)
    (hk : Γ ⊢[PRAAx] le k (succ p)) :
    Γ ⊢[PRAAx] sum (blockBody scalarBody) k (blockData p i j) ≐ potential k i j := by
  ipra_binduct_upto k using [subst_sum,subst_potential,subst_blockData]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans (initial _ _).eqSymm
  · ipra_step [ih,ht] with [hi,hj,hk] using [subst_sum,subst_potential,subst_blockData]
    exact (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih (grouped (lt_of_lt_of_le ht hk) hi hj)).eqTrans (advance _ _ _))

theorem prefix_gram (hi : Γ ⊢[PRAAx] lt i p) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] cell (gram (incidence p) (succ p*p) p) i j ≐ potential p i j := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((sum_blocks scalarBody (succ p) p (arg p i j)).eqTrans (leading_blocks hi hj (le_succ_self _))))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [hi,hj] using [subst_arg,subst_incidence,subst_adjoint,
    GaussianRationalMatrixFiniteSums.subst_scalarData]
  have u := lt_of_lt_of_le ht (mul_le_mul_left _ (le_succ_self _))
  exact (term _ ht hi _).eqTrans (term _ u hi _).eqSymm

theorem complete_gram (p : PTm n) :
    Γ ⊢[PRAAx] same (complete p) (gram (incidence p) (succ p*p) p) p p := by
  ipra_enter [hi,hj] using [subst_cell,subst_gram,subst_incidence,subst_complete]
  refine (complete_at hi hj).eqTrans (Prf.eqTrans ?_ (prefix_gram hi hj).eqSymm)
  unfold potential
  ipra_rw [entered hi,entered hj] using [subst_signed]
  exact signed_congr (by ipra_ring)

#print axioms complete_integral
#print axioms complete_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
