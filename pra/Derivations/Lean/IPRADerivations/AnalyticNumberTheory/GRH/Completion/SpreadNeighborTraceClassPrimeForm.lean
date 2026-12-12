import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassIncidenceGram

/-! The matrix pI−J at p = m+1. Primality is needed to identify
the trace of the field, but the matrix and its Gram presentation
work for every m. -/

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

open SpreadNeighborIntegral (integral subst_integer)
open SpreadNeighborNumerator (integer_of_signed)
open GaussianTranslatedNonconstant (recode_eq)

def primeBody : PTm 3 := signed (var 2 * eqb (var 0) (var 1)) one

def primeForm (m : PTm n) := table primeBody m m (succ m)

ipra_subst primeForm [subst_table]

theorem prime_at (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (primeForm m) i j ≐ signed (succ m*eqb i j) one := by
  refine (table_lookup primeBody _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [primeBody,subst_signed]

theorem prime_integral (m : PTm n) : Γ ⊢[PRAAx] integral (primeForm m) m := by
  ipra_enter [hi,hj] using [subst_integer,subst_cell,subst_primeForm]
  ipra_rw [prime_at hi hj] using [subst_integer]
  exact integer_of_signed (recode_eq _ (signed_canonical _ _))

theorem prime_cell (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (primeForm m) i j ≐ cell (gram (incidence m) (succ m*succ m) m) i j := by
  refine (prime_at hi hj).eqTrans (Prf.eqTrans ?_ (incidence_gram hi hj).eqSymm)
  unfold potential
  ipra_rw [entered (lt_of_lt_of_le hi (le_succ_self _)),entered (lt_of_lt_of_le hj (le_succ_self _))]
    using [subst_signed]
  exact signed_congr (by ipra_ring)

theorem prime_gram (m : PTm n) :
    Γ ⊢[PRAAx] same (primeForm m) (gram (incidence m) (succ m*succ m) m) m m := by
  ipra_enter [hi,hj] using [subst_cell,subst_gram,subst_incidence,subst_primeForm]
  exact prime_cell hi hj

#print axioms prime_integral
#print axioms prime_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
