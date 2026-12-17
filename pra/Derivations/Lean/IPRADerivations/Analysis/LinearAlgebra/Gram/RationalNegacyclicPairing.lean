import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicReflection

/-! # Traces of products of powers with conjugates -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matNeg subst_matNeg matNeg_congr_matEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_id)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_at)
open private matNeg_neg from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {h i j t : PTm n}

theorem shifted_trace (pos : Γ ⊢[PRAAx] le one t) (ht : Γ ⊢[PRAAx] lt t (h+h))
    (ne : Γ ⊢[PRAAx] neg (t ≐ h)) :
    Γ ⊢[PRAAx] rationalEq (matTrace (shiftMatrix h t) h) scalarZero := by
  ipra_rcases lt_or_le t h as low | high with [pos,ht,ne]
  · exact rationalEq_of_eq (trace_zero pos low)
  have split := split_high high ht
  have strict := Order.lt_of_le_of_ne high (.impI (ne.wk.impE Prf.hyp0.eqSymm))
  have zeroTrace := trace_zero (Common.one_le_monus_of_lt _ _ strict) split.andE₂
  have hh : le h t :: Γ ⊢[PRAAx] le one h := by ipra_le! with [split.andE₂]
  ipra_rw [split.andE₁] using [RationalArgmin.subst_rationalEq,subst_matTrace,subst_shiftMatrix]
  exact rationalEq_trans (rationalEq_of_eq (matTrace_congr_matEq (shift_wrap _ hh)))
    (neg_trace_zero (rationalEq_of_eq zeroTrace))

theorem gram_cell (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis h) (conjugation h) h) i j ≐
      matTrace (matNeg (shiftMatrix h (monus h i+j)) h h) h := by
  refine (basisTraceGram_at _ _ _ _ _ hi hj).eqTrans (matTrace_congr_matEq ?_)
  refine matEq_trans (matMul_congr_left _ _ _ _ (conjugate_regular hi))
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_of_eq (basis_at hj))) ?_)
  exact matEq_trans (matMul_neg_left _ _ _ _ _) (matNeg_congr_matEq (shift_product _ hj))

theorem gram_diagonal (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] cell (basisTraceGram (basis h) (conjugation h) h) i i ≐ natCode h := by
  have hh : Γ ⊢[PRAAx] le one h := by ipra_le! with [hi]
  have size := ((add_comm (monus h i) i).eqTrans
    (eq_add_of_le (le_of_lt hi)).eqSymm).eqTrans (zero_add h).eqSymm
  refine (gram_cell hi hi).eqTrans (Prf.eqTrans (matTrace_congr_matEq ?_) (matTrace_id h))
  ipra_rw [size] using [subst_matEq,subst_matNeg,subst_shiftMatrix]
  exact matEq_trans (matNeg_congr_matEq (shift_wrap zero hh))
    (matEq_trans (matNeg_neg _ h h) (shift_zero h))

theorem gram_off (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (off : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rationalEq (cell (basisTraceGram (basis h) (conjugation h) h) i j) scalarZero := by
  have lo := le_trans (Common.one_le_monus_of_lt _ _ hi) (le_add_right _ j)
  have bound := add_bound (Common.monus_le_self h i) hj
  have dim := (add_comm (monus h i) i).eqTrans (eq_add_of_le (le_of_lt hi)).eqSymm
  refine rationalEq_trans (rationalEq_of_eq (gram_cell hi hj)) (neg_trace_zero
    (shifted_trace lo bound (.impI ?_)))
  exact off.wk.impE (add_left_cancel (dim.wk.eqTrans Prf.hyp0.eqSymm))

#print axioms gram_diagonal
#print axioms gram_off

end LeanProofs.IPRA.Analysis.RationalNegacyclic
