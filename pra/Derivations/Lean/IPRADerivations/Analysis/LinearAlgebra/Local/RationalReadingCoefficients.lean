import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockReading
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarHornerIntegral

/-! # Scalar coefficients of a block polynomial

The column stores lower coefficients in increasing degree. Horner
evaluation reads them in reverse order after an extra leading
coefficient. All evaluations use one fixed local row and depend
only on the coefficients, independently of the argument matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockSchur (blk subst_blk)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalMatrixAlgebra (integralRect subst_integralRect condVal subst_condVal condVal_one condVal_zero)
open RationalMatrixHorner (coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L C d j s : PTm n}

def blockReading : PTm 2 :=
  let z := fstT (var 1)
  let w := sndT (var 1)
  let d := fstT z
  let j := monus d (var 0)
  condVal (eqb j d) (fstT (sndT z))
    (scalarEvaluation (fstT w) (fstT (sndT w)) (sndT (sndT w))
      (blk (sndT (sndT z)) j zero (fstT w)))

def readingArgs (s C d h u L : PTm n) :=
  pairT (pairT d (pairT s C)) (pairT h (pairT u L))

ipra_subst readingArgs [subst_pairT]

theorem blockReading_at (s C d h u L i : PTm n) :
    Γ ⊢[PRAAx] inst2 blockReading i (readingArgs s C d h u L) ≐
      condVal (eqb (monus d i) d) s (scalarEvaluation h u L (blk C (monus d i) zero h)) := by
  unfold readingArgs
  ipra_eval! [blockReading,subst_condVal,subst_eqb,PTm.subst_monus,subst_scalarEvaluation,subst_blk]

theorem blockReading_leading (s C d h u L : PTm n) :
    Γ ⊢[PRAAx] inst2 blockReading zero (readingArgs s C d h u L) ≐ s :=
  (blockReading_at _ _ _ _ _ _ _).eqTrans (condVal_one (eqb_of_eq (monus_zero d)))

theorem blockReading_lower (s C h u L : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] inst2 blockReading (monus d j) (readingArgs s C d h u L) ≐
      scalarEvaluation h u L (blk C j zero h) := by
  ipra_rw [blockReading_at,Common.monus_monus_of_le (le_of_lt hj),
    condVal_zero (eqb_of_ne (Common.ne_of_lt hj))] using [subst_condVal,subst_eqb,
      subst_scalarEvaluation,subst_blk]

theorem blockReading_integral (hp : Γ ⊢[PRAAx] prime p)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L) (hs : Γ ⊢[PRAAx] integral p s)
    (ic : Γ ⊢[PRAAx] integralRect p C (d*h) (one*h)) :
    Γ ⊢[PRAAx] coefficientsIntegral blockReading p d (readingArgs s C d h u L) := by
  unfold coefficientsIntegral
  ipra_enter [_hi] with [hp,row,hs,ic] using [subst_prime,subst_unitBasisEigenrow,
    subst_integral,subst_integralRect,subst_inst2,subst_readingArgs]
  ipra_scope i _ _ shifting [d]
  ipra_rw [blockReading_at] using [subst_integral]
  ipra_cases (lt_or_eq_of_le (Common.monus_le_self d' i)) as [lt,eq] with [hp,row,hs,ic]
  · ipra_rw [condVal_zero (eqb_of_ne (Common.ne_of_lt lt))] using [subst_integral]
    exact integral_scalarEvaluation_blk hp row ic lt
  ipra_rw [condVal_one (eqb_of_eq eq)] using [subst_integral]
  exact hs

#print axioms blockReading_at
#print axioms blockReading_leading
#print axioms blockReading_lower
#print axioms blockReading_integral

end LeanProofs.IPRA.Analysis.RationalSplitColumn
