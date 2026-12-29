import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerCompanion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarHornerIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices

/-! # Local integrality of the Horner companion and the shift

Each column is a standard vector or zero, less a multiple of the
first standard vector. Packing these differences gives well-formed
entries, so the column identities transfer local integrality. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 22600

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockTriangular (zeroMat integralRect_zeroMat)
open RationalColumnList (pack subst_pack)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra
open RationalMatrixScaling (integralRect_scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub integralRect_matSub wellFormedRect_matSub)
open RationalNormalForm (subst_wellFormed)
open RationalOrthogonalBasis (colVec colVec_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p d y j : PTm n}

private theorem packed_differences (X Y : PTm 2) (d y : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (pack (matSub X Y (fstT (var 1)) one) d d (pairT d y)) d d := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi,hj] using [subst_wellFormed,subst_cell,subst_pack,subst_pairT]
  ipra_scope [i,j] _ Δ shifting [d,y]
  refine wellFormed_congr (RationalColumnList.read _ _ hi hj) ?_
  have e : Δ ⊢[PRAAx] inst2 (matSub X Y (fstT (var 1)) one) j (pairT d' y') ≐
      matSub (inst2 X j (pairT d' y')) (inst2 Y j (pairT d' y')) d' one := by
    ipra_eval! [subst_matSub,subst_inst2]
  ipra_rw [e] using [subst_wellFormed,subst_cell]
  exact wellFormedRect_at (wellFormedRect_matSub _ _ _ _) hi (le_refl one)

theorem hornerCompanion_wellFormed (F : PTm 2) (d y : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (hornerCompanion F d y) d d :=
  packed_differences _ _ d y

private theorem axis_integral (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] integralRect p (colVec (identityMat d) d j) d one :=
  integralRect_subMat p _ zero j d one d d (Order.le_of_eq (zero_add d))
    (le_congr (succ_eq_add_one j) (.eqRefl d) hj) (integralRect_identityMat p d hp)

private theorem next_integral (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] integralRect p (condVal (eqb (succ j) d) (zeroMat d one)
      (colVec (identityMat d) d (succ j))) d one := by
  ipra_cases (lt_or_eq_of_le hj) as [low,last] with [hp]
  · ipra_rw [condVal_zero (eqb_of_ne (Common.ne_of_lt low))] using [subst_integralRect]
    exact axis_integral hp low
  ipra_rw [condVal_one (eqb_of_eq last)] using [subst_integralRect]
  exact integralRect_zeroMat _ _ _ hp

theorem hornerCompanion_integral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] coefficientsIntegral F p d y) :
    Γ ⊢[PRAAx] integralRect p (hornerCompanion F d y) d d := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,h] using [subst_prime,subst_coefficientsIntegral,subst_integral,
    subst_cell,subst_hornerCompanion]
  ipra_scope [i,j] _ Δ shifting [p,d,y]
  have first := axis_integral (j := zero) hp (le_trans (Common.one_le_succ j) hj)
  have ic := integralRect_matSub hp (next_integral hp hj)
    (integralRect_scaleMat p' _ _ d' one hp (coefficientsIntegral_at F h hj) first)
  have col := colVec_at (Γ := Δ) (hornerCompanion F d' y') d' j i hi
  have wf := wellFormedRect_at (hornerCompanion_wellFormed F d' y') hi hj
  exact integral_congr (.eqRefl _) col (integral_of_rationalEq hp (wellFormed_congr col wf)
    (matEq_at (hornerCompanion_column F y' hj) hi (le_refl one)) (integralRect_at ic hi (le_refl one)))

theorem shift_integral (d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (hornerCompanion (scalarZero : PTm 2) d zero) d d := by
  refine hornerCompanion_integral hp ?_
  unfold coefficientsIntegral
  ipra_enter [_hi] with [hp] using [subst_prime,subst_integral,subst_inst2]
  simp only [inst2,subst_scalarZero]
  exact integral_zero _ hp

#print axioms hornerCompanion_wellFormed
#print axioms hornerCompanion_integral
#print axioms shift_integral

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
