import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRestrictionError
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixRounding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowObservation

/-! # Reading a rounded row through a change of basis

Choose the integral row by rounding Q R B on the grid of spacing c.
If B K = I, the error in reading the original row along I has a bound
depending only on c and K, uniformly in both Q and R. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegerRounding

open_ipra
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArithmetic (multiply)
open RationalDivision (subtract subtract_congr)
open RationalEmbeddedLength (entries entries_at restriction_error)
open RationalEntryHeight (height)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul subst_matMul)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_at)
open RationalMatrixTraceAndProjectors (matSub matSub_at)
open RationalRowObservation (read)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B I K d h c k : PTm n}

def roundedRow (R B d Q c : PTm n) :=
  matrix c (scaleMat (natCode Q) (matMul R B one d d) one d) one d

ipra_subst roundedRow [subst_matrix,subst_scaleMat,subst_matMul,subst_natCode]

theorem rounded_integer (R B d Q c : PTm n) :
    Γ ⊢[PRAAx] integerRect (roundedRow R B d Q c) one d :=
  integer_matrix _ _ _ _

theorem rounded_error (R B d Q : PTm n) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) (matMul R B one d d) one d)
      (scaleMat (natCode c) (roundedRow R B d Q c) one d) one d) one d c :=
  matrix_error _ _ _ hc

theorem rounded_read (R Q : PTm n) (hc : Γ ⊢[PRAAx] le one c)
    (fac : Γ ⊢[PRAAx] matEq (matMul B K d d h) I d h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] bounded (embed (subtract (multiply (natCode Q) (read R I d h k))
      (multiply (natCode c) (read (roundedRow R B d Q c) K d h k))))
      (d*(c*succ (height K d h))) one := by
  have hi : Γ ⊢[PRAAx] lt zero one := le_refl one
  have bound := entries_at (restriction_error fac (rounded_error R B d Q hc)) hi hk
  refine bound_congr (embed_congr ?_) (.eqRefl _) (.eqRefl _) bound
  exact (matSub_at _ _ _ _ _ _ hi hk).eqTrans
    (subtract_congr (scaleMat_at _ _ _ _ _ _ hi hk) (scaleMat_at _ _ _ _ _ _ hi hk))

#print axioms rounded_integer
#print axioms rounded_error
#print axioms rounded_read

end LeanProofs.IPRA.Analysis.RationalIntegerRounding
