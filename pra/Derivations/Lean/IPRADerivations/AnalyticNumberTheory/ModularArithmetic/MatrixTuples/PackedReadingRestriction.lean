import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionPrecision
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationReading

/-! # Restricting a common reading to a frame's precision

The same row and the same coordinate matrices work at every lower
precision. In particular, each basis matrix keeps its eigenvalue. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalMatrixValuation (lowerAt subst_actsLeft)
open RationalSlicedFrame (responsePrecision)
open RationalSplitColumn (hasLeftValue subst_hasLeftValue hasLeftValue_of_actsLeft
  basisEigenrow subst_basisEigenrow basisEigenrow_at unitBasisEigenrow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s s' E u h L m T r U V W l l' e k : PTm n}

theorem hasLeftValue_lower (hs : Γ ⊢[PRAAx] le s' s)
    (val : Γ ⊢[PRAAx] hasLeftValue p s T h L) :
    Γ ⊢[PRAAx] hasLeftValue p s' T h L := by
  unfold hasLeftValue at val
  ipra_obtain act := val with [hs] using [subst_actsLeft,subst_hasLeftValue]
  exact hasLeftValue_of_actsLeft (a := var 0) (lowerAt hs act)

theorem basisEigenrow_lower (hs : Γ ⊢[PRAAx] le s' s)
    (eig : Γ ⊢[PRAAx] basisEigenrow p s E h L) :
    Γ ⊢[PRAAx] basisEigenrow p s' E h L := by
  unfold basisEigenrow
  ipra_enter [hi] with [hs,eig] using [subst_basisEigenrow,subst_hasLeftValue,subst_entry]
  exact hasLeftValue_lower hs (basisEigenrow_at eig hi)

theorem unitBasisEigenrow_lower (hs : Γ ⊢[PRAAx] le s' s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h L) :
    Γ ⊢[PRAAx] unitBasisEigenrow p s' E u h L := by
  ipra_obtain ⟨iu,il,norm,eig⟩ := row
  exact .andI iu (.andI il (.andI (lowerAt hs norm) (basisEigenrow_lower hs eig)))

theorem rationalReading_lower (hs : Γ ⊢[PRAAx] le s' s)
    (read : Γ ⊢[PRAAx] rationalReading p s m T r U V W) :
    Γ ⊢[PRAAx] rationalReading p s' m T r U V W := by
  ipra_obtain ⟨iu,iv,iw,sec,act⟩ := read
  exact .andI iu (.andI iv (.andI iw (.andI (lowerAt hs sec) (lowerAt hs act))))

theorem responsePrecision_mono (e k : PTm n) (hl : Γ ⊢[PRAAx] le l l') :
    Γ ⊢[PRAAx] le (responsePrecision l e k) (responsePrecision l' e k) :=
  add_le_add_right _ hl

theorem responsePrecision_le (hl : Γ ⊢[PRAAx] le l l')
    (hs : Γ ⊢[PRAAx] le (responsePrecision l' e k) s) :
    Γ ⊢[PRAAx] le (responsePrecision l e k) s :=
  le_trans (responsePrecision_mono e k hl) hs

#print axioms hasLeftValue_lower
#print axioms basisEigenrow_lower
#print axioms unitBasisEigenrow_lower
#print axioms rationalReading_lower
#print axioms responsePrecision_mono
#print axioms responsePrecision_le

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
