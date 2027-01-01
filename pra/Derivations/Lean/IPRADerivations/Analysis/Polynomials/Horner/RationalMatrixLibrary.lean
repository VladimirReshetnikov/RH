import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnError
import IPRADerivations.Analysis.Polynomials.Horner.RationalMatrixEvaluation
import IPRADerivations.Foundations.SequenceRowMajor

/-! # Applying one integer matrix to a list of polynomial columns

Use consecutive addresses for the output coordinates of each input
column. The precision for all the inputs depends on the matrix and
the requested output precision. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual
  (close close_at productPrecision product_close)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (flat subst_flat flat_at flat_length)
open GaussianIntegerCells (integerRect)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRightMapRank (rightMap)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A r k m i l H D : PTm n}

private def applyBody : PTm 2 :=
  let p := sndT (var 1)
  let q := sndT p
  let H := entry (fstT (sndT q)) (var 0)
  applyMatrix (fstT (var 1)) (fstT p) (fstT q) H (sndT (sndT q))

def matrixLibrary (A r k H m : PTm n) :=
  flat applyBody (length H) r (pairT A (pairT r (pairT k (pairT H m))))

ipra_subst matrixLibrary [subst_flat,subst_length]

theorem library_length (A r k H m : PTm n) :
    Γ ⊢[PRAAx] length (matrixLibrary A r k H m) ≐ length H*r := flat_length _ _ _ _

theorem library_index (A k m : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length H)) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] lt (i*r+l) (length (matrixLibrary A r k H m)) :=
  le_congr (.eqRefl _) (library_length A r k H m).eqSymm (Order.mul_add_lt_mul hi hl)

theorem library_at (A k m : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length H)) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] entry (matrixLibrary A r k H m) (i*r+l) ≐ entry (applyMatrix A r k (entry H i) m) l := by
  unfold matrixLibrary
  refine (flat_at _ _ _ _ _ _ hi hl).eqTrans ?_
  ipra_eval! [applyBody,subst_entry,subst_applyMatrix]

theorem library_value (z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hA : Γ ⊢[PRAAx] integerRect A r k)
    (hi : Γ ⊢[PRAAx] lt i (length H)) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] value (entry (matrixLibrary A r k H m) (i*r+l)) m z ≐
      cell (rightMap A (evaluated (entry H i) k m z) r k one) l zero := by
  ipra_rw [library_at A k m hi hl] using [subst_value]
  exact applyMatrix_value _ _ hm hA hl

theorem library_close (z Z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hA : Γ ⊢[PRAAx] integerRect A r k)
    (hi : Γ ⊢[PRAAx] lt i (length H)) (hl : Γ ⊢[PRAAx] lt l r)
    (h : Γ ⊢[PRAAx] close (evaluated (entry H i) k m z) Z k zero zero one (productPrecision A r k D)) :
    Γ ⊢[PRAAx] distanceBounded (value (entry (matrixLibrary A r k H m) (i*r+l)) m z)
      (cell (rightMap A Z r k one) l zero) one D :=
  distance_congr (library_value z hm hA hi hl).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (close_at (product_close A r (le_refl one) (le_refl one) hd h) hl)

#print axioms subst_matrixLibrary
#print axioms library_length
#print axioms library_index
#print axioms library_at
#print axioms library_value
#print axioms library_close

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation
