import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedColumn
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortColumnTransport

/-! # The integral quotient vanishes on short tail columns -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra

open RationalArgmin (rationalLE subst_rationalLE)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm ratInv)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalOrthogonalBasis (colVec subst_colVec)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X Y Z A B J m r p T M i : PTm n}

def tailShort (G X m r p T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ le (Syn.shift p) (var 0) ⟶
    rationalLE (quadForm (Syn.shift G) (colVec (Syn.shift X) (Syn.shift m) (var 0)) (Syn.shift m))
      (natCode (Syn.shift T)))

ipra_subst tailShort [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_quadForm,subst_colVec,subst_natCode]

theorem at_tail (hx : Γ ⊢[PRAAx] tailShort G X m r p T)
    (hi : Γ ⊢[PRAAx] lt i r) (hp : Γ ⊢[PRAAx] le p i) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (colVec X m i) m) (natCode T) := by
  ipra_elim hx at i with [hi,hp] using [tailShort,subst_rationalLE,subst_quadForm,subst_colVec,subst_natCode]

theorem tail_zero (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (ig : Γ ⊢[PRAAx] integerMatrix G m) (iz : Γ ⊢[PRAAx] integerRect Z m r)
    (small : Γ ⊢[PRAAx] lt (num 4*T) (M*M))
    (hx : Γ ⊢[PRAAx] tailShort G X m r p T) (hy : Γ ⊢[PRAAx] tailShort G Y m r p T)
    (eq : Γ ⊢[PRAAx] matEq (matSub X Y m r) (scaleMat (natCode M) Z m r) m r) :
    Γ ⊢[PRAAx] tailZero Z m r p := by
  unfold tailZero
  ipra_enter [hi,hp] with [sg,pg,ig,iz,small,hx,hy,eq] using [subst_symmetric,subst_positivePivots,
    subst_integerMatrix,subst_integerRect,subst_tailShort,subst_matEq,subst_matSub,subst_scaleMat,
    subst_natCode,subst_colVec,subst_zeroMat]
  exact RationalLatticeBox.short_column sg pg ig iz small hi (at_tail hx hi hp) (at_tail hy hi hp) eq

#print axioms tail_zero

end LeanProofs.IPRA.Analysis.RationalSplitColumn
