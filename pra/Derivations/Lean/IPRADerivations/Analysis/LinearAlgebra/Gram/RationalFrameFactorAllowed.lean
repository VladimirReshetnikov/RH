import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitFactors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorShear

/-! # Compare two representatives through their induced middle map -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_mul integer_neg integer_add)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {W G H L X Y D A B M q p b : PTm n}

/-- The two integral lifts have the same reduction and pull the target form
back to the indicated source forms. Only the first inverse is used. -/
def liftedPair (W G H X Y A M q : PTm n) :=
  nonzero (determinant X q) ⋏ integerMatrix X q ⋏ integerMatrix (ratInv X q) q ⋏
    integerMatrix A q ⋏ matEq (matSub Y X q q) (scaleMat (natCode M) A q q) q q ⋏
    matEq (metricGram W X q q) G q q ⋏ matEq (metricGram W Y q q) H q q

ipra_subst liftedPair [subst_nonzero,subst_determinant,subst_integerMatrix,subst_ratInv,
  subst_matEq,subst_matSub,subst_scaleMat,subst_natCode,subst_metricGram]

namespace OrbitMap

variable {U V : OrbitMap n} {R T s Z t : PTm n}

def rightStep (U V : OrbitMap n) (X A p b : PTm n) :=
  let L := V.quotient U p b
  factorStep L.matrix L.step X A (p+(b+p))

theorem right_atLevel
    (pair : Γ ⊢[PRAAx] liftedPair (metric W p b) G H X Y A M (p+(b+p)))
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X Y Z t) :
    let q := p+(b+p)
    Γ ⊢[PRAAx] atLevel G H (rightFactor U.matrix V.matrix X Y q) (U.rightStep V X A p b) M q := by
  unfold liftedPair at pair
  ipra_rcases pair as ⟨nz,x,inv,a,e,gx,gy⟩
  exact factor_atLevel f.andE₁.andE₁ nz x inv a e gx gy f.andE₂.andE₂

theorem induced_middle
    (pair : Γ ⊢[PRAAx] liftedPair (metric W p b) (metric G p b) (metric H p b) X Y A M (p+(b+p)))
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X Y Z t)
    (fix : Γ ⊢[PRAAx] matEq (matMul (rightFactor U.matrix V.matrix X Y (p+(b+p)))
      (headIn p b) (p+(b+p)) (p+(b+p)) p) (headIn p b) (p+(b+p)) p) :
    let B := rightFactor U.matrix V.matrix X Y (p+(b+p))
    Γ ⊢[PRAAx] atLevel G H (midBlock B p b) (midBlock (U.rightStep V X A p b) p b) M b :=
  middle_atLevel (right_atLevel pair f) fix

#print axioms right_atLevel
#print axioms induced_middle

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
