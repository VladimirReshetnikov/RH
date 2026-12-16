import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameClassTest
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarDouble

/-! # Order comparison at the explicit scalar-linear double action -/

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

open RationalSymmetricFactorization (symmetric positivePivots)

namespace OrbitMap

variable {U V : OrbitMap n} {R T s Z t J K r : PTm n}

variable {S E F P O C h d : PTm n}

variable {Q I N : PTm n}

open RationalBlockTriangular (matNeg subst_matNeg)

variable {a c m k : PTm n}

def termOrder (U V : OrbitMap n) (W G M R T s J K r p b X Y A S E F h a c m k : PTm n) :=
  let q := p+(b+p)
  let L := V.quotient U p b
  let B := U.rightMap V X Y A p b
  a ≐ c ⟶ respects S S L.matrix q h ⟶ respects E F B.matrix q h ⟶
    L.doubleAction B W G M R T s J K r p b X Y ⟶ le m k

theorem term_le
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (hm : Γ ⊢[PRAAx] lt two M)
    (u : Γ ⊢[PRAAx] U.allowed W M R T p b s) (v : Γ ⊢[PRAAx] V.allowed W M R T p b s)
    (lu : Γ ⊢[PRAAx] respects S S U.matrix (p+(b+p)) h)
    (lv : Γ ⊢[PRAAx] respects S S V.matrix (p+(b+p)) h)
    (x : Γ ⊢[PRAAx] padded S E X Z P O C D p b t d h)
    (y : Γ ⊢[PRAAx] padded S F Y Z P O C D p b t d h)
    (pair : Γ ⊢[PRAAx] liftedPair (metric W p b) (metric G p b) (metric G p b) X Y A M (p+(b+p)))
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X Y Z t)
    (ref : Γ ⊢[PRAAx] matEq (matMul Z Q (p+(b+p)) t r)
      (stack J K (zeroMat p r) p b r) (p+(b+p)) r)
    (eq : Γ ⊢[PRAAx] a ≐ c)
    (first : Γ ⊢[PRAAx] U.termOrder V W G M R T s J K r p b X Y A S E F h a c m k) :
    Γ ⊢[PRAAx] le m k := by
  have ll := respects_transition (special_nonzero v.andE₁) lv lu
  have lr := right_respects (special_nonzero u.andE₁) pair.andE₁ lu lv x.andE₁ y.andE₁
  exact (((first.impE eq).impE ll).impE lr).impE
    (padded_double sg pg ig hm u v lu lv x y pair f ref)

#print axioms term_le

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
