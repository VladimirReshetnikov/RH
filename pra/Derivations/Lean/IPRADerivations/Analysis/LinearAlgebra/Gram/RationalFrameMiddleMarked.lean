import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScalarClass
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameBodyScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMiddleAction

/-! # A scalar-linear isometry of the marked middle spaces -/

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

def splitAction (E I p b h : PTm n) :=
  let q := p+(b+p)
  matEq (matMul (bodyIn p b) I q b (b*h)) (extend E (bodyIn p b) q q b h) q (b*h) ⋏
    matEq (matMul (midOut p b) E b q (q*h)) (extend I (midOut p b) b b q h) b (q*h)

def markedMap (G H I N K B A M b h r : PTm n) :=
  atLevel G H B A M b ⋏ respects I N B b h ⋏ matEq (matMul B K b b r) K b r

ipra_subst splitAction [subst_matEq,subst_matMul,subst_bodyIn,subst_midOut,subst_extend]
ipra_subst markedMap [subst_atLevel,subst_respects,subst_matEq,subst_matMul]

theorem padded_marked
    (u : Γ ⊢[PRAAx] U.allowed W M R T p b s) (v : Γ ⊢[PRAAx] V.allowed W M R T p b s)
    (lu : Γ ⊢[PRAAx] respects S S U.matrix (p+(b+p)) h)
    (lv : Γ ⊢[PRAAx] respects S S V.matrix (p+(b+p)) h)
    (x : Γ ⊢[PRAAx] padded S E X Z P O C D p b t d h)
    (y : Γ ⊢[PRAAx] padded S F Y Z P O C D p b t d h)
    (pair : Γ ⊢[PRAAx] liftedPair (metric W p b) (metric G p b) (metric H p b) X Y A M (p+(b+p)))
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X Y Z t)
    (i : Γ ⊢[PRAAx] splitAction E I p b h) (j : Γ ⊢[PRAAx] splitAction F N p b h)
    (ref : Γ ⊢[PRAAx] matEq (matMul Z Q (p+(b+p)) t r)
      (stack J K (zeroMat p r) p b r) (p+(b+p)) r) :
    let B := rightFactor U.matrix V.matrix X Y (p+(b+p))
    Γ ⊢[PRAAx] markedMap G H I N K (midBlock B p b) (midBlock (U.rightStep V X A p b) p b) M b h r := by
  have fix := fixed_head_of_padded u v lu lv x y pair.andE₁ f.andE₂.andE₁
  have lin := right_respects (special_nonzero u.andE₁) pair.andE₁ lu lv x.andE₁ y.andE₁
  exact .andI (induced_middle pair f fix)
    (.andI (respects_middle lin j.andE₁ i.andE₂) (middle_fixed fix (factor_fixed f.andE₂.andE₁ ref)))

#print axioms padded_marked

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
