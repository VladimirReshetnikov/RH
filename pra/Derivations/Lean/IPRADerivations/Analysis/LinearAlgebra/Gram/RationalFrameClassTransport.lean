import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMiddleInverse

/-! # An integral isomorphism between the marked middle lattices -/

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

open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (inversePair subst_inversePair integer_identity)
open RationalResidualBlock (integer_of_matEq)

def markedIso (G H I N K B L A M b h r : PTm n) :=
  markedMap G H I N K B A M b h r ⋏ inversePair B L b

ipra_subst markedIso [subst_markedMap,subst_inversePair]

theorem mid_integer_of_level
    (a : Γ ⊢[PRAAx] atLevel G H (midBlock B p b) A M b) :
    Γ ⊢[PRAAx] integerMatrix (midBlock B p b) b :=
  integer_of_matEq (wellFormedRect_matMul _ _ b (p+(b+p)) b) a.andE₂.andE₁
    (integer_add (integer_identity b) (integer_scale M a.andE₁))

theorem padded_iso
    (u : Γ ⊢[PRAAx] U.allowed W M R T p b s) (v : Γ ⊢[PRAAx] V.allowed W M R T p b s)
    (lu : Γ ⊢[PRAAx] respects S S U.matrix (p+(b+p)) h)
    (lv : Γ ⊢[PRAAx] respects S S V.matrix (p+(b+p)) h)
    (x : Γ ⊢[PRAAx] padded S E X Z P O C D p b t d h)
    (y : Γ ⊢[PRAAx] padded S F Y Z P O C D p b t d h)
    (pair : Γ ⊢[PRAAx] liftedPair (metric W p b) (metric G p b) (metric H p b) X Y A M (p+(b+p)))
    (f : Γ ⊢[PRAAx] U.factored V W M R T p b s X Y Z t)
    (i : Γ ⊢[PRAAx] splitAction E I p b h) (j : Γ ⊢[PRAAx] splitAction F N p b h)
    (ref : Γ ⊢[PRAAx] matEq (matMul Z Q (p+(b+p)) t r)
      (stack J K (zeroMat p r) p b r) (p+(b+p)) r)
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y (p+(b+p))))
    (iy : Γ ⊢[PRAAx] integerMatrix Y (p+(b+p)))
    (inv : Γ ⊢[PRAAx] integerMatrix (ratInv Y (p+(b+p))) (p+(b+p))) :
    Γ ⊢[PRAAx] markedIso G H I N K (U.middleChange V X Y p b) (V.middleChange U Y X p b)
      (midBlock (U.rightStep V X A p b) p b) M b h r := by
  have direct := padded_marked u v lu lv x y pair f i j ref
  have g := reverse_factors u v pair.andE₁ ny f
  have back := padded_middle v u lv lu y x (reverse_lift pair ny iy inv) g
  exact .andI direct (.andI (mid_integer_of_level direct.andE₁)
    (.andI (mid_integer_of_level back) (padded_inverse u v lu lv x y pair f ny iy inv)))

#print axioms padded_iso

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
