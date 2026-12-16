import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTermOrder

/-! # Equality of two indices from the class and double coset order comparisons -/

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

theorem same_lifted_form
    (pair : Γ ⊢[PRAAx] liftedPair W G H X Y A M q) (eq : Γ ⊢[PRAAx] H ≐ G) :
    Γ ⊢[PRAAx] liftedPair W G G X Y A M q := by
  ipra_rw [eq] at pair using [subst_liftedPair]
  exact pair

theorem same_lifted_metric
    (pair : Γ ⊢[PRAAx] liftedPair (metric W p b) (metric G p b) (metric H p b) X Y A M (p+(b+p)))
    (eq : Γ ⊢[PRAAx] H ≐ G) :
    Γ ⊢[PRAAx] liftedPair (metric W p b) (metric G p b) (metric G p b) X Y A M (p+(b+p)) := by
  apply same_lifted_form pair
  ipra_rw [eq] using [subst_metric]

theorem term_index
    (sg : Γ ⊢[PRAAx] symmetric G b) (pg : Γ ⊢[PRAAx] positivePivots G b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (hm : Γ ⊢[PRAAx] lt two M)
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
    (inv : Γ ⊢[PRAAx] integerMatrix (ratInv Y (p+(b+p))) (p+(b+p)))
    (form : Γ ⊢[PRAAx] a ≐ c ⟶ H ≐ G)
    (left : Γ ⊢[PRAAx] U.classOrder V G H I N K M p b h r X Y A a c)
    (right : Γ ⊢[PRAAx] V.classOrder U H G N I K M p b h r Y X (matNeg A (p+(b+p)) (p+(b+p))) c a)
    (first : Γ ⊢[PRAAx] U.termOrder V W G M R T s J K r p b X Y A S E F h a c m k)
    (second : Γ ⊢[PRAAx] V.termOrder U W G M R T s J K r p b Y X
      (matNeg A (p+(b+p)) (p+(b+p))) S F E h c a k m) :
    Γ ⊢[PRAAx] m ≐ k := by
  have same := class_index u v lu lv x y pair f i j ref ny iy inv left right
  have eq := form.impE same
  have both := same_lifted_metric pair eq
  have g := reverse_factors u v pair.andE₁ ny f
  have l := term_le (m := m) (k := k) sg pg ig hm u v lu lv x y both f ref same first
  have r' := term_le (m := k) (k := m) sg pg ig hm v u lv lu y x (reverse_lift both ny iy inv) g ref same.eqSymm second
  exact le_antisymm l r'

#print axioms term_index

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
