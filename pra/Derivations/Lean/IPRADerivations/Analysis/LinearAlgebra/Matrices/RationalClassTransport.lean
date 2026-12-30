import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassRepresentative
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorPieces

/-! # Evaluation and norm of a transported class map

For an equivariant table the representative read at the class
is the transport of the original value. Isometry cancels that
transport from the pairing. The squared operator bound only
pays the stabilizer order once, even when many representatives
could have been used for the same class. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalClassMetric (blocks)
open RationalDivision (rationalEq_refl)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_right_factor metricGram_congr_matEq)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_scaleMat loewnerLe_trans)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMatrixTranspose (transpose_matMul transpose_transpose)
open RationalOperatorBound (factor scale_mono)
open RationalOrderLaws (product_nonneg)
open RationalPositiveDefiniteEquivalence (loewnerLe posSemiDef_of_positivePivots)
open RationalRepresentationOrder (natCode_nonneg_rat)
open RationalSignedInteger (natCode_order)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {o : PTm 2}
  {G H T B j s c i m b V U k z g a : PTm n}

ipra_subst classMap [subst_scaleMat,subst_natCode,subst_inst2,subst_matMul,subst_inject]

def transport (o : PTm 2) (T B j i s m c b z : PTm n) :=
  matMul (classMap o (matMul T B m m b) j s m b z) (read c b i) (s*m) b (c*b)

ipra_subst transport [subst_matMul,subst_read,subst_classMap,PTm.subst_mul]

theorem transported_pair (B b : PTm n)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G T m m) G m m)
    (eq : Γ ⊢[PRAAx] matEq (matMul (read s m j) V m (s*m) k) (matMul T U m m k) m k) :
    Γ ⊢[PRAAx] matEq
      (matMul (matMul (transpose (matMul T B m m b) m b) G b m m)
        (matMul (read s m j) V m (s*m) k) b m k)
      (matMul (matMul (transpose B m b) G b m m) U b m k) b k := by
  unfold metricGram at iso
  ipra_mat_mul [transpose_matMul T B m m b,eq,iso]

theorem transport_evaluation (B b c i : PTm n) (hj : Γ ⊢[PRAAx] lt j s)
    (hq : Γ ⊢[PRAAx] le one (inst2 o j z))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G T m m) G m m)
    (eq : Γ ⊢[PRAAx] matEq (matMul (read s m j) V m (s*m) k) (matMul T U m m k) m k) :
    Γ ⊢[PRAAx] matEq
      (matMul (transpose (transport o T B j i s m c b z) (s*m) (c*b))
        (matMul (blocks o G s m z) V (s*m) (s*m) k) (c*b) (s*m) k)
      (matMul (inject c b i) (matMul (matMul (transpose B m b) G b m m) U b m k) (c*b) b k)
        (c*b) k := by
  have pair := matEq_trans (classMap_evaluation G (matMul T B m m b) V m b k hj hq)
    (transported_pair B b iso eq)
  exact ipra_chain matEq_trans [matMul_congr_left _ _ _ _ (transpose_matMul _ _ _ _ _),
    matMul_assoc _ _ _ _ _ _ _,matEq_matMul (transpose_transpose _ _ _) pair]

theorem transported_gram (B b : PTm n) (hj : Γ ⊢[PRAAx] lt j s)
    (hq : Γ ⊢[PRAAx] le one (inst2 o j z))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G T m m) G m m) :
    Γ ⊢[PRAAx] matEq (metricGram (blocks o G s m z)
      (classMap o (matMul T B m m b) j s m b z) (s*m) b)
      (scaleMat (natCode (inst2 o j z)) (metricGram G B m b) b b) b b :=
  matEq_trans (classMap_gram G _ _ _ hj hq)
    (scaleMat_congr_matEq (rationalEq_refl _) (matEq_trans (metricGram_right_factor _ _ _ _ _ _)
      (metricGram_congr_matEq iso (matEq_refl _ _ _))))

theorem transport_bound (hj : Γ ⊢[PRAAx] lt j s) (hi : Γ ⊢[PRAAx] lt i c)
    (hq : Γ ⊢[PRAAx] le one (inst2 o j z)) (limit : Γ ⊢[PRAAx] le (inst2 o j z) g)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G T m m) G m m)
    (hs : Γ ⊢[PRAAx] symmetric H b) (hp : Γ ⊢[PRAAx] positivePivots H b)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram G B m b) (scaleMat a H b b) b) :
    Γ ⊢[PRAAx] loewnerLe
      (metricGram (blocks o G s m z) (transport o T B j i s m c b z) (s*m) (c*b))
      (scaleMat (multiply (natCode g) a) (tuple H c b) (c*b) (c*b)) (c*b) := by
  have scaled := loewnerLe_scaleMat _ _ _ _ (natCode_nonneg_rat (inst2 o j z)) bound
  have upper := loewnerLe_congr_matEq (matEq_symm (transported_gram B b hj hq iso))
    (scaleMat_scaleMat _ _ _ _ _) scaled
  have price := RationalOrderLaws.rationalLE_mul_nonneg (natCode_nonneg_rat _) ha
    (natCode_order _ _ limit) (RationalArgmin.reflexive a)
  exact factor (product_nonneg (natCode_nonneg_rat g) ha)
    (loewnerLe_trans upper (scale_mono (posSemiDef_of_positivePivots _ _ hs hp) price))
    (read_contraction hs hp hi) (matEq_refl _ _ _)

#print axioms transported_pair
#print axioms transport_evaluation
#print axioms transported_gram
#print axioms transport_bound

end LeanProofs.IPRA.Analysis.RationalTensorColumn
