import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse

/-! # Pairing two test families through a metric projection

For a basis V with Gram matrix G and projector P, put L = Xᵀ H V
and R = Vᵀ H Y. In coordinates the two identities Xᵀ H P Y = L C
and R = G C use the same coefficient matrix C. Taking determinants
eliminates C, including when either test pairing is singular. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalAlgebra (multiply_commutative multiply_associative multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr
  rationalEq_of_eq rationalEq_refl)
open RationalIndependentColumns (metricLeft metric_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricProjector subst_metricProjector
  metricProjector_self_adjoint metricProjector_idempotent)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V m k : PTm n}

def projected (H V X Y m k : PTm n) :=
  pairing H X (matMul (metricProjector H V m k) Y m m k) m k

ipra_subst projected [subst_pairing,subst_matMul,subst_metricProjector]

theorem projected_factor (H V X Y m k : PTm n) :
    Γ ⊢[PRAAx] matEq (projected H V X Y m k)
      (matMul (pairing H X V m k) (matMul (metricLeft H V m k) Y k m k) k k k) k k := by
  let L := matMul (transpose X m k) H k m m
  have e := matEq_trans (matMul_congr_left Y m m k (matEq_symm (metric_right (Γ := Γ) H V m k)))
    (matMul_assoc V (metricLeft H V m k) Y m k m k)
  exact matEq_trans (matMul_congr_right L k m k e) (matEq_symm (matMul_assoc L V _ k m k k))

theorem pairing_factor_coordinates (Y : PTm n)
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] matEq (pairing H V Y m k)
      (matMul (metricGram H V m k) (matMul (metricLeft H V m k) Y k m k) k k k) k k := by
  let G := metricGram H V m k
  let T := matMul (transpose V m k) H k m m
  have e := matEq_trans (matEq_symm (matMul_assoc (Γ := Γ) G (ratInv G k) T k k k m))
    (matEq_trans (matMul_congr_left T k k m (ratInv_mul_right G k h)) (matMul_id_left T k m))
  exact matEq_trans (matMul_congr_left Y k m k (matEq_symm e))
    (matMul_assoc G (metricLeft H V m k) Y k k m k)

theorem determinant_projected (X Y : PTm n)
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (determinant (metricGram H V m k) k) (determinant (projected H V X Y m k) k))
      (multiply (determinant (pairing H X V m k) k) (determinant (pairing H V Y m k) k)) := by
  let g := determinant (metricGram H V m k) k
  let l := determinant (pairing H X V m k) k
  let c := determinant (matMul (metricLeft H V m k) Y k m k) k
  have e := rationalEq_trans (determinant_congr_matEq _ _ k (projected_factor (Γ := Γ) H V X Y m k))
    (determinant_matMul _ _ k)
  have f := rationalEq_trans (determinant_congr_matEq _ _ k (pairing_factor_coordinates Y h))
    (determinant_matMul _ _ k)
  have swap : Γ ⊢[PRAAx] multiply g (multiply l c) ≐ multiply l (multiply g c) :=
    (multiply_associative g l c).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative g l) (.eqRefl c)).eqTrans (multiply_associative l g c))
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl g) e)
    (rationalEq_trans (rationalEq_of_eq swap)
      (rationalEq_multiply_congr (rationalEq_refl l) (rationalEq_symm f)))

/-- For a symmetric metric the same matrix pairs the projected tests. -/
theorem projected_both (X Y : PTm n)
    (s : Γ ⊢[PRAAx] symmetric H m)
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k)) :
    let P := metricProjector H V m k
    Γ ⊢[PRAAx] matEq (projected H V X Y m k)
      (pairing H (matMul P X m m k) (matMul P Y m m k) m k) k k := by
  intro P
  have e := matEq_trans (matMul_congr_left P m m m (matEq_symm (metricProjector_self_adjoint H V m k s h)))
    (matEq_trans (matMul_assoc H P P m m m m)
      (matMul_congr_right H m m m (metricProjector_idempotent H V m k h)))
  refine matEq_trans ?_ (pairing_isometry H _ P X Y m m k e)
  let T := transpose X m k
  exact matEq_trans (matEq_symm (matMul_assoc _ P Y k m m k))
    (matMul_congr_left Y k m k (matMul_assoc T H P k m m m))

#print axioms projected_factor
#print axioms pairing_factor_coordinates
#print axioms determinant_projected
#print axioms projected_both

end LeanProofs.IPRA.Analysis.RationalMetricPairing
