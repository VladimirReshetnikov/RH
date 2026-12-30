import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturatedMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftPairingRank

/-! # One determinant product computed in different local forms

The real form, basis and multiplier stay fixed. A prime can use any
rational form D on a different space whose pullback is proportional
to the reference pairing. No projection on the local space is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalFullRankSolver (fullColumns)
open RationalLocalClearing (restrictionCost restriction_product restriction_le_ambient cost_integral)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalDeterminantValuation (det_val_of_matEq)
open RationalDivision (divide)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalLocalLattice (rowLatticeVal rowBasisSpan local_rank width_le)
open RationalLocalOptimalCarry (rowLatticeVal_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMeasuredLattice (metric_order)
open RationalPrimeValuation (nonzero value value_multiply value_power congr_value)
open RationalPrimeValuationOrder (value_divide)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m k Y M p ρ D Z b : PTm n}
  (hp : Γ ⊢[PRAAx] prime p)
  (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
  (a : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
  (hy : Γ ⊢[PRAAx] nonzero (determinant Y k))
  (hm : Γ ⊢[PRAAx] nonzero M)
  (hr : Γ ⊢[PRAAx] nonzero ρ)
  (e : Γ ⊢[PRAAx] matEq (metricGram D Z b k) (scaleMat ρ (pairing H V U m k) k k) k k)

include hp a hr in
/-- An integral local operator can be absorbed in the form. Charge the
original form only on a space containing the image of the local lift. -/
theorem pairing_on_image {T F X d : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (pairing D Z T b k) (scaleMat ρ (pairing H V U m k) k k) k k)
    (hf : Γ ⊢[PRAAx] fullColumns F b d)
    (int : Γ ⊢[PRAAx] integralRect p T b b)
    (image : Γ ⊢[PRAAx] matEq (matMul F X b d k) (matMul T Z b b k) b k) :
    let A := matMul D T b b b
    Γ ⊢[PRAAx] matEq (metricGram A Z b k) (scaleMat ρ (pairing H V U m k) k k) k k ⋏
      le (restrictionCost p A Z b b k) (restrictionCost p D F b b d) := by
  intro A
  have hz := full_of_pairing (partner_pairing_nonzero hr eq a)
  have fee := restriction_product (W := D) hp hz hf image
  have free := le_congr (.eqRefl _) (cost_integral p T b b hp int)
    (restriction_le_ambient T Z b hp (width_le hz))
  refine .andI (matEq_trans ?_ eq) (by ipra_le sl fee + sl free)
  let R := transpose Z b k
  exact matEq_trans (matMul_congr_left Z k b k (matEq_symm (matMul_assoc R D T k b b b)))
    (matMul_assoc (matMul R D k b b) T Z k b b k)

include hp h a hy hm hr e

theorem paired_product_order :
    let g := determinant (gramMatrix (metricGram H V m k) Y k) k
    Γ ⊢[PRAAx] nonzero (determinant (metricGram D Z b k) k) ⋏
      ZT.eq (value p g + value p (multiplier H V U m k M))
        (value p (determinant (metricGram D Z b k) k) + ZT.ofNat two * value p (determinant Y k)
          + ZT.ofNat k * value p (divide M ρ)) := by
  intro g
  have c := compressed_nonzero h a
  have base := gram_matrix_value p _ Y k hp h hy
  have link := congr_value p _ _ hp a (determinant_compressed U h)
  have product := value_multiply p _ _ hp h c
  have u := value_power p M k hp hm
  have v := value_power p ρ k hp hr
  have y := value_multiply p _ _ hp c u.andE₁
  have scaled := value_multiply p _ _ hp v.andE₁ a
  have id := congr_value p _ _ hp scaled.andE₁ (determinant_scaleMat ρ _ k)
  have form := det_val_of_matEq hp e id.andE₁
  have ratio := value_divide p M ρ hp hm hr
  refine .andI form.andE₁ ?_
  unfold multiplier
  ipra_zlc base.andE₂ + y.andE₂ + u.andE₂ - product.andE₂ + link.andE₂ -
    form.andE₂ - id.andE₂ - scaled.andE₂ - v.andE₂ - 𝔞 k * ratio.andE₂

/-- Keep the entire signed order of the residual form on the saturated span. -/
theorem paired_lattice_order :
    let g := determinant (gramMatrix (metricGram H V m k) Y k) k
    let R := metricGram D (rowBasisSpan p Z b k) b k
    Γ ⊢[PRAAx] nonzero (determinant R k) ⋏
      ZT.eq (value p g + value p (multiplier H V U m k M))
        (value p (determinant R k) + ZT.ofNat two * rowLatticeVal p (matMul Z Y b k k) b k
          + ZT.ofNat k * value p (divide M ρ)) := by
  intro g R
  have id := paired_product_order hp h a hy hm hr e
  have pull := metric_order hp id.andE₁
  have hz := full_of_gram id.andE₁
  have change := rowLatticeVal_mul_right p Z Y b k hp (width_le hz) (local_rank hp hz) hy
  refine .andI pull.andE₁ ?_
  ipra_zlc id.andE₂ + pull.andE₂ - 2 * change.andE₂

#print axioms pairing_on_image
#print axioms paired_product_order
#print axioms paired_lattice_order

end LeanProofs.IPRA.Analysis.RationalLiftCompression
