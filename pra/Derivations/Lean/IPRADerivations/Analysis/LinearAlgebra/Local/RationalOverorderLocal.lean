import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalIntertwiner
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralBasis

/-! # Local integrality of the basis of an overorder

For each integral coordinate vector X in the larger order the
multiplication table intertwines its action with the regular action
of GX/C. Evaluating this locally integral action on the unit shows
that GX/C is locally integral in the original basis. -/

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDivision (reciprocal rationalEq_refl)
open RationalIndependentColumns (integralColumns integral_of_columns)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_regular integral_of_integer)
open RationalLatticeBox (integer_column)
open RationalLocalQuotient (quotient subst_quotient)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_congr_matEq scaleMat_mul_right wellFormedRect_scaleMat)
open RationalMatrixValuation (radicalAt subst_radicalAt nilpotentAt subst_nilpotentAt quotient_intertwiner)
open RationalOrthogonalBasis (subst_colVec)
open RationalPositiveDefiniteInverse (ratInv_mul_right)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg inRegAlg_regRep algCoords_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a d b G C p T e X : PTm n}

theorem over_local_column (ord : Γ ⊢[PRAAx] orderData E a d b) (hp : Γ ⊢[PRAAx] prime p)
    (r : Γ ⊢[PRAAx] radicalAt p E a T d) (t : Γ ⊢[PRAAx] inRegAlg E a d T)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T d e)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] integralRect p (matMul (quotient C G d) X d d one) d one := by
  have link := over_change X ord ig pg hc closed
  have alg := ord.andE₁.andE₁
  have act := integer_regular (over_integral ord ig pg hc closed) ix
  have q := quotient_intertwiner hp alg r t nil (inRegAlg_regRep E a d _ alg.andE₁)
    (integral_of_integer hp ig) (integral_of_integer hp act) hc link (ratInv_mul_right G d pg)
  have ia := integral_of_integer hp ord.andE₂.andE₂.andE₁
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) ?_
    (integralRect_matMul _ _ _ _ _ _ hp q ia)
  exact ipra_chain matEq_trans [
    scaleMat_mul_right (reciprocal (natCode C)) G X d d one,
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (algCoords_regRep E a d _ alg.andE₁)),
    matEq_symm (scaleMat_mul_right _ _ _ _ _ _)]

theorem over_local_basis (ord : Γ ⊢[PRAAx] orderData E a d b) (hp : Γ ⊢[PRAAx] prime p)
    (r : Γ ⊢[PRAAx] radicalAt p E a T d) (t : Γ ⊢[PRAAx] inRegAlg E a d T)
    (nil : Γ ⊢[PRAAx] nilpotentAt p T d e)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C) :
    Γ ⊢[PRAAx] integralRect p (quotient C G d) d d := by
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (matMul_id_right _ _ _)) (integral_of_columns hp ?_)
  unfold integralColumns
  ipra_enter [hj] with [ord,hp,r,t,nil,ig,pg,hc,closed] using [subst_orderData,subst_prime,
    subst_radicalAt,subst_inRegAlg,subst_nilpotentAt,subst_integerRect,subst_weight,subst_overClosed,
    subst_matMul,subst_quotient,subst_identityMat,subst_colVec,subst_integralRect]
  exact over_local_column ord hp r t nil ig pg hc closed (integer_column (integer_identity _) hj)

theorem OrderProgram.basis_local {Δ : List (Fm PTm 1)} {s : OrderProgram} {l R k : PTm 1}
    (ord : Δ ⊢[PRAAx] orderData s.E s.e s.d s.D) (hp : Δ ⊢[PRAAx] prime l)
    (r : Δ ⊢[PRAAx] radicalAt l s.E s.e R s.d) (t : Δ ⊢[PRAAx] inRegAlg s.E s.e s.d R)
    (nil : Δ ⊢[PRAAx] nilpotentAt l R s.d k) :
    Δ ⊢[PRAAx] integralRect l (quotient s.denom s.basis s.d) s.d s.d := by
  ipra_rcases OrderProgram.chosen (p := s) ord as ⟨a,hc,u⟩
  have f := stage_full ord a hc (le_refl _)
  exact over_local_basis ord hp r t nil f.andE₁ f.andE₂ hc (stabilizer_closure ord a hc u)

#print axioms over_local_column
#print axioms over_local_basis
#print axioms OrderProgram.basis_local

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
