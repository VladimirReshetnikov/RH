import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeIndexEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct

/-! # The norm of a normalized multiplier

If L(X) takes B onto cA for c = |det B|, then
norm(X) c = c^d |det A|. Cancelling c gives an exact
norm target for the finite search for X. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (width subst_width width_size sameLattice sameLattice_weight weight_mul)
open RationalDeterminantTransfer (scaled_weight absolute_weight)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect integerBasis integer_mul integer_regular)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalOrthogonalBasis (natCode_inj)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E d A B X U V : PTm n}

def targetNorm (A B d : PTm n) := width B d * weight A d
def scaledTarget (A B d : PTm n) := scaleMat (natCode (weight B d)) A d d
def multiplied (E B d X : PTm n) := matMul (regRep E d X) B d d d

ipra_subst targetNorm [subst_width,subst_weight]
ipra_subst scaledTarget [subst_scaleMat,subst_natCode,subst_weight]
ipra_subst multiplied [subst_matMul,subst_regRep]

theorem target_weight (B : PTm n) (ia : Γ ⊢[PRAAx] integerRect A d d)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] weight (scaledTarget A B d) d ≐ weight B d * targetNorm A B d := by
  have w := natCode_inj (rationalEq_trans (rationalEq_symm (absolute_weight (integer_scale (weight B d) ia)))
    (scaled_weight (weight B d) ia))
  exact ipra_chain [w, congrMul (width_size B hd).eqSymm (.eqRefl _), mul_assoc _ _ _]

theorem multiplied_weight (base : Γ ⊢[PRAAx] integerBasis E d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] weight (multiplied E B d X) d ≐ weight B d * norm E d X :=
  (weight_mul (integer_regular base ix) ib).eqSymm.eqTrans (mul_comm _ _)

theorem homothety_norm (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (ib : Γ ⊢[PRAAx] integerRect B d d)
    (pb : Γ ⊢[PRAAx] le one (weight B d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaledTarget A B d) d U V) :
    Γ ⊢[PRAAx] norm E d X ≐ targetNorm A B d := by
  have eq := sameLattice_weight (integer_mul (integer_regular base ix) ib)
    (integer_scale (weight B d) ia) span
  exact Common.mul_cancel_eq (Common.pos_of_one_le pb)
    (ipra_chain [← multiplied_weight base ib ix, eq, target_weight B ia hd])

#print axioms subst_targetNorm
#print axioms subst_scaledTarget
#print axioms subst_multiplied
#print axioms target_weight
#print axioms multiplied_weight
#print axioms homothety_norm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
