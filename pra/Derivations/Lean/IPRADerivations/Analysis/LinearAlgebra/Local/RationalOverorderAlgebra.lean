import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderAssociativity

/-! # The commutative rational algebra in the enlarged order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 990000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalStarAlgebraTraceForm (isAlgRightUnit isCommRatAlg isAlgAssoc isAlgComm
  subst_algCoords subst_stdCol)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (subst_colOfMat subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T U j k : PTm n}

theorem over_algebra (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ig : Γ ⊢[PRAAx] integerRect G d d) (pg : Γ ⊢[PRAAx] le one (weight G d))
    (hc : Γ ⊢[PRAAx] le one C) (closed : Γ ⊢[PRAAx] overClosed E G d C)
    (unit : Γ ⊢[PRAAx] matEq (matMul G U d d one) (scaleMat (natCode C) e d one) d one) :
    Γ ⊢[PRAAx] isCommRatAlg (overTable E G d C) U d := by
  refine .andI (.andI ?_ (.andI (over_left_unit ord ig pg hc closed unit) ?_)) ?_
  · unfold isAlgRightUnit
    ipra_enter [hj] with [ord,ig,pg,hc,closed,unit] using [subst_orderData,subst_integerRect,
      subst_weight,subst_overClosed,subst_overTable,subst_matEq,subst_matMul,subst_scaleMat,
      subst_natCode,subst_algCoords,subst_stdCol,subst_entry]
    exact over_right_unit ord ig pg hc closed unit hj
  · unfold isAlgAssoc
    ipra_enter [hj,hk] with [ord,ig,pg,hc,closed] using [subst_orderData,subst_integerRect,
      subst_weight,subst_overClosed,subst_overTable,subst_matEq,subst_matMul,subst_entry,
      subst_regRep,subst_colOfMat]
    exact over_assoc ord ig pg hc closed hj hk
  · unfold isAlgComm
    ipra_enter [hj,hk] with [ord,ig,pg,hc,closed] using [subst_orderData,subst_integerRect,
      subst_weight,subst_overClosed,subst_overTable,subst_matEq,subst_matMul,subst_entry]
    exact over_commute ord ig pg hc closed hj hk

#print axioms over_algebra

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
