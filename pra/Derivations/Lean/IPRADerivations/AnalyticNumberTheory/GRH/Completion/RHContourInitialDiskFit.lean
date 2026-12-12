import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialFit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelInitial

/-! The initial comparison with the continued model is needed on
the disk of radius 64. The low-degree model chart is used only on
the unit disk, where its stronger geometric rate is available. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDiskFit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalReciprocal (reciprocal)
open PoleSumChart (polarApart polarCap polarRadius)
open RHContourInitialFit (fit)
open RHContourRealModelError (errorNumerator)
open RHContourRealModelInitial (model_cap near_error)
open RHContourRealModelReference (anchor continuedModel)
open ZeroFreeModelChart (zeroFreeBounds zeroFreeChart)
open ZeroFreeModelWeights (reducedList)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def approximation (P K rb f r0 Ru Rt c μ e : PTm n) : Fm PTm n :=
  .all (bounded (var 0) (num 64) one ⟶
    distanceBounded (evaluate (Syn.shift P) (var 0))
      (continuedModel (Syn.shift K) (Syn.shift rb) (Syn.shift f) (Syn.shift r0)
        (Syn.shift Ru) (Syn.shift Rt) (qadd (Syn.shift c) (qmul (Syn.shift μ) (var 0))))
      one (unit (Syn.shift e)))

def chart (K rb f r0 Ru Rt c μ d : PTm n) :=
  zeroFreeChart K rb (anchor f r0 Ru Rt) r0 Ru (reducedList (qnegative (reciprocal f)) r0 Ru)
    Rt (reducedList (reciprocal f) r0 Rt) c μ d

def cap (Ru Rt F M A0 AR A : PTm n) := errorNumerator Ru Rt F M zero A0 AR+A

ipra_subst approximation [Syn.shift_subst,Syn.subst_shift]
ipra_subst chart
ipra_subst cap [errorNumerator,polarRadius,subst_length]

theorem of_approximation (P K rb f r0 Ru Rt c μ d F M U V A0 AR A e : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c one F)
    (bounds : Γ ⊢[PRAAx] zeroFreeBounds K (anchor f r0 Ru Rt) Ru
      (reducedList (qnegative (reciprocal f)) r0 Ru) Rt (reducedList (reciprocal f) r0 Rt) M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (wide : Γ ⊢[PRAAx] le (U*num 128*(two*F)) V)
    (hA0 : Γ ⊢[PRAAx] le (num 3*F) A0)
    (hAR : Γ ⊢[PRAAx] le (polarCap Ru Rt F M) AR)
    (hA : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F))+two*(A0*AR)) A)
    (clock : Γ ⊢[PRAAx] le (errorNumerator Ru Rt F M d A0 AR*unit e) (pw (num 128) (succ d)))
    (near : Γ ⊢[PRAAx] approximation P K rb f r0 Ru Rt c μ e) :
    Γ ⊢[PRAAx] fit P (chart K rb f r0 Ru Rt c μ d) K rb f r0 Ru Rt c μ
      (cap Ru Rt F M A0 AR A) e := by
  unfold fit
  ipra_enter [hv] with [hF,hV,far,bounds,hμ,wide,hA0,hAR,hA,clock]
    using [polarCap,errorNumerator,polarRadius,subst_length]
  refine .andI (near.allOpen.wk.impE hv) (.andI ?_ (.impI ?_))
  · exact model_cap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF hV far bounds hμ hv wide hA0 hAR hA
  · exact near_error _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF.wk hV.wk far.wk bounds.wk hμ.wk
      Prf.hyp0 wide.wk hA0.wk hAR.wk clock.wk

#print axioms of_approximation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDiskFit
