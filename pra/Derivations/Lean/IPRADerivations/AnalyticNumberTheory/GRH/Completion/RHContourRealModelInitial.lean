import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelError

/-! The model cap and precision estimate on the first real chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelInitial

open_ipra
open LeanProofs.IPRA.Analysis
open FinitePolePilotChain (disk_cap_at)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalReciprocal (reciprocal)
open PoleSumChart (polarApart polarCap)
open RHContourRealModelError (chart_error errorNumerator)
open RHContourRealModelGerms (cap_at)
open RHContourRealModelReference (anchor continuedModel)
open ZeroFreeModelChart (zeroFreeBounds zeroFreeChart)
open ZeroFreeModelWeights (reducedList)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem model_cap (K rb f r0 R S c μ F M U V A0 AR A ζ : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 R S c one F)
    (bounds : Γ ⊢[PRAAx] zeroFreeBounds K (anchor f r0 R S) R
      (reducedList (qnegative (reciprocal f)) r0 R) S (reducedList (reciprocal f) r0 S) M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (hζ : Γ ⊢[PRAAx] bounded ζ (num 64) one)
    (wide : Γ ⊢[PRAAx] le (U*num 128*(two*F)) V)
    (hA0 : Γ ⊢[PRAAx] le (num 3*F) A0)
    (hAR : Γ ⊢[PRAAx] le (polarCap R S F M) AR)
    (hA : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F))+two*(A0*AR)) A) :
    Γ ⊢[PRAAx] bounded (continuedModel K rb f r0 R S (qadd c (qmul μ ζ)))
      (errorNumerator R S F M zero A0 AR+A) one := by
  let W := reducedList (qnegative (reciprocal f)) r0 R
  let T := reducedList (reciprocal f) r0 S
  let κ := anchor f r0 R S
  let P := zeroFreeChart K rb κ r0 R W S T c μ zero
  have err : Γ ⊢[PRAAx] distanceBounded (continuedModel K rb f r0 R S (qadd c (qmul μ ζ)))
      (evaluate P ζ) (errorNumerator R S F M zero A0 AR) (pw two (succ zero)) :=
    chart_error K rb κ r0 R W S T c μ zero F M U V (num 64) two A0 AR ζ
      hF hV (by ipra_pos) (le_refl _) far bounds hμ hζ wide (by ipra_le!)
      (by ipra_le! with [wide]) hA0 hAR
  have pcap := cap_at K rb κ r0 R W S T c μ zero F M U V A0 AR A (num 64)
    hF hV far bounds hμ wide hA0 hAR hA (le_refl _)
  exact norm_from_distance_same (le_refl _) (distance_radius_mono_den (le_refl _)
    (pw_one_le Common.one_le_two _) err) (disk_cap_at P _ _ _ _ ζ pcap hζ)

/-- The ratio 128 on the inner evaluation disk supplies seven bits
per coefficient, leaving room for the degree schedule of the real
continuation. -/
theorem near_error (K rb f r0 R S c μ d F M U V A0 AR p ζ : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 R S c one F)
    (bounds : Γ ⊢[PRAAx] zeroFreeBounds K (anchor f r0 R S) R
      (reducedList (qnegative (reciprocal f)) r0 R) S (reducedList (reciprocal f) r0 S) M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (hζ : Γ ⊢[PRAAx] bounded ζ one one)
    (wide : Γ ⊢[PRAAx] le (U*num 128*(two*F)) V)
    (hA0 : Γ ⊢[PRAAx] le (num 3*F) A0)
    (hAR : Γ ⊢[PRAAx] le (polarCap R S F M) AR)
    (clock : Γ ⊢[PRAAx] le (errorNumerator R S F M d A0 AR*unit p) (pw (num 128) (succ d))) :
    Γ ⊢[PRAAx] distanceBounded (continuedModel K rb f r0 R S (qadd c (qmul μ ζ)))
      (evaluate (zeroFreeChart K rb (anchor f r0 R S) r0 R (reducedList (qnegative (reciprocal f)) r0 R)
        S (reducedList (reciprocal f) r0 S) c μ d) ζ) one (unit p) := by
  have err := chart_error K rb (anchor f r0 R S) r0 R (reducedList (qnegative (reciprocal f)) r0 R)
    S (reducedList (reciprocal f) r0 S) c μ d F M U V one (num 128) A0 AR ζ
    hF hV (le_refl _) (by ipra_le!) far bounds hμ hζ wide (by ipra_le!)
    (by ipra_le! with [wide]) hA0 hAR
  exact distance_radius_mono _ _ _ _ _ _ (pw_one_le (by ipra_pos) _) (unit_positive p)
    (le_congr (.eqRefl _) (one_mul _).eqSymm clock) err

#print axioms model_cap
#print axioms near_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealModelInitial
