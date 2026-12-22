import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarChosenGain

/-! # Returning from the selected mesh to the original scalar comparison

The two factorial ratios and the denominator of the original base
logarithm cancel. Only the mesh error remains, at a cost of one third
of a loss unit. In particular a signed comparison on its own suffices
for the near bound, without constructing a determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassTransfer

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CenteredGeometricPrimeModelGuard (totient_positive)
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_scale_separation totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs harmonicHorizon)
open TerminalGainCofinalSource (data)
open TerminalGainScalarAmounts (amount amounts errorUnit)
open TerminalGainScalarMesh (ready compare_both errorBound)
open TerminalGainScalarMeshBudget (rate)
open TerminalGainScalarObservations (gainAmount)
open TerminalJoinNearBound (left right loss)
open TerminalRateClearing (denominator exact_scale common)

variable {Γ : List (Fm PTm 1)}

private theorem cancel (J S V F H K b r C m U R X Y gp gn E e T W w : PTm 1)
    (hV : Γ ⊢[PRAAx] le one V) (positive : Γ ⊢[PRAAx] le one (J*S*V*F))
    (scale : Γ ⊢[PRAAx] K*b ≐ H*J*S*C*U)
    (ht : Γ ⊢[PRAAx] T ≐ C*(m*U)*X)
    (hw : Γ ⊢[PRAAx] W ≐ C*(m*U)*Y)
    (loss : Γ ⊢[PRAAx] w ≐ C*E)
    (mesh : Γ ⊢[PRAAx] le (V*F*X+V*H*gn) (V*F*Y+V*H*gp+e) ⋏
      le (V*F*Y+V*H*gp) (V*F*X+V*H*gn+e))
    (paid : Γ ⊢[PRAAx] le (num 3*(m*U)*e) (V*F*E)) :
    ((Γ ⊢[PRAAx] le (K*r*m*b*gp) (K*r*m*b*gn+J*S*F*R)) →
        (Γ ⊢[PRAAx] le (num 3*r*T) (num 3*r*W+num 3*R+r*w))) ∧
      ((Γ ⊢[PRAAx] le (num 3*r*T+r*w) (num 3*r*W+num 3*R)) →
        (Γ ⊢[PRAAx] le (K*r*m*b*gp) (K*r*m*b*gn+J*S*F*R))) := by
  constructor
  · intro price
    ipra_rw [ht,hw,loss]
    apply Common.mul_cancel_le positive
    ipra_le 𝔞 (num 3*V)*sl price + 𝔞 (num 3*r*C*m*U*J*S)*sl mesh.andE₁ + 𝔞 (r*C*J*S)*sl paid with
      𝔞 (num 3*V*r*m)*(𝔞 gp-𝔞 gn)*natEq scale
  · intro scalar
    ipra_rw [ht,hw,loss] at scalar
    apply Common.mul_cancel_le (Common.one_le_mul (num 3) V (Common.one_le_succ two) hV)
    ipra_le 𝔞 (J*S*V*F)*sl scalar + 𝔞 (num 3*r*C*m*U*J*S)*sl mesh.andE₂ + 𝔞 (r*C*J*S)*sl paid with
      𝔞 (num 3*V*r*m)*(𝔞 gn-𝔞 gp)*natEq scale

def test (s : Inputs) (x t B M L r R : PTm 1) :=
  let o := data s x t B zero
  let J := phi s.leftModulus*(o.far*fact x)
  let K := denominator s x t B
  let g (i : Bool) := gainAmount i (atNear s x t) (length o.places) (totalPlaceCount x) x M L
  le (K*r*o.lifts*o.base*g true) (K*r*o.lifts*o.base*g false+J*fact o.far*fact L*R)

/-- Paying the mesh error in either direction costs one third of a
loss unit. A bound at the original observations with that much room
therefore implies the signed test at every admissible mesh. -/
theorem transfer_both (s : Inputs) (x t B M L r R : PTm 1)
    (oneRight : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (clocks : let o := data s x t B zero
      Γ ⊢[PRAAx] ready (atNear s x t) (length o.places) (totalPlaceCount x) M L (rate o.far)) :
    ((Γ ⊢[PRAAx] test s x t B M L r R) →
      (Γ ⊢[PRAAx] le (num 3*r*left s x t B) (num 3*r*right s x t B+num 3*R+r*loss s x t B))) ∧
    ((Γ ⊢[PRAAx] le (num 3*r*left s x t B+r*loss s x t B) (num 3*r*right s x t B+num 3*R)) →
      (Γ ⊢[PRAAx] test s x t B M L r R)) := by
  let o := data s x t B zero
  let cfg := atNear s x t
  let u := length o.places
  let c := totalPlaceCount x
  let J := phi s.leftModulus*(o.far*fact x)
  let S := fact o.far
  let V := rate o.far
  let F := fact L
  let H := fact (harmonicHorizon cfg)
  let g (i : Bool) := gainAmount i cfg u c x M L
  have far := fixed_scale_separation s x t B srcF srcG large hB
  have hx := far.andE₁
  have hn : Γ ⊢[PRAAx] le x o.far :=
    le_trans (le_base_pw (Common.one_le_succ (num 999999))) far.andE₂.andE₁
  have hJ : Γ ⊢[PRAAx] le one J := Common.one_le_mul _ _ (totient_positive s.leftModulus srcF.andE₁)
    (Common.one_le_mul _ _ (le_trans hx hn) (factorial_positive x))
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos using [V,rate]
  have pos : Γ ⊢[PRAAx] le one (J*S*V*F) := Common.one_le_mul _ _
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ hJ (factorial_positive _)) hV) (factorial_positive _)
  have clear := exact_scale s x t B srcF srcG large hB
  have h := amounts cfg u c x o.lifts o.baseLogDen o.baseLogNum (Γ := Γ) oneRight
  have mesh := compare_both cfg u c x M L V hx hn clocks
  have paid := TerminalGainScalarCofinalBudget.paid s x t B zero L oneRight srcF srcG large hB
  exact cancel J S V F H (denominator s x t B) o.base r (common s x t) o.lifts
    (pw o.baseLogDen (num 4)) R (amount true cfg u c x) (amount false cfg u c x) (g true) (g false)
    (errorUnit cfg u c x o.baseLogNum) (errorBound cfg u c x L)
    (left s x t B) (right s x t B) (loss s x t B) hV pos clear.andE₂
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ mesh paid

theorem transfer (s : Inputs) (x t B M L r R : PTm 1)
    (oneRight : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (clocks : let o := data s x t B zero
      Γ ⊢[PRAAx] ready (atNear s x t) (length o.places) (totalPlaceCount x) M L (rate o.far))
    (price : Γ ⊢[PRAAx] test s x t B M L r R) :
    Γ ⊢[PRAAx] le (num 3*r*left s x t B) (num 3*r*right s x t B+num 3*R+r*loss s x t B) :=
  (transfer_both s x t B M L r R oneRight srcF srcG large hB clocks).1 price

theorem scalar_of_test (s : Inputs) (t B M L : PTm 1)
    (oneRight : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate) (hB : Γ ⊢[PRAAx] le one B)
    (clocks : let o := data s cutoffCoordinate t B zero
      Γ ⊢[PRAAx] ready (atNear s cutoffCoordinate t) (length o.places) (totalPlaceCount cutoffCoordinate)
        M L (rate o.far))
    (price : Γ ⊢[PRAAx] test s cutoffCoordinate t B M L one (num 9*loss s cutoffCoordinate t B)) :
    Γ ⊢[PRAAx] scalarAtCutoff s t B := by
  let x := cutoffCoordinate
  let w := loss s x t B
  have h := transfer s x t B M L one (num 9*w) oneRight srcF srcG large hB clocks price
  change Γ ⊢[PRAAx] le (left s x t B) (right s x t B+num 10*w)
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) two)
  ipra_le! with [h]

#print axioms transfer_both
#print axioms transfer
#print axioms scalar_of_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateClassTransfer
