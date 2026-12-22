import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySignedModels

/-! # The scalar estimate without a choice of logarithm scale

The cofinal transfer only needs a positive denominator and a logarithm
bounded by the 25th power of the near scale. Take the largest permitted
ratio with denominator one. Every earlier choice implies this bound.
The resulting single inequality is still open. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleConductor (conductor selected_conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalWeightBase (logDenominator logNumerator selected_weight_base)
open PrimeRemainderPairedNearBound (selectedCutoff)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (scalarAtCutoff11 cofinal_near_bound11)
open ScalarElevenTransfer (scalarRow11)
open TerminalContext (nearRow)
open TerminalGainScalarAmounts (amounts commonFactor errorUnit)
variable {Γ : List (Fm PTm 1)}

/-- Use the largest ratio admitted by the near power bound. -/
def scaleFreeRow (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1) :=
  let n := cutoffCoordinate
  let z := atNear s n t
  scalarRow11 z (length (fixedPlaces s n t)) (totalPlaceCount n) n (nearRank n)
    (pw z.geometry.scale (num 25)) one

theorem near_of_scale_free (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] scaleFreeRow s t) : Γ ⊢[PRAAx] nearRow s t := by
  let n := cutoffCoordinate
  let a := (atNear s n t).geometry.scale
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) n := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s n t floor (radix_room s n t large)
  exact cofinal_near_bound11 s n t (length (fixedPlaces s n t)) (totalPlaceCount n) a
    (pw a (num 25)) one src.andE₁ src.andE₂ floor ratio.andE₁ (le_refl _) ratio.andE₂
    (le_refl _) (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (le_refl _)) h

/-- Increasing the logarithm ratio can only enlarge the permitted loss.
Cancel the fourth power of the old denominator on the two amounts. -/
theorem scale_free_of_scalar (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t M : PTm 1)
    (right : s.rightModulus = one)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (pos : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] scalarAtCutoff11 s t M) : Γ ⊢[PRAAx] scaleFreeRow s t := by
  let n := cutoffCoordinate
  let z := atNear s n t
  let a := z.geometry.scale
  let u := length (fixedPlaces s n t)
  let c := totalPlaceCount n
  let q := conductor s.leftModulus n
  let N := selectedCutoff z u c
  let b := logNumerator M q N
  let d := logDenominator M N
  let A := pw a (num 25)
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) n := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s n t floor (radix_room s n t large)
  have cond := selected_conductor s n t u c a src.andE₁ src.andE₂ floor ratio.andE₁
    (le_refl _) ratio.andE₂
  have paid := selected_weight_base s n t u c a M q src.andE₁ src.andE₂ floor ratio.andE₁
    (le_refl _) ratio.andE₂ pos cond.andE₁ cond.andE₂
  have bound : Γ ⊢[PRAAx] le b (A*d) := paid.andE₂.andE₂.andE₂.andE₂.andE₂
  have fourth := le_congr (.eqRefl _) (pw_mul_bases A d (num 4)) (pw_le_pw (num 4) bound)
  have old := amounts (Γ := Γ) z u c n (nearRank n) d b right
  have new := amounts (Γ := Γ) z u c n (nearRank n) one A right
  change Γ ⊢[PRAAx] scalarRow11 z u c n (nearRank n) b d at h
  change Γ ⊢[PRAAx] scalarRow11 z u c n (nearRank n) A one
  unfold scalarRow11 at h ⊢
  ipra_rw [old.andE₁,old.andE₂.andE₁,old.andE₂.andE₂] at h
  ipra_rw [new.andE₁,new.andE₂.andE₁,new.andE₂.andE₂,pw_base_one]
  apply Common.mul_cancel_le (pw_one_le (a := d) paid.andE₂.andE₁ (num 4))
  let e := errorUnit z u c n one
  have fee := mul_le_mul_left (num 11*commonFactor z u c*e) fourth
  dsimp only [e,errorUnit] at h fee ⊢
  ipra_rw [pw_base_one] at fee
  ipra_le sl h + sl fee

def scaleFreeModels (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    r.cofinalGuard r.tailOrder ∈ theory M x →
    scaleFreeRow r.movingInputs (movingOrder r.tailOrder) ∈ theory M x

theorem scale_free_of_models (y : PTm 1) (h : scalarModels y) : scaleFreeModels y := by
  intro M x gen dom guard
  let r := (ordinary y).actual cutoff y
  obtain ⟨B,pos,row⟩ := h M x gen dom guard
  change le one B ∈ theory M x at pos
  change scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) B ∈ theory M x at row
  change r.cofinalGuard r.tailOrder ∈ theory M x at guard
  ipra_derive [row,pos,guard]
  exact scale_free_of_scalar r.movingInputs (movingOrder r.tailOrder) B (query_right_modulus r)
    (r.cofinal_source r.tailOrder).wk.wk guard.andE₂ pos row

theorem eventual_of_scale_free (y : PTm 1) (h : scaleFreeModels y) : ∃ k, eventualNear y k := by
  apply eventual_of_near_models
  intro r M x gen dom guard
  let t := r.tailOrder
  ipra_derive [row := h M x gen dom guard,guard]
  exact near_of_scale_free r.movingInputs (movingOrder t) (r.cofinal_source t).wk guard.andE₂ row

theorem rh_of_scale_free_at_cutoff (h : scaleFreeModels cutoff) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_eventual_at_cutoff (eventual_of_scale_free cutoff h)

#print axioms near_of_scale_free
#print axioms scale_free_of_scalar
#print axioms scale_free_of_models
#print axioms eventual_of_scale_free
#print axioms rh_of_scale_free_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
