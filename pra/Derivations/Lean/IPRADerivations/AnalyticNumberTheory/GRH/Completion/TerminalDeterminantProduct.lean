import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantSlack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSignedProducer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceCeiling

/-! A single cleared determinant inequality suffices at the computed volume halves. The only information used about the orbit is its rank fraction and translate count. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalAmountReserve (allowances error level)
open TerminalJoinNearBound (rankFraction translateCount shortPosHalf shortNegHalf far_cutoff_and_base
  farCutoff base left right loss charge placeCount baseLogNum baseLogDen)
open TerminalJoinComparison (lossWeight lossScale)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open TerminalSignedProducer (difference)
open TerminalPlaceCeiling (top bottom)
open TerminalCompletionNormHeight (normHeightNumerator normHeightDenominator)

variable {Γ : List (Fm PTm 1)}

def product (T C D : PTm 1) (a : ZT 1) :=
  le (normHeightDenominator T C one one (bottom D one a))
    (normHeightNumerator T C one one (top D one a))

variable (s : Inputs) (t B r v τ d : PTm 1)

def target :=
  let n := cutoffCoordinate
  let vp := shortPosHalf s n t B r zero zero (error s n t B r)
  let vm := shortNegHalf s n t B r zero
  difference s n t B r v zero vp vm zero zero τ d

/-- Increase a signed exponent by k loss units per retained dimension. -/
def increased (a : ZT 1) (k : ℕ) :=
  a + ZT.ofNat (num k*r*loss s cutoffCoordinate t B)

theorem le_increased (a : ZT 1) (k : ℕ) : Γ ⊢[PRAAx] zle a (increased s t B r a k) :=
  IntOrder.zle_add_right (le_congr (zero_add zero).eqSymm (add_zero _).eqSymm (zero_le _))

def scalarPrice (k : ℕ) :=
  let n := cutoffCoordinate
  le (left s n t B) (right s n t B+num (k+9)*loss s n t B)

/-- Compare the actual product to any exponent within k loss units per retained
dimension of the exponent used for the finite-place balance. -/
theorem scalar_with_room (T C D : PTm 1) (a z : ZT 1) (k : ℕ)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (count : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ d v)
    (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] product T C D z)
    (allow : Γ ⊢[PRAAx] zle z (increased s t B r a k)) :
    let R := TerminalPlacePrice.mesh T C one D
    (Γ ⊢[PRAAx] TerminalPlaceSchedule.balance T C one D R (R*C) a (target s t B r v τ d)) →
    (Γ ⊢[PRAAx] scalarPrice s t B k) := by
  intro R pay
  let n := cutoffCoordinate
  let vp := shortPosHalf s n t B r zero zero (error s n t B r)
  let vm := shortNegHalf s n t B r zero
  let δ := num k*r*loss s n t B
  have paid := TerminalPlaceSchedule.balance_of_height_le T C one D R (R*C)
    (farCutoff s n t) (base s n t) (level s n t B) r v zero (loss s n t B)
    vp vm zero zero (charge s n t B τ d) δ a z pay allow
  have read := TerminalPlaceCeiling.fixed T C one one D z _ hd paid
  have fees := allowances s n t B r sources.andE₁ sources.andE₂ large hB hr
  have fund := (TerminalAmountReserve.funded s n t B sources.andE₁ sources.andE₂ large hB).andE₂
  have guards := far_cutoff_and_base s n t B sources.andE₁ sources.andE₂ large hB
  let cfg := atNear s n t
  let c := totalPlaceCount n
  have idx := EffectiveIndexPayment.index_charge_pay τ d v (lossWeight cfg c n)
    (baseLogNum s n t B) (baseLogDen s n t B) (lossScale cfg (placeCount s n t) c n) count
  exact DeterminantTenScalar.scalar_at_shifted_halves (farCutoff s n t) (base s n t)
    (level s n t B) r v zero (loss s n t B) (left s n t B) (right s n t B) zero zero
    (charge s n t B τ d) (error s n t B r) (error s n t B r) δ k
    hr fit guards.andE₁ guards.andE₂ rank fees.andE₂.andE₁ fund idx (le_refl _)
    (TerminalSignedHeight.of_product T C one one _ _ D _ _ _ (level s n t B)
      r v zero _ (vp+δ) vm zero zero _ _ (le_refl _) (le_refl _) read.andE₁ hd fees.andE₁ bound read.andE₂)

theorem scalar_ten (T C D : PTm 1) (a : ZT 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (count : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ d v)
    (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] product T C D a) :
    let R := TerminalPlacePrice.mesh T C one D
    (Γ ⊢[PRAAx] TerminalPlaceSchedule.balance T C one D R (R*C) a (target s t B r v τ d)) →
    (Γ ⊢[PRAAx] scalarAtCutoff s t B) := by
  intro R pay
  refine scalar_with_room s t B r v τ d T C D a a 1 sources large hB hr fit rank count
    hd bound ?_ pay
  exact le_increased _ _ _ _ _ _

#print axioms scalar_with_room

theorem scalar (T C D : PTm 1) (a : ZT 1)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (count : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ d v)
    (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] product T C D a) :
    let R := TerminalPlacePrice.mesh T C one D
    (Γ ⊢[PRAAx] TerminalPlaceSchedule.balance T C one D R (R*C) a (target s t B r v τ d)) →
    (Γ ⊢[PRAAx] scalarAtCutoff11 s t B) := by
  intro R pay
  exact ScalarElevenCofinal.scalar11_of_scalar s t B
    (scalar_ten s t B r v τ d T C D a sources
      large hB hr fit rank count hd bound pay)

#print axioms scalar_ten
#print axioms scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
