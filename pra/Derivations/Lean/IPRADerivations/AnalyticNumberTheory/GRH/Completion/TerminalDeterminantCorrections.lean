import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantSchedule

/-! Include one signed correction row. Its exact weighted fee is rounded up once, independently of the number of primes or of the division into determinant factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate scalarAtCutoff)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalCorrectedPrice (capsAt cost demandAt at_extended)
open TerminalGainCofinalSource (data)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open TerminalJoinNearBound (rankFraction translateCount)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateExactFees (ceil bounds)
open TerminalRateSchedule (price scheduled window)
open TerminalSourceCredit (count)
open TerminalSourceMeshPrice (check)

variable {Γ : List (Fm PTm 1)}

def debit (R : ZB) (N D M L : PTm 1) :=
  ceil (ZT.ofNat D*(weighted R (column M L)).sum N (var 0)) (one*fact L)

theorem paid (R : ZB) (N D M L : PTm 1) :
    Γ ⊢[PRAAx] cost R N one D M L (debit R N D M L) :=
  (bounds (ZT.ofNat D*(weighted R (column M L)).sum N (var 0)) _
    (Common.one_le_mul _ _ (le_refl one) (factorial_positive L))).andE₁

theorem deduct (z : SourceData) (r D J M L : PTm 1) (u δ b g : ZT 1)
    (pay : Γ ⊢[PRAAx] check z r D one J M L u b g) :
    Γ ⊢[PRAAx] check z r D one J M L (u-δ+δ) b g := by
  unfold check TerminalGainPrice.target at pay ⊢
  ipra_zle zsl pay

variable (s : Inputs) (t B I r v τ : PTm 1) (R : ZB) (extra : PTm 1)

def correctedVolume :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let D := denominator s x t B
  let N := count z+extra
  let fee := price s x t B p I (demandAt z R r one D N) N
  volume s t B I fee.mesh fee.horizon r v τ - debit R N D fee.mesh fee.horizon

def correctedAt (C : PTm 1) (observed : ZT 1) :=
  let x := cutoffCoordinate
  let z := data s x t B (TerminalGainArchCofinal.level s x t I)
  let T := capsAt z R r one (count z+extra) C
  product T C (denominator s x t B) observed

def correctedTest (C : PTm 1) :=
  correctedAt s t B I r R extra C (correctedVolume s t B I r v τ R extra)

theorem of_corrections_price (C : PTm 1) (observed : ZT 1) (k : ℕ)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ one v)
    (support : Γ ⊢[PRAAx] le (count (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I))+extra) C)
    (bound : Γ ⊢[PRAAx] correctedAt s t B I r R extra C observed)
    (allow : Γ ⊢[PRAAx] zle observed (increased s t B r (correctedVolume s t B I r v τ R extra) k)) :
    Γ ⊢[PRAAx] scalarPrice s t B k := by
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let D := denominator s x t B
  let N := count z+extra
  let A := demandAt z R r one D N
  let fee := price s x t B p I A N
  let M := fee.mesh
  let L := fee.horizon
  let T := capsAt z R r one N C
  let u := volume s t B I M L r v τ
  let δ := debit R N D M L
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ places hB).andE₁
  have fund := scheduled s x t B p I A N left right sources places hB win
  unfold TerminalRateSchedule.funded at fund
  ipra_rcases fund as ⟨hM,hL,mesh,hJ,loss,gain⟩
  ipra_rcases source_guards s t B p sources places hB as ⟨hQ,hx,hN,hb,divides⟩
  have hF : Γ ⊢[PRAAx] le one z.baseLogDen := factorial_positive _
  have pay := checked s t B I r v τ A N left right sources large div hB bounds win hr
  exact scalar_with_room s t B r v τ one T C D (u-δ) observed k
    sources places hB hr fit rank steps hd bound allow
    (at_extended z R r N C one one D fee.divisor M L (u-δ) δ _ fee.gain
      (le_refl _) (le_refl _) hd (le_add_right _ _) support hM hL mesh
      hF hQ hx hN hb divides win.andE₁ hJ loss gain (deduct z r D fee.divisor M L u δ _ _ pay)
      (paid R N D M L))

theorem of_corrections_ten (C : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ one v)
    (support : Γ ⊢[PRAAx] le (count (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I))+extra) C)
    (bound : Γ ⊢[PRAAx] correctedTest s t B I r v τ R extra C) :
    Γ ⊢[PRAAx] scalarAtCutoff s t B :=
  of_corrections_price s t B I r v τ R extra C _ 1 left right sources large div hB bounds
    win hr fit rank steps support bound (le_increased _ _ _ _ _ _)

#print axioms of_corrections_price

theorem of_corrections (C : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (win : Γ ⊢[PRAAx] window (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I)))
    (hr : Γ ⊢[PRAAx] le one r) (fit : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] rankFraction s cutoffCoordinate t r v)
    (steps : Γ ⊢[PRAAx] translateCount s cutoffCoordinate t B τ one v)
    (support : Γ ⊢[PRAAx] le (count (data s cutoffCoordinate t B
      (TerminalGainArchCofinal.level s cutoffCoordinate t I))+extra) C)
    (bound : Γ ⊢[PRAAx] correctedTest s t B I r v τ R extra C) :
    Γ ⊢[PRAAx] scalarAtCutoff11 s t B := by
  exact ScalarElevenCofinal.scalar11_of_scalar s t B
    (of_corrections_ten s t B I r v τ R extra C left right sources
      large div hB bounds win hr fit rank steps support bound)

#print axioms paid
#print axioms deduct
#print axioms of_corrections_ten
#print axioms of_corrections

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
