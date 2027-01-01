import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianRadialSplit
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramEdge

/-! # Logarithmic price of the weighted signed grid at one lift

Take the split parameter r = x⁶. The correction (r+1)/r uses
one of the 32 rounded units reserved per box. The coefficient,
factorial rounding and total mass are charged once at this lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv ceilDiv_mul)
open GaussianRadialSplit (scale scale_positive)
open GaussianCoefficientNameBounds (unit)
open GammaEulerMesh (factorial_positive)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (placePeriod auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open RationalLogarithmRate (under under_congr under_successor_factor under_unit_offset_square
  under_weighted_power)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data geometry)
open TerminalLiftPayload (edgeCost)
open TerminalRateDiagramRows (edgeDegree edgeFactor adjusted_edge)
open TerminalRateDirection (periodAt)

variable {n : ℕ}

def available (V r E F : PTm n) := V + num 31 * E * ceilDiv F r

theorem split_price {Γ : List (Fm PTm n)} {T U V r E F : PTm n}
    (hr : Γ ⊢[PRAAx] le one r) (hd : Γ ⊢[PRAAx] le one (E*F))
    (base : Γ ⊢[PRAAx] under T U (E*F) (ZT.ofNat (available V r E F))) :
    Γ ⊢[PRAAx] under (T*succ r) (U*r) (E*F) (ZT.ofNat (V+boxRate r E F)) := by
  refine under_successor_factor hr hd base ?_
  unfold available boxRate
  ipra_le 𝔞 E*sl (ceilDiv_mul F r hr)

variable {Γ : List (Fm PTm 1)}

theorem price_positive (s : Inputs) (x t B I M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist) :
    let p := adjusted s x t B I M L
    Γ ⊢[PRAAx] le one (p.E*p.F) := by
  have hc : Γ ⊢[PRAAx] le one (conductor s.leftModulus x) := by
    ipra_pos [srcF.andE₁] using [conductor,placePeriod]
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (totient_positive _ hc))
    (factorial_positive L)

theorem grid_price (s : Inputs) (x t B I M L j J k T U P Q : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw (data s x t B zero).base two))) L)
    (hj : Γ ⊢[PRAAx] lt j (adjusted s x t B I M L).k) :
    let p := adjusted s x t B I M L
    let z := data s x t B zero
    let N := finalRank z.rank p.k (auxiliaryRank x)
    let r := pw x (num 6)
    let H := scale r
    let D := p.E*p.F
    let W := pw x (num 50)
    let m := pw H J*unit k+one
    let a := edgeFactor s x t j
    let e := edgeDegree s x t j
    (Γ ⊢[PRAAx] under T U D (ZT.ofNat (available (periodAt s x t I M L) r p.E p.F))) →
    (Γ ⊢[PRAAx] under P Q D (ZT.ofNat (D*W))) →
    (Γ ⊢[PRAAx] le (p.f*N+two*(H*J+one)) W) →
    (Γ ⊢[PRAAx] under (P*(a*pw (T*succ r) e)*(m*m)) (Q*pw (U*r) e*(unit k*unit k))
      D (ZT.ofNat (edgeCost j x D p.y))) := by
  intro p z N r H D W m a e base weight room
  have hx := (geometry s x t B zero srcF srcG large hB).andE₁
  have hr := pw_one_le (le_trans (Common.one_le_succ (num 3)) hx) (num 6)
  have hf := factorial_positive (Γ := Γ) L
  have hd := price_positive s x t B I M L srcF
  have cost := adjusted_edge s x t B I M L j srcF srcG six large hB hM fit hj
  have mass := under_unit_offset_square J k (scale_positive r) hd
  have full : Γ ⊢[PRAAx] le (W+p.f*N+two*(H*J+one)) (two*W) := by ipra_le sl room
  have bound := under_weighted_power e hM hf hd cost.andE₂ (split_price hr hd base) weight mass full
  exact under_congr hd (.eqRefl _) (.eqRefl _) (.eqRefl _) (ZT.ofNat_congr cost.andE₁.eqSymm) bound

#print axioms split_price
#print axioms price_positive
#print axioms grid_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
