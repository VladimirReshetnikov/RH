import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCyclicSourceFit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartColumn

/-! # Deduct the cyclic source cap from the short column price

Of the 20 units in the branch allowance, the original source requires
13 and the remaining column estimate can use six. The final unit
covers the two rounding terms in the framed Gram bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCyclicSourceCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open FinalLevelPlaceCount (fullCount full_count_eq)
open FinalLevelTargetPower (levelPower)
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open RationalCyclicAction (bound)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open SpreadColumnBasis (sourceBound)
open TerminalDeterminantProduct (columnWeight columnNumerator)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateProjectionAllowance (sourceAllowance)

variable {Γ : List (Fm PTm 1)}

def cyclicCap (s : Inputs) (x t : PTm 1) :=
  let z := data s x t zero zero
  bound (natCode (sourceBound z.rank z.placeCount (z.conductor*z.twist) (x*z.base))) z.placeCount

def inputPrice (s : Inputs) (x t M L : PTm 1) :=
  let z := data s x t zero zero
  let E := levelPower (fullCount s.leftModulus x)
  ZT.ofNat (num 13*E*z.placeCount*(x*z.base)*logNum M (fact L) z.base)

def residual (R E O debit f a A F X : PTm 1) :=
  ZT.ofNat (R+E*(O+num 6*f*a*A)+E*F*X)-ZT.ofNat debit

def afterSource (s : Inputs) (t B I M L : PTm 1) :=
  let x := cutoffCoordinate
  let p := level s x t I
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let P := logNum M F p
  residual (diagram s x t B I M L) E (branch x z.lifts f F P)
    (E*(x*z.base)*totalPlaceCount x*P) f (x*z.base) (logNum M F z.base) F (pw x (num 99))

private theorem remaining (R E O debit f g a A F X D : PTm 1)
    (eq : Γ ⊢[PRAAx] f ≐ g) (hg : Γ ⊢[PRAAx] le one g)
    (ha : Γ ⊢[PRAAx] le one a) (logs : Γ ⊢[PRAAx] le (num 16*F) A) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D*(ZT.ofNat (num 13*E*g*a*A)+
      residual R E O debit f a A F X+ZT.ofNat (two*(E*F))))
      (ZT.ofNat D*(ZT.ofNat (R+E*(O+sourceAllowance f a A))-ZT.ofNat debit)+
        ZT.ofNat (E*F*(D*X))) := by
  have pos := Common.one_le_mul _ _ (le_congr (.eqRefl _) eq.eqSymm hg) ha
  have room : Γ ⊢[PRAAx] le (num 13*E*g*a*A+two*(E*F)) (num 14*E*f*a*A) := by
    ipra_rw [← eq]
    ipra_le 𝔞 E*sl logs + 14*𝔞 (E*F) + 𝔞 (E*A)*sl pos
  ipra_zle [residual,sourceAllowance] 𝔞 D*sl room

theorem column_budget (s : Inputs) (t B I M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (horizon : Γ ⊢[PRAAx] le (M*succ (data s cutoffCoordinate t B (level s cutoffCoordinate t I)).base) L) :
    let x := cutoffCoordinate
    let q := cyclicCap s x t
    let W := columnWeight s L
    let D := denominator s x t B
    let α := inputPrice s x t M L
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) W α ⋏
      zle (ZT.ofNat D*(α+afterSource s t B I M L+ZT.ofNat (two*W)))
        (columnNumerator s t B I M L+ZT.ofNat (W*(D*pw x (num 99)))) := by
  intro x q W D α
  let p := level s x t I
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let P := logNum M F p
  have h := cofinal s x t B p M L srcF srcG large hB hM horizon
  ipra_rcases source_fit s x t B p srcF srcG large hB as ⟨_,hg,_,ha,_⟩
  refine .andI h.andE₂ ?_
  exact remaining (diagram s x t B I M L) E (branch x z.lifts f F P)
    (E*(x*z.base)*totalPlaceCount x*P) f z.placeCount (x*z.base) (logNum M F z.base) F
    (pw x (num 99)) D (full_count_eq _ _ srcF.andE₁ six) hg ha h.andE₁

#print axioms column_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCyclicSourceCap
