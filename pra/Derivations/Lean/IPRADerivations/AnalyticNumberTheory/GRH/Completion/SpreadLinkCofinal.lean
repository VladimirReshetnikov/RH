import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselCofinal
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkConditions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkPrincipal
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeReading

/-! Read all arithmetic tests for the link estimate from the
cofinal data, the principal prime windows, and the computed final
level at any later π observation. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkCofinal

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_trans')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (piBracketConclusion piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (classCount)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (allAvailable)
open SpreadBesselScale (halfGap sourceRank)
open SpreadLinkChosenPrime (rank selected)
open SpreadLinkConditions (tests)
open SpreadLinkFactors (numerator denominator)
open SpreadLinkPrincipal (first second)

variable {Γ : List (Fm PTm 1)}

def result (s : Inputs) (x t D j W : PTm 1) :=
  let f := fullCount s.leftModulus x
  let b := cofinalBase s x t
  let w := offWeight x (farCutoff s x t) b
  let u := length (fixedPlaces s x t)
  let Q := progressionModulus s.leftModulus s.twist x
  let width := windowWidth s x t
  tests b (first s.twist Q b width) (second s.twist Q b width)
    (selected s x t D) (sourceRank x) f (rank (nearRank x)) w u
    (halfGap x) (numerator D f W j) (denominator W j)

def fields (s : Inputs) (x t : PTm 1) :=
  SpreadLinkPrincipal.fields s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t)

variable (s : Inputs) (x t D j W : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hd : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] le D (pw (conductor s.leftModulus x*s.twist)
      (levelPower (fullCount s.leftModulus x))))
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j)
    (hw : Γ ⊢[PRAAx] le one W)
    (supply : let Q := progressionModulus s.leftModulus s.twist x
      let b := cofinalBase s x t
      let width := windowWidth s x t
      Γ ⊢[PRAAx] allAvailable Q b width (classCount s.twist Q b width))
    (clock : Γ ⊢[PRAAx] piBracketConclusion s x t D j)

include srcF srcG large orig twistDivides hd cap later hw supply clock

theorem certified :
    Γ ⊢[PRAAx] fields s x t ⋏ result s x t D j W := by
  let f := fullCount s.leftModulus x
  let b := cofinalBase s x t
  let w := offWeight x (farCutoff s x t) b
  let u := length (fixedPlaces s x t)
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  ipra_rcases SpreadBesselCofinal.base s x t srcF srcG places as ⟨_,binary,hx,_,_⟩
  ipra_rcases SpreadBesselCofinal.ranks s x t srcF srcG places as ⟨rho,wide,hk,pos,wb,cost⟩
  ipra_rcases cofinal_weight_guards s x t one srcF srcG large orig as ⟨_,hf,cb,_,uf,_,_⟩
  have sixteen := dvd_trans' (Common.succ_pos (num 15)) (Common.succ_pos (num 18479))
    (dvd_of_eq' (Common.succ_pos (num 15))
      (by ipra_ring : Γ ⊢[PRAAx] num 18480 ≐ num 16*num 1155)) orig
  have pair := SpreadLinkPrincipal.cofinal s x t srcF srcG large sixteen twistDivides supply
  have prime := prime_of_test (p := selected s x t D) clock.andE₁.andE₁
  have value := SpreadLinkChosenPrime.chosen s x t D j W hf (le_trans (by ipra_le!) hx) clock
  have p := FinalLevelPiBracket.precision_positive (Γ := Γ) (scaledExponent (nearRank x) f)
  have size := SpreadLinkFactors.ratio D f W b (piPrecision s x) j hf hd
    (le_trans cap (pw_le_pw (two*f) cb)) hw p later
  have bound := SpreadLinkFactors.weight b w u f wb uf
  refine .andI pair.andE₁ ?_
  refine .andI (.andI binary (.andI rho (.andI wide (.andI hf (.andI prime.andE₁ pair.andE₂))))) ?_
  exact .andI value (.andI size.andE₂.andE₁ (.andI size.andE₂.andE₂
    (.andI bound (.andI hk (.andI pos (.andI wb (.andI uf cost)))))))

theorem of_windows : Γ ⊢[PRAAx] result s x t D j W :=
  (certified s x t D j W srcF srcG large orig twistDivides hd cap later hw supply clock).andE₂

#print axioms certified
#print axioms of_windows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkCofinal
