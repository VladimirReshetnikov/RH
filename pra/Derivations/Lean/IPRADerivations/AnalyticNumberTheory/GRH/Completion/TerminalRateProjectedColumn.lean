import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeForms

/-! Choose the selected covolume exponent by multiplying the single
column rate, including the projection cost, by the selected rank.
Choose the auxiliary norm rate directly at its limit. Neither choice
uses a later logarithm mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProjectedColumn

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Budget)
open TerminalLongFormBudget (rankFactor)
open TerminalOrbitCeiling (selected)
open TerminalOrbitComparison (Columns)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateVolumeBalance (index)

variable {Γ : List (Fm PTm 1)}

def covolume (s : Inputs) (t B : PTm 1) (a : Columns) (C : ZT 1) :=
  let K := denominator s cutoffCoordinate t B
  ZT.ofNat (selected s t B a)*(C+ZT.ofNat (K*pw cutoffCoordinate (num 99)))

def auxiliary (s : Inputs) (t B : PTm 1) :=
  let z := data s cutoffCoordinate t B zero
  ZT.ofNat (rankFactor z.far z.base*TerminalAmountReserve.level s cutoffCoordinate t B)

def tests (s : Inputs) (t B D M L : PTm 1) (a : Columns) (b : Budget) (A : PTm 1) (C : ZT 1) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let S := fact z.far
  let P := logNum M F p
  let K := denominator s x t B
  let ℓ := TerminalAmountReserve.level s x t B
  let R := diagram s x t B D M L
  let O := branch x z.lifts f F P
  let Δ := amount s x t B D M L
  zle (ZT.ofNat (E*F)*C)
    (ZT.ofNat K*(ZT.ofNat (R+E*O)-ZT.ofNat (E*(x*z.base)*totalPlaceCount x*P))) ⋏
  zle (ZT.ofNat (S*E*F)*b.volume+ZT.ofNat (K*a.target*z.lifts*z.rank*Δ))
    (ZT.ofNat (S*E*F*a.target*(ℓ+loss s x t B))) ⋏
  zle b.index (ZT.ofNat (index s t B a)) ⋏ le A a.target ⋏
  zle b.gamma (ZT.ofNat ℓ)

private theorem by_column (r K E F R O X debit : PTm 1) (C : ZT 1)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*C)
      (ZT.ofNat K*(ZT.ofNat (R+E*O)-ZT.ofNat debit))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*(ZT.ofNat r*(C+ZT.ofNat (K*X))))
      (ZT.ofNat (K*r)*(ZT.ofNat (R+E*(O+F*X))-ZT.ofNat debit)) := by
  ipra_zle 𝔞 r*zsl h

theorem projected (s : Inputs) (t B D M L : PTm 1) (a : Columns) (b : Budget) (A : PTm 1) (C : ZT 1)
    (h : Γ ⊢[PRAAx] tests s t B D M L a b A C) :
    Γ ⊢[PRAAx] TerminalRateVolumeForms.projectedTests s t B D M L a
      {b with covolume := covolume s t B a C, short := auxiliary s t B} A := by
  dsimp only [tests] at h
  ipra_rcases h as ⟨short,long,idx,width,height⟩
  let x := cutoffCoordinate
  let p := level s x t D
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let P := logNum M F p
  let O := branch x z.lifts f F P
  have sel := by_column (selected s t B a) (denominator s x t B) E F (diagram s x t B D M L)
    O (pw x (num 99)) (E*(x*z.base)*totalPlaceCount x*P) C short
  exact .andI sel (.andI long (.andI idx (.andI width
    (.andI (LeanProofs.IPRA.Analysis.PolynomialBisection.zle_refl _) height))))

#print axioms projected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateProjectedColumn
