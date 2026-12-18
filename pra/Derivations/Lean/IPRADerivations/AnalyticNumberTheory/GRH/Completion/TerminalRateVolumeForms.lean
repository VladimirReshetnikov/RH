import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeDiagram

/-! The individual estimates used in the short and long form argument:
a diagram bound per selected column, the chain height and index, a
short auxiliary norm and the separate multiplier height. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeForms

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalJoinNearBound (loss)
open TerminalLocalHeight (Budget)
open TerminalLongFormBudget (rankFactor completionCost)
open TerminalOrbitCeiling (selected)
open TerminalOrbitComparison (Columns)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open TerminalRateDirectionBalance (diagram branch)
open TerminalRateLevel (normalize)
open TerminalRateSchedule (price)
open TerminalRateVolumeBalance (index)

variable {Γ : List (Fm PTm 1)}

private theorem auxiliary (b : Budget) (A N B ℓ r v : PTm 1)
    (width : Γ ⊢[PRAAx] le A v)
    (norm : Γ ⊢[PRAAx] zle b.short (ZT.ofNat (rankFactor N B*ℓ)))
    (height : Γ ⊢[PRAAx] zle b.gamma (ZT.ofNat ℓ)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (monus A r)*(b.short+b.gamma)) (ZT.ofNat (completionCost N B ℓ r v)) := by
  have missing : Γ ⊢[PRAAx] le (monus A r) (monus v r) :=
    Order.monus_le_of_le_add (le_trans width (Common.le_add_monus _ _))
  unfold completionCost
  ipra_zle 𝔞 (monus A r)*zsl norm + 𝔞 (monus A r)*zsl height + 𝔞 ((rankFactor N B+one)*ℓ)*sl missing

def testsWith (augment : PTm 1 → PTm 1 → PTm 1) (s : Inputs) (t B D M L : PTm 1) (a : Columns) (b : Budget) (A : PTm 1) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let z := data s x t B p
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let F := fact L
  let S := fact z.far
  let P := logNum M F p
  let r := selected s t B a
  let K := denominator s x t B
  let ℓ := TerminalAmountReserve.level s x t B
  let R := diagram s x t B D M L
  let O := augment F (branch x z.lifts f F P)
  let Δ := amount s x t B D M L
  zle (ZT.ofNat (E*F)*b.covolume)
    (ZT.ofNat (K*r)*(ZT.ofNat (R+E*O)-ZT.ofNat (E*(x*z.base)*totalPlaceCount x*P))) ⋏
  zle (ZT.ofNat (S*E*F)*b.volume+ZT.ofNat (K*a.target*z.lifts*z.rank*Δ))
    (ZT.ofNat (S*E*F*a.target*(ℓ+loss s x t B))) ⋏
  zle b.index (ZT.ofNat (index s t B a)) ⋏ le A a.target ⋏
  zle b.short (ZT.ofNat (rankFactor z.far z.base*ℓ)) ⋏ zle b.gamma (ZT.ofNat ℓ)

def tests (s : Inputs) (t B D M L : PTm 1) (a : Columns) (b : Budget) (A : PTm 1) :=
  testsWith (fun _ O => O) s t B D M L a b A

/-- The translation and class cost is x^99 per selected column in
addition to the cost of the restricted chain. -/
def projectedTests (s : Inputs) (t B D M L : PTm 1) (a : Columns) (b : Budget) (A : PTm 1) :=
  testsWith (fun F O => O+F*pw cutoffCoordinate (num 99)) s t B D M L a b A

theorem at_price (s : Inputs) (t B seed demand N : PTm 1) (a : Columns) (b : Budget) (A : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let p := level s x t D
    let fee := price s x t B p D demand N
    (Γ ⊢[PRAAx] tests s t B D fee.mesh fee.horizon a b A) →
    (Γ ⊢[PRAAx] TerminalRateVolumeBalance.tests s t B D fee.mesh fee.horizon a b (monus A (selected s t B a))) := by
  intro x D p fee h
  dsimp only [tests,testsWith] at h
  ipra_rcases h as ⟨short,long,idx,width,norm,height⟩
  let r := selected s t B a
  let z := data s x t B p
  have cov := TerminalRateVolumeDiagram.at_price s t B seed demand N r b.covolume
    left right sources large div hB short
  have aux := auxiliary b A z.far z.base (TerminalAmountReserve.level s x t B) r a.target width norm height
  exact .andI (TerminalRateVolumeCancellation.of_separate cov long aux) idx

theorem projected_at_price (s : Inputs) (t B seed demand N : PTm 1) (a : Columns) (b : Budget) (A : PTm 1)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) (hB : Γ ⊢[PRAAx] le one B) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let p := level s x t D
    let fee := price s x t B p D demand N
    (Γ ⊢[PRAAx] projectedTests s t B D fee.mesh fee.horizon a b A) →
    (Γ ⊢[PRAAx] TerminalRateVolumeBalance.tests s t B D fee.mesh fee.horizon a b (monus A (selected s t B a))) := by
  intro x D p fee h
  dsimp only [projectedTests,testsWith] at h
  ipra_rcases h as ⟨short,long,idx,width,norm,height⟩
  let r := selected s t B a
  let z := data s x t B p
  have cov := TerminalRateVolumeDiagram.projected_at_price s t B seed demand N r b.covolume
    left right sources large div hB short
  have aux := auxiliary b A z.far z.base (TerminalAmountReserve.level s x t B) r a.target width norm height
  exact .andI (TerminalRateVolumeCancellation.of_separate cov long aux) idx

#print axioms projected_at_price
#print axioms at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeForms
