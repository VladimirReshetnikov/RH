import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftScaledRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDirectionBalance

/-! Regroup the three place families of the actual diagram as one
numerator per lift. Their sum is exactly the diagram occurring in
the projected column budget, with the same mesh and horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagram

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainArchChain (lifts pack)
open TerminalGainArchCofinal (level)
open TerminalGainArchDiagramPrograms (rows input)
open TerminalGainCofinalSource (data)
open TerminalRateDirection (periodAt)
open TerminalRateDirectionBalance (diagram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def marked := lifts (rows true false)
def selected := lifts (rows false true)
def other := lifts (rows false false)
def terms := mixB (mixB marked selected) other

theorem term (j a b c : PTm n) :
    Γ ⊢[PRAAx] inst2 terms j (pairT (pairT a b) c) ≐
      inst2 marked j a+inst2 selected j b+inst2 other j c :=
  (mix_at (mixB marked selected) other j (pairT a b) c).eqTrans
    (congrAdd (mix_at marked selected j a b) (.eqRefl _))

theorem sum (m a b c : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF terms) m (pairT (pairT a b) c) ≐
      ap2 (sumF marked) m a+ap2 (sumF selected) m b+ap2 (sumF other) m c :=
  (sum_mix (mixB marked selected) other m (pairT a b) c).eqTrans
    (congrAdd (sum_mix marked selected m a b) (.eqRefl _))

def payload (s : Inputs) (x t B D M L : PTm 1) :=
  let z := data s x t B (level s x t D)
  let u := length z.places
  let c := totalPlaceCount x
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let V := periodAt s x t D M L
  let b := z.base
  let k := z.rank
  let r := auxiliaryRank x
  let y := input k r (x*b) b (offWeight x z.far b)
  let arg := fun H => pack H k r M L E V y
  pairT (pairT (arg c) (arg u)) (arg (monus f (c+u)))

theorem at_source {Δ : List (Fm PTm 1)} (s : Inputs) (x t B D M L : PTm 1) :
    let z := data s x t B (level s x t D)
    Δ ⊢[PRAAx] ap2 (sumF terms) z.lifts (payload s x t B D M L) ≐ diagram s x t B D M L := by
  intro z
  dsimp only [payload,diagram]
  exact sum z.lifts _ _ _

#print axioms term
#print axioms at_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagram
