import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramFactors

/-! # Increasing the local period allowance

The same term program runs on the three original lists of places.
Increasing the period by δ adds exactly δ times the box count.
The factorial terms and the level denominator are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagram

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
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
open TerminalRateDiagramRows (guards block_cost lengths_independent boxes)
open TerminalRateDirection (periodAt)
open TerminalRateDirectionBalance (diagram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem period_block (e h : Bool) (m H k r a b w M L E V δ : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (ok : Γ ⊢[PRAAx] guards m k r a b w)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) :
    let y := input k r a b w
    let g := lifts (rows e h)
    let cost := fun R => ap2 (sumF g) m (pack H k r M L E R y)
    Γ ⊢[PRAAx] cost (V+δ) ≐ cost V+ap2 (sumF g) m (pack H k r zero zero zero one y)*δ := by
  intro y g cost
  have price (u : PTm n) := (block_cost e h m H k r a b w M L E u hm ok fit).andE₁
  have len := lengths_independent (Γ := Γ) (rows e h) m H k r M L y
  refine (price (V+δ)).eqTrans (.eqTrans ?_ (congrAdd (price V).eqSymm (congrMul len (.eqRefl δ))))
  ipra_ring

def withPeriod (s : Inputs) (x t B D M L V : PTm 1) :=
  let z := data s x t B (level s x t D)
  let u := length z.places
  let c := totalPlaceCount x
  let f := fullCount s.leftModulus x
  let E := levelPower f
  let b := z.base
  let k := z.rank
  let r := auxiliaryRank x
  let y := input k r (x*b) b (offWeight x z.far b)
  let arg := fun H => pack H k r M L E V y
  pairT (pairT (arg c) (arg u)) (arg (monus f (c+u)))

private theorem gather (a b c x y z δ : PTm n) :
    Γ ⊢[PRAAx] (a+x*δ)+(b+y*δ)+(c+z*δ) ≐ a+b+c+(x+y+z)*δ := by ipra_ring

theorem period_cost {Δ : List (Fm PTm 1)} (s : Inputs) (x t B D M L δ : PTm 1)
    (hm : Δ ⊢[PRAAx] le one M) :
    let z := data s x t B (level s x t D)
    let b := z.base
    let r := auxiliaryRank x
    let w := offWeight x z.far b
    let V := periodAt s x t D M L
    (Δ ⊢[PRAAx] guards z.lifts z.rank r (x*b) b w) →
    (Δ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) →
    (Δ ⊢[PRAAx] ap2 (sumF terms) z.lifts (withPeriod s x t B D M L (V+δ)) ≐
      diagram s x t B D M L+boxes s x t*δ) := by
  intro z b r w V ok fit
  let c := totalPlaceCount x
  let u := length z.places
  let f := fullCount s.leftModulus x
  let v := monus f (c+u)
  have price (e h : Bool) (H : PTm 1) :=
    period_block e h z.lifts H z.rank r (x*b) b w M L (levelPower f) V δ hm ok fit
  unfold withPeriod
  refine (sum z.lifts _ _ _).eqTrans ?_
  exact (congrAdd (congrAdd (price true false c) (price false true u)) (price false false v)).eqTrans
    (gather _ _ _ _ _ _ _)

#print axioms period_block
#print axioms period_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftDiagram
