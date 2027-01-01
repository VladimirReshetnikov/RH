import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftAdjusted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftOperatorPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurDiagramDegree

/-! # Cost of the three place classes at one edge

The factorial product and number of boxes are computed from the rows
at this lift alone. The period term charges each of these boxes once.
The harmonic endpoint correction uses the number of places times the
final rank, without a factor for the number of lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open Products (fact)
open RationalLogarithmRate (productCost productCost_congr productCost_mono productCost_mul under)
open TerminalGainArchChain (pack)
open TerminalGainArchCofinal (level)
open TerminalGainArchDiagramPrograms (input)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data)
open TerminalLiftCredit (adjusted extraPeriod)
open TerminalLiftDiagram (terms term withPeriod)
open TerminalLiftPayload (edgeCost)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)}

/-- Product of λ! over the rows at every place of this lift. -/
def edgeFactor (s : Inputs) (x t j : PTm 1) :=
  let z := data s x t one zero
  let c := totalPlaceCount x
  let u := length z.places
  let f := fullCount s.leftModulus x
  let b := z.base
  let Z (e h : Bool) := rowFactor e h z.rank (auxiliaryRank x) (x*b) b (offWeight x z.far b) j
  pw (Z true false) c * pw (Z false true) u * pw (Z false false) (monus f (c+u))

def edgeDegree (s : Inputs) (x t j : PTm 1) :=
  let z := data s x t one zero
  let c := totalPlaceCount x
  let u := length z.places
  let f := fullCount s.leftModulus x
  let b := z.base
  let S (e h : Bool) := rowDegree e h z.rank (auxiliaryRank x) (x*b) b (offWeight x z.far b) j
  c*S true false + u*S false true + monus f (c+u)*S false false

/-- Read the factorial logarithm numerator by setting the two prices to 1 and 0. -/
def edgeLog (s : Inputs) (x t j M L : PTm 1) :=
  let z := data s x t one zero
  let c := totalPlaceCount x
  let u := length z.places
  let f := fullCount s.leftModulus x
  let b := z.base
  let r := auxiliaryRank x
  let y := input z.rank r (x*b) b (offWeight x z.far b)
  let arg (H : PTm 1) := pack H z.rank r M L one zero y
  inst2 terms j (pairT (pairT (arg c) (arg u)) (arg (monus f (c+u))))

theorem edge_cost (s : Inputs) (x t B I M L V j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw (data s x t B zero).base two))) L)
    (hj : Γ ⊢[PRAAx] le j (data s x t B zero).lifts) :
    let z := data s x t B (level s x t I)
    let f := fullCount s.leftModulus x
    let T := finalRank z.rank z.lifts (auxiliaryRank x)
    Γ ⊢[PRAAx] productCost (edgeFactor s x t j) (inst2 terms j (withPeriod s x t B I M L V))
      (edgeLog s x t j M L) (edgeDegree s x t j) (levelPower f) V M (fact L) (f*T) := by
  intro z f T
  let c := totalPlaceCount x
  let u := length z.places
  let v := monus f (c+u)
  let r := auxiliaryRank x
  let b := z.base
  let w := offWeight x z.far b
  let E := levelPower f
  let arg (H P Q : PTm 1) := pack H z.rank r M L P Q (input z.rank r (x*b) b w)
  have ok := (cofinal s x t B zero zero zero srcF srcG six large hB).andE₂.andE₂.andE₂
  have hd := Common.one_le_mul _ _ hM (factorial_positive (Γ := Γ) L)
  have block (e h : Bool) (H : PTm 1) :=
    class_cost e h z.lifts H z.rank r (x*b) b w j M L E V hM ok fit hj
  have all := productCost_mul hd (productCost_mul hd (block true false c) (block false true u))
    (block false false v)
  have partition : Γ ⊢[PRAAx] f ≐ c+u+v :=
    eq_add_of_le (TerminalGainArchPlacePartition.cofinal s x t large srcF.andE₁ six).andE₂
  have count : Γ ⊢[PRAAx] le (c*T+u*T+v*T) (f*T) := by
    ipra_le! with [congrMul partition (.eqRefl T)]
  have read (P Q : PTm 1) := term (Γ := Γ) j (arg c P Q) (arg u P Q) (arg v P Q)
  exact productCost_mono hd count (productCost_congr (.eqRefl _) (read E V).eqSymm
    (read one zero).eqSymm (.eqRefl _) all)

theorem edge_degree (s : Inputs) (x t B j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hj : Γ ⊢[PRAAx] le j (data s x t B zero).lifts) :
    let z := data s x t B zero
    let f := fullCount s.leftModulus x
    let N := finalRank z.rank j (auxiliaryRank x)
    Γ ⊢[PRAAx] le (edgeDegree s x t j) ((two*f*N)*succ (x*z.base)) := by
  intro z f N
  let c := totalPlaceCount x
  let u := length z.places
  let v := monus f (c+u)
  have partition : Γ ⊢[PRAAx] f ≐ c+u+v :=
    eq_add_of_le (TerminalGainArchPlacePartition.cofinal s x t large srcF.andE₁ six).andE₂
  have row (e h : Bool) (H : PTm 1) := mul_le_mul_left H
    (TerminalSchurDiagramDegree.cofinal e h s x t B zero j zero srcF srcG large hB hj).andE₂
  refine le_congr (.eqRefl _) ?_ (add_le_add₂ (add_le_add₂ (row true false c) (row false true u))
    (row false false v))
  ipra_lc -𝔞 (two*N*succ (x*z.base))*natEq partition

/-- Read both the actual edge allowance and the independent logarithmic
estimate for its factorial product at the enlarged period. -/
theorem adjusted_edge (s : Inputs) (x t B I M L j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw (data s x t B zero).base two))) L)
    (hj : Γ ⊢[PRAAx] lt j (adjusted s x t B I M L).k) :
    let p := adjusted s x t B I M L
    let z := data s x t B zero
    let T := finalRank z.rank p.k (auxiliaryRank x)
    let V := periodAt s x t I M L + extraPeriod s x L
    let A := edgeLog s x t j M L
    Γ ⊢[PRAAx] edgeCost j x (p.E*p.F) p.y ≐
        p.E*A + edgeDegree s x t j*V + (p.E*p.F)*(two*pw x (num 50)) ⋏
      under (edgeFactor s x t j) one (M*p.F) (ZT.ofNat (M*A+p.F*(p.f*T))) := by
  intro p z T V A
  have h := edge_cost s x t B I M L V j srcF srcG six large hB hM fit (le_of_lt hj)
  exact .andI (congrAdd h.andE₁ (.eqRefl _)) h.andE₂

#print axioms edge_cost
#print axioms edge_degree
#print axioms adjusted_edge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
