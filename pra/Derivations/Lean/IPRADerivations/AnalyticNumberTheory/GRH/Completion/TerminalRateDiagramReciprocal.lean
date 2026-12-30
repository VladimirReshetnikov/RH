import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalReciprocalProductSum
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramFactors

/-! # Reciprocals of the row factorials

Each row retains its complete lower harmonic estimate. These add
over the rows, places, lifts and the three blocks of the diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 45600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open GammaEulerMesh (factorial_positive)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open Products (fact)
open RationalCofactorMinorBounds (factorial_mono)
open RationalLogarithmRate (under under_congr under_reciprocal_product under_reciprocal_harmonic)
open TerminalGainArchChain (lifts pack subst_finalRank subst_pack)
open TerminalGainArchDiagramPrograms (rows input subst_input)
open TerminalGainArchJetRowFold (cost data subst_data)
open TerminalGainArchLiftFold (places)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainArchScaledJet (jet)
open private atPlace atLift at_place at_lift from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramProduct
open private read from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetRowFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem row_reciprocal (ρ : PTm 2) (i x b M L : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (len : Γ ⊢[PRAAx] le (inst2 ρ i x) (pw b two))
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) :
    Γ ⊢[PRAAx] under one (inst2 (fact ρ) i x) (fact L)
      (-ZT.ofNat (inst2 (cost ρ) i (data M L one zero x))) := by
  let d := inst2 ρ i x
  have cap := le_trans (mul_le_mul_left M (Order.succ_le_succ (factorial_mono d _ len))) fit
  have hz : inst2 (fact ρ) i x = fact d := by simp only [d,inst2,fact,subst_ap2,PTm.subst_zero]
  have hj : Γ ⊢[PRAAx] inst2 (cost ρ) i (data M L one zero x) ≐ logNum M (fact L) (fact d) := by
    refine (read ρ M L one zero x i).eqTrans ?_
    unfold jet
    ipra_ring
  rw [hz]
  refine under_congr (factorial_positive L) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
    (under_reciprocal_harmonic (factorial_positive d) hm cap)
  exact ZT.eq_of_parts (.eqRefl _) hj.eqSymm

private theorem place_reciprocal (excess heavy : Bool) (m k r a b w j τ M L : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (ok : Γ ⊢[PRAAx] guards m k r a b w)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) (hj : Γ ⊢[PRAAx] le j m) :
    let ρ := rows excess heavy
    let x := pairT j (input k r a b w)
    let N := finalRank k j r
    Γ ⊢[PRAAx] under one (inst2 (atPlace ρ) τ (pairT N x)) (fact L)
      (-ZT.ofNat (inst2 (places ρ) τ (TerminalGainArchLiftFold.pack N M L one zero x))) := by
  intro ρ x N
  let y := pairT τ x
  have hd := factorial_positive (Γ := Γ) L
  refine under_congr hd (.eqRefl _) (at_place ρ τ N x).eqSymm (.eqRefl _) ?_
    (under_reciprocal_product (fact ρ) (cost ρ) y (data M L one zero y) N (fact L) hd ?_)
  · exact ZT.eq_of_parts (.eqRefl _) (TerminalGainArchLiftFold.read ρ τ N M L one zero x).eqSymm
  ipra_enter [_hi] with [hm,ok,fit,hj]
    using [x,y,N,subst_guards,subst_input,subst_finalRank,subst_data,fact,subst_ap2]
  ipra_scope i sh Δ shifting [m,k,r,a,b,w,j,τ,M,L]
  exact row_reciprocal ρ i (pairT τ' (pairT j' (input k' r' a' b' w'))) b' M' L' hm
    (row_guard excess heavy m' k' r' a' b' w' j' τ' i ok hj) fit

private theorem lift_reciprocal (excess heavy : Bool) (m H k r a b w j M L : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (ok : Γ ⊢[PRAAx] guards m k r a b w)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) (hj : Γ ⊢[PRAAx] le j m) :
    let ρ := rows excess heavy
    let y := input k r a b w
    Γ ⊢[PRAAx] under one (inst2 (atLift ρ) j (pairT H y)) (fact L)
      (-ZT.ofNat (inst2 (lifts ρ) j (pack H k r M L one zero y))) := by
  intro ρ y
  let x := pairT j y
  let N := finalRank k j r
  have hd := factorial_positive (Γ := Γ) L
  refine under_congr hd (.eqRefl _) (at_lift ρ j H k r a b w).eqSymm (.eqRefl _) ?_
    (under_reciprocal_product (atPlace ρ) (places ρ) (pairT N x)
      (TerminalGainArchLiftFold.pack N M L one zero x) H (fact L) hd ?_)
  · exact ZT.eq_of_parts (.eqRefl _) (TerminalGainArchChain.read ρ j H k r M L one zero y).eqSymm
  ipra_enter [_hi] with [hm,ok,fit,hj]
    using [x,y,N,subst_guards,subst_input,subst_finalRank,TerminalGainArchLiftFold.subst_pack,fact,subst_ap2]
  ipra_scope τ sh Δ shifting [m,k,r,a,b,w,j,M,L]
  exact place_reciprocal excess heavy m' k' r' a' b' w' j' τ M' L' hm ok fit hj

theorem block_reciprocal (excess heavy : Bool) (m H k r a b w M L : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (ok : Γ ⊢[PRAAx] guards m k r a b w)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) :
    let y := input k r a b w
    let f := lifts (rows excess heavy)
    Γ ⊢[PRAAx] under one (factorials excess heavy m H k r a b w) (fact L)
      (-ZT.ofNat (ap2 (sumF f) m (pack H k r M L one zero y))) := by
  intro y f
  refine under_reciprocal_product (atLift (rows excess heavy)) f (pairT H y)
    (pack H k r M L one zero y) m (fact L) (factorial_positive L) ?_
  ipra_enter [hj] with [hm,ok,fit] using [y,subst_guards,subst_input,subst_finalRank,subst_pack,fact,subst_ap2]
  ipra_scope j sh Δ shifting [m,H,k,r,a,b,w,M,L]
  exact lift_reciprocal excess heavy m' H' k' r' a' b' w' j M' L' hm ok fit (le_of_lt hj)

theorem factors_reciprocal {Δ : List (Fm PTm 1)} (s : Inputs) (x t M L : PTm 1)
    (hm : Δ ⊢[PRAAx] le one M) :
    let z := TerminalGainCofinalSource.data s x t one zero
    let k := z.rank
    let r := auxiliaryRank x
    let m := z.lifts
    let b := z.base
    let w := offWeight x z.far b
    (Δ ⊢[PRAAx] guards m k r (x*b) b w) →
    (Δ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) →
    (Δ ⊢[PRAAx] under one (factorialProduct s x t) (fact L) (-ZT.ofNat (factorialSum s x t M L))) := by
  intro z k r m b w ok fit
  let c := totalPlaceCount x
  let u := length z.places
  let f := fullCount s.leftModulus x
  have hd := factorial_positive (Γ := Δ) L
  have row (e h : Bool) (H : PTm 1) := block_reciprocal e h m H k r (x*b) b w M L hm ok fit
  have all := RationalLogarithmRate.product hd
    (RationalLogarithmRate.product hd (row true false c) (row false true u))
    (row false false (monus f (c+u)))
  refine under_congr hd ((congrMul (one_mul _) (.eqRefl _)).eqTrans (one_mul _))
    (.eqRefl _) (.eqRefl _) ?_ all
  dsimp only [factorialSum]
  ipra_ring

#print axioms block_reciprocal
#print axioms factors_reciprocal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
