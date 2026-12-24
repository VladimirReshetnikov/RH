import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonic
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductCost
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramRows

/-! # The factorial product of a block of diagram rows

The product uses the row length alone. Three readings of the same
jet sum recover the price, the factorial log numerator and the box
count. Each row pays one endpoint correction, with the row count
bounded by the final rank before summing over places and lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalCofactorMinorBounds (factorial_mono)
open RationalLogarithmRate (harmonicUpper productCost productCost_congr productCost_mono
  product_cost under_congr under_nat_harmonic)
open TerminalGainArchChain (lifts pack subst_finalRank subst_pack)
open TerminalGainArchDiagramPrograms (rows input subst_input)
open TerminalGainArchJetRowFold (cost data subst_data)
open TerminalGainArchLiftFold (places)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainArchScaledJet (jet)
open private read from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetRowFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def atPlace (ρ : PTm 2) : PTm 2 :=
  ap2 (prodF (fact ρ)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private def atLift (ρ : PTm 2) : PTm 2 :=
  let y := sndT (var 1 : PTm 2)
  let N := finalRank (fstT y) (var 0) (fstT (sndT y))
  ap2 (prodF (atPlace ρ)) (fstT (var 1)) (pairT N (pairT (var 0) y))

/-- Product of the row factorials of all lifts and all H places of this type. -/
def factorials (excess heavy : Bool) (m H k r a b w : PTm n) :=
  ap2 (prodF (atLift (rows excess heavy))) m (pairT H (input k r a b w))

ipra_subst factorials [subst_input,subst_ap2]

private theorem at_place (ρ : PTm 2) (τ N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (atPlace ρ) τ (pairT N x) ≐ ap2 (prodF (fact ρ)) N (pairT τ x) := by
  ipra_eval [atPlace,subst_ap2]

private theorem at_lift (ρ : PTm 2) (j H k r a b w : PTm n) :
    let y := input k r a b w
    Γ ⊢[PRAAx] inst2 (atLift ρ) j (pairT H y) ≐
      ap2 (prodF (atPlace ρ)) H (pairT (finalRank k j r) (pairT j y)) := by
  intro y
  dsimp only [y,input]
  ipra_eval [atLift,subst_ap2,subst_finalRank]

private theorem row_cost (ρ : PTm 2) (i x b M L E V : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (len : Γ ⊢[PRAAx] le (inst2 ρ i x) (pw b two))
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) :
    Γ ⊢[PRAAx] productCost (inst2 (fact ρ) i x) (inst2 (cost ρ) i (data M L E V x))
      (inst2 (cost ρ) i (data M L one zero x)) (inst2 (cost ρ) i (data M L zero one x))
      E V M (fact L) one := by
  let d := inst2 ρ i x
  have cap := le_trans (mul_le_mul_left M (Order.succ_le_succ (factorial_mono d _ len))) fit
  have hd := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  have hz : inst2 (fact ρ) i x = fact d := by simp only [d,inst2,fact,subst_ap2,PTm.subst_zero]
  have hj : Γ ⊢[PRAAx] inst2 (cost ρ) i (data M L one zero x) ≐ logNum M (fact L) (fact d) := by
    refine (read ρ M L one zero x i).eqTrans ?_
    unfold jet
    ipra_ring
  rw [hz]
  refine productCost_congr (.eqRefl _) (read ρ M L E V x i).eqSymm hj.eqSymm
    (length_at ρ M L x i).eqSymm (.andI (.eqRefl _) ?_)
  refine under_congr hd (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
    (under_nat_harmonic (factorial_positive d) hm cap)
  ipra_lc [harmonicUpper,logNum]

private theorem place_cost (excess heavy : Bool) (m k r a b w j τ M L E V : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (ok : Γ ⊢[PRAAx] guards m k r a b w)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) (hj : Γ ⊢[PRAAx] le j m) :
    let ρ := rows excess heavy
    let x := pairT j (input k r a b w)
    let N := finalRank k j r
    Γ ⊢[PRAAx] productCost (inst2 (atPlace ρ) τ (pairT N x))
      (inst2 (places ρ) τ (TerminalGainArchLiftFold.pack N M L E V x))
      (inst2 (places ρ) τ (TerminalGainArchLiftFold.pack N M L one zero x))
      (inst2 (places ρ) τ (TerminalGainArchLiftFold.pack N M L zero one x))
      E V M (fact L) (finalRank k m r) := by
  intro ρ x N
  let y := pairT τ x
  have hd := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  have slots : Γ ⊢[PRAAx] le (N*one) (finalRank k m r) :=
    le_congr (Common.mul_one_right N).eqSymm (.eqRefl _)
      (add_le_add_left k (mul_le_mul_right (num 5*r+one) hj))
  refine productCost_congr (at_place ρ τ N x).eqSymm
    (TerminalGainArchLiftFold.read ρ τ N M L E V x).eqSymm
    (TerminalGainArchLiftFold.read ρ τ N M L one zero x).eqSymm
    (TerminalGainArchLiftFold.read ρ τ N M L zero one x).eqSymm (productCost_mono hd slots ?_)
  refine product_cost (fact ρ) (cost ρ) y (data M L E V y) (data M L one zero y)
    (data M L zero one y) N E V M (fact L) one hd ?_
  ipra_enter [_hi] with [hm,ok,fit,hj]
    using [x,y,N,subst_guards,subst_input,subst_finalRank,subst_data,fact,subst_ap2]
  ipra_scope i sh Δ shifting [m,k,r,a,b,w,j,τ,M,L,E,V]
  exact row_cost ρ i (pairT τ' (pairT j' (input k' r' a' b' w'))) b' M' L' E' V' hm
    (row_guard excess heavy m' k' r' a' b' w' j' τ' i ok hj) fit

private theorem lift_cost (excess heavy : Bool) (m H k r a b w j M L E V : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (ok : Γ ⊢[PRAAx] guards m k r a b w)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) (hj : Γ ⊢[PRAAx] le j m) :
    let ρ := rows excess heavy
    let y := input k r a b w
    Γ ⊢[PRAAx] productCost (inst2 (atLift ρ) j (pairT H y))
      (inst2 (lifts ρ) j (pack H k r M L E V y))
      (inst2 (lifts ρ) j (pack H k r M L one zero y))
      (inst2 (lifts ρ) j (pack H k r M L zero one y))
      E V M (fact L) (H*finalRank k m r) := by
  intro ρ y
  let x := pairT j y
  let N := finalRank k j r
  have hd := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  refine productCost_congr (at_lift ρ j H k r a b w).eqSymm
    (TerminalGainArchChain.read ρ j H k r M L E V y).eqSymm
    (TerminalGainArchChain.read ρ j H k r M L one zero y).eqSymm
    (TerminalGainArchChain.read ρ j H k r M L zero one y).eqSymm ?_
  refine product_cost (atPlace ρ) (places ρ) (pairT N x) (TerminalGainArchLiftFold.pack N M L E V x)
    (TerminalGainArchLiftFold.pack N M L one zero x) (TerminalGainArchLiftFold.pack N M L zero one x)
    H E V M (fact L) (finalRank k m r) hd ?_
  ipra_enter [_hi] with [hm,ok,fit,hj]
    using [x,y,N,subst_guards,subst_input,subst_finalRank,TerminalGainArchLiftFold.subst_pack,fact,subst_ap2]
  ipra_scope τ sh Δ shifting [m,k,r,a,b,w,j,M,L,E,V]
  exact place_cost excess heavy m' k' r' a' b' w' j' τ M' L' E' V' hm ok fit hj

theorem block_cost (excess heavy : Bool) (m H k r a b w M L E V : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (ok : Γ ⊢[PRAAx] guards m k r a b w)
    (fit : Γ ⊢[PRAAx] le (M*succ (fact (pw b two))) L) :
    let y := input k r a b w
    let f := lifts (rows excess heavy)
    Γ ⊢[PRAAx] productCost (factorials excess heavy m H k r a b w)
      (ap2 (sumF f) m (pack H k r M L E V y))
      (ap2 (sumF f) m (pack H k r M L one zero y))
      (ap2 (sumF f) m (pack H k r M L zero one y))
      E V M (fact L) (m*(H*finalRank k m r)) := by
  intro y f
  have hd := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  refine product_cost (atLift (rows excess heavy)) f (pairT H y) (pack H k r M L E V y)
    (pack H k r M L one zero y) (pack H k r M L zero one y) m E V M (fact L) (H*finalRank k m r) hd ?_
  ipra_enter [hj] with [hm,ok,fit] using [y,subst_guards,subst_input,subst_finalRank,subst_pack,fact,subst_ap2]
  ipra_scope j sh Δ shifting [m,H,k,r,a,b,w,M,L,E,V]
  exact lift_cost excess heavy m' H' k' r' a' b' w' j M' L' E' V' hm ok fit (le_of_lt hj)

private theorem place_independent (ρ : PTm 2) (N M L x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (cost ρ)) N (data M L zero one x) ≐
      ap2 (sumF (cost ρ)) N (data zero zero zero one x) := by
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_data]
  ipra_scope i _ _ shifting [M,L,x]
  exact (length_at ρ M' L' x' i).eqTrans (length_at ρ zero zero x' i).eqSymm

private theorem lift_independent (ρ : PTm 2) (H N M L x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (places ρ)) H (TerminalGainArchLiftFold.pack N M L zero one x) ≐
      ap2 (sumF (places ρ)) H (TerminalGainArchLiftFold.pack N zero zero zero one x) := by
  apply sum_congr_bounded
  ipra_enter [_hi] using [TerminalGainArchLiftFold.subst_pack]
  ipra_scope τ _ _ shifting [N,M,L,x]
  refine (TerminalGainArchLiftFold.read ρ τ N' M' L' zero one x').eqTrans
    (.eqTrans ?_ (TerminalGainArchLiftFold.read ρ τ N' zero zero zero one x').eqSymm)
  exact place_independent ρ N' M' L' (pairT τ x')

/-- The box count keeps no dependence on the harmonic mesh or horizon. -/
theorem lengths_independent (ρ : PTm 2) (m H k r M L x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (lifts ρ)) m (pack H k r M L zero one x) ≐
      ap2 (sumF (lifts ρ)) m (pack H k r zero zero zero one x) := by
  apply sum_congr_bounded
  ipra_enter [_hi] using [subst_pack]
  ipra_scope j _ _ shifting [H,k,r,M,L,x]
  refine (TerminalGainArchChain.read ρ j H' k' r' M' L' zero one x').eqTrans
    (.eqTrans ?_ (TerminalGainArchChain.read ρ j H' k' r' zero zero zero one x').eqSymm)
  exact lift_independent ρ H' (finalRank k' j r') M' L' (pairT j x')

#print axioms block_cost
#print axioms lengths_independent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
