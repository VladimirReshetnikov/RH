import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLocalTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleJoint

/-! # Price the graph determinant directly in the terminal prime rows

The valuation of the powered clearing divisor is bounded by the
original effective request at each prime. This comparison uses no
logarithmic estimate for the product of the prime powers. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open RationalLocalClearing (allBudgets valuesAt greedy_costs power_values)
open RationalGraphColumns (divisor)
open RationalGreedySubspaceSelection (greedyBasis greedyRank)
open RationalMatrixAlgebra (matMul)
open RationalSymmetricFactorization (symmetric positivePivots)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainPrice (at_variable)
open TerminalIndexEffective (allPrimes request)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)} (w : SourceData) (P τ h k : PTm 1)

def sourceIndex : Index 1 :=
  ⟨w.exceptionPrime,w.far,w.twist,w.modulus,w.lifts,w.near*w.base,w.base⟩

theorem request_price :
    request w P τ h (var 0) (Syn.shift (var 0 : PTm 1)) =
      Syn.shift P * Syn.shift τ * price (sourceIndex w) w.placeCount h := by
  have get (a : PTm 1) : scalarAt a (Syn.shift (var 0 : PTm 1)) = Syn.shift a := by
    simpa only [Syn.shift,subst_scalarAt] using
      congrArg Syn.shift (at_variable a)
  simp only [request,get]
  simp only [price,Index.shift,sourceIndex,Syn.shift,PTm.subst_mul]
  rfl

theorem selected_request (U : PTm 2) (R G L N m b y : PTm 1)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] allBudgets U R L N m b y (price (sourceIndex w) w.placeCount h)) :
    let B := greedyBasis U G N m b y τ
    let r := greedyRank U G N m b y τ
    let d := divisor (matMul R B L m r) L r
    Γ ⊢[PRAAx] valuesAt (pw d P) (request w P τ h (var 0) (Syn.shift (var 0 : PTm 1))) := by
  rw [request_price]
  exact power_values _ _ _ _ P τ (greedy_costs U R G L N m b y _ τ sym piv hN tests)

theorem assigned_values {d : PTm 1}
    (prices : Γ ⊢[PRAAx] allPrimes w P τ h k)
    (req : Γ ⊢[PRAAx] valuesAt d (request w P τ h (var 0) (Syn.shift (var 0 : PTm 1)))) :
    Γ ⊢[PRAAx] valuesAt d (row w P (τ*k) (var 0) (Syn.shift (var 0 : PTm 1))) :=
  .allI (.impI (le_trans (req.allOpen.wk.impE Prf.hyp0) (prices.allOpen.wk.impE Prf.hyp0)))

open SpreadColumnBasis (sumWidth degreeRoom)
open RationalGreedySubspaceSelection (greedy199Param translateBlockBody)
open TerminalLatticeSample (charges)

/-- Price the same pool as the selection theorem using the scalar
conditions of the terminal lattice comparison. -/
theorem selected_rows (U : PTm 2) (R G L N m y : PTm 1)
    {S q c Y X b J z B A W H F Z : PTm 1} {a : PrimeData 2}
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] h ≐ sumWidth S q c (pw (succ z) w.placeCount * B))
    (room : Γ ⊢[PRAAx] degreeRoom S q c b w.placeCount J A W H)
    (data : Γ ⊢[PRAAx] everyPrime (sourceIndex w) U S q c Y X b w.placeCount J z B R L m N y F Z h a)
    (terms : Γ ⊢[PRAAx] charges w h k) :
    let V := pool S q c Y X b w.placeCount z B F Z m h
    let x := greedy199Param G zero V m h y
    let r := greedyRank (translateBlockBody U) G N m h x τ
    let C := greedyBasis (translateBlockBody U) G N m h x τ
    let d := divisor (matMul R C L m r) L r
    Γ ⊢[PRAAx] valuesAt (pw d P) (row w P (τ*k) (var 0) (Syn.shift (var 0 : PTm 1))) := by
  unfold charges at terms
  ipra_rcases terms as ⟨digits,width,high,lifts,pos⟩
  have cover := TerminalIndexEffective.bound w P τ h k digits width high lifts pos
  exact assigned_values w P τ h k cover
    (selected_request w P τ h _ _ _ _ _ _ _ _ sym piv hN (all_budgets G dim room data))

#print axioms selected_rows
#print axioms selected_request
#print axioms assigned_values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
