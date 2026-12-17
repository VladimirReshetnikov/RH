import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLocalTests

/-! # The determinant contribution of the integral selected columns

Use the residue pool of the selection theorem. The same measured columns
enter the graph construction at every prime. Their integral replacement
changes the Gram determinant by a square, paid by twice the index charge
at the denominator of the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalCyclicAction (retained)
open RationalGraphColumns (cleared clears cleared_volume divisor divisor_pos)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)
open RootFreeGreedyRank (greedyStepCount199)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadColumnBasis (scalarMoves sumWidth degreeRoom)
open SpreadRamifiedOrbit (selectionResult)
open TerminalJoinNearBound (base baseLogNum baseLogDen charge loss)

variable {Γ : List (Fm PTm 1)}

theorem selection_volume (S : Inputs) (n t M : PTm 1) (U : PTm 2)
    (G H E F Z N m s v y f ℓ J R L α Dc Zn : PTm 1)
    (shape q c Y X k z B cutoff disc modulus steps height : PTm 1)
    {b h degree bound : PTm 1} {a : PrimeData 2}
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth shape q c (pw (succ z) f * B))
    (room : Γ ⊢[PRAAx] degreeRoom shape q c k f b h degree bound) :
    let I : Index 1 := ⟨succ (succ z),cutoff,disc,modulus,steps,height,base S n t⟩
    let P := matMul E F m m m
    let T := scalarMoves shape q c z f B
    let V := pool shape q c Y X k f z B P Z m s
    let x := greedy199Param G zero V m s y
    let j := greedyStepCount199 v (retained H T s f) (baseLogNum S n t M) (baseLogDen S n t M)
    let r := greedyRank (translateBlockBody U) G N m s x j
    let W := matMul R (greedyBasis (translateBlockBody U) G N m s x j) L m r
    let d := divisor W L r
    let C := cleared W L r
    (Γ ⊢[PRAAx] le (rate I f * Dc) (Zn * unit S n t M)) →
    (Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L
      α (allowance I ℓ f s) V s) →
    (Γ ⊢[PRAAx] everyPrime I U shape q c Y X k f b z B R L m N y P Z s a) →
    (Γ ⊢[PRAAx] integerRect C L r ⋏ le one d ⋏ dvd d (pw (multiplier I f s) j) ⋏
      rationalEq (determinant (metricGram J C L r) r)
        (multiply (natCode (d*d)) (determinant (metricGram J W L r) r)) ⋏
      le (pw (d*d) Dc) (pw two (Zn * (two * charge S n t M j s))) ⋏
      le (pw d Dc) (pw two (Zn * (num 3*v*loss S n t M)))) := by
  intro I P T V x j r W d C rateBound sel localData
  have tests := all_budgets G dim room localData
  have paid := selection_charge S n t M I U G H E F T N m s v y f ℓ J R L α V s Dc Zn
    (Common.one_le_succ (succ z)) sym piv hN rateBound sel tests
  ipra_rcases paid as ⟨div,cost,lossBound⟩
  refine .andI (clears W L r) (.andI (divisor_pos W L r) (.andI div
    (.andI (cleared_volume J W L r) (.andI ?_ lossBound))))
  exact le_congr (pw_mul_bases d d Dc).eqSymm
    ((pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
    (Common.mul_le_mul cost cost)

#print axioms selection_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
