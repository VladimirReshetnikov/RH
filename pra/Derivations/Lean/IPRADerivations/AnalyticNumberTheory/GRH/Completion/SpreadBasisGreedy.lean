import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadGreedyStack

/-! The rank in the scalar budget is exactly the boundary in the
computed frame. On its two sides read the actual translate and the
supplement, using the same positions in the ambient matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowIndependence (transpose)
open SpreadGreedyStack (target domain score rankBody read_rank)
open SpreadTranslateStack (column stack spanRank subst_spanRank)
open SpreadGreedyScalar (labels)

variable {Γ : List (Fm PTm 1)}

variable (S : Inputs) (n t M : PTm 1) (f : PTm 3) (v s y : PTm 1)

theorem boundary (hv : Γ ⊢[PRAAx] target y ≐ v) (hs : Γ ⊢[PRAAx] domain y ≐ s) :
    let c := labels S n t M (score f) v s y
    Γ ⊢[PRAAx] SpreadGreedyScalar.rank S n t M (score f) (rankBody f) v s y ≐
      spanRank f c v s y := by
  intro c
  unfold SpreadGreedyScalar.rank
  rw [read_rank]
  ipra_rw [hv,hs] using [subst_spanRank]

variable (g : PTm 3) (B Z R w i j : PTm 1)

theorem translated_entry (hv : Γ ⊢[PRAAx] target y ≐ v) (hs : Γ ⊢[PRAAx] domain y ≐ s)
    (h : Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v) (hi : Γ ⊢[PRAAx] lt i R)
    (hj : Γ ⊢[PRAAx] lt j (SpreadGreedyScalar.rank S n t M (score f) (rankBody f) v s y)) :
    let c := labels S n t M (score f) v s y
    let m := SpreadTranslateStack.width c s
    let A := stack f c v s y
    let X := stack g c R s y
    let p := position A B v m w j
    Γ ⊢[PRAAx] lt p m ⋏ cell (lifted A B X Z R v m w) i j ≐ column g i p c s y := by
  intro c m A X p
  have first := lt_congr (.eqRefl j) (boundary S n t M f v s y hv hs) hj
  have hp := primary_column A B v m w j h first
  exact .andI hp ((lifted_primary A B X Z R v m w i j h hi first).eqTrans
    (SpreadTranslateStack.read g c R s y i p hi hp))

theorem supplement_entry (hv : Γ ⊢[PRAAx] target y ≐ v) (hs : Γ ⊢[PRAAx] domain y ≐ s)
    (h : Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v) (hi : Γ ⊢[PRAAx] lt i R)
    (lo : Γ ⊢[PRAAx] le (SpreadGreedyScalar.rank S n t M (score f) (rankBody f) v s y) j)
    (hj : Γ ⊢[PRAAx] lt j v) :
    let c := labels S n t M (score f) v s y
    let m := SpreadTranslateStack.width c s
    let A := stack f c v s y
    let X := stack g c R s y
    let p := secondary A B v m w j
    Γ ⊢[PRAAx] lt p w ⋏ cell (lifted A B X Z R v m w) i j ≐ cell Z i p := by
  intro c m A X p
  have last := le_congr (boundary S n t M f v s y hv hs) (.eqRefl j) lo
  exact .andI (secondary_column A B v m w j h last hj).andE₂
    (lifted_secondary A B X Z R v m w i j h hi last hj)

#print axioms boundary
#print axioms translated_entry
#print axioms supplement_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
