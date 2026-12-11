import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BlockCoverFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealStep

/-! A single harmonic horizon covers both the factorial grid guard
and the logarithm evaluations in every smaller real window. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealHorizon

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open BlockCoverFloor (gridRoom firstWindow)
open PrimeRemainderDyadicCutoffBound (meshFactor)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factorial_bound (H : PTm n) : Γ ⊢[PRAAx] le H (fact H) := by
  ipra_cases (zero_or_succ H) as [hz,hs]
  · ipra_le! with [hz]
  · ipra_rw [hs,fact_succ]
    ipra_le! with [GammaEulerMesh.factorial_positive (pred H)]

variable (g : Grid)

def tall (N x : PTm n) : Fm PTm n :=
  le (meshScale g x*(nodeNum g (two*N) x+nodeDen g x)) (scalarAt g.source.horizon x)

ipra_subst tall [nodeNum,nodeDen,meshScale,meshFactor,subst_scalarAt]

theorem grid (A x : PTm n) (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (h : Γ ⊢[PRAAx] tall g (firstWindow g A x) x) :
    Γ ⊢[PRAAx] gridRoom g A x := by
  refine .andI hu (le_trans ?_ (le_trans h (factorial_bound _)))
  unfold nodeNum firstWindow
  ipra_le!

theorem logarithms (M N x : PTm n) (hm : Γ ⊢[PRAAx] le M N) (h : Γ ⊢[PRAAx] tall g N x) :
    Γ ⊢[PRAAx] le (meshScale g x*(nodeNum g M x+nodeDen g x)) (scalarAt g.source.horizon x) := by
  refine le_trans (mul_le_mul_left _ ?_) h
  unfold nodeNum
  ipra_le! with [hm]

#print axioms grid
#print axioms logarithms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealHorizon
