import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialDiskModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialPaid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuerySeed

/-! The clocks, cutoffs and character stages needed on the initial
disk are all paid at one fixed grid datum, outside the point binder.
Only the exponent programs will change when the datum is extended. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialBudget

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourInitialDeterminant (clocks)
open RHContourInitialPaid (guards)
open RHContourInitialTransfer (mesh)
open RHContourMellinModel (normalizer regular)
open RHContourQuery (same sameSource)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (q d J A H T F : PTm n) :=
  (one+RHContourMellinExplicitCompare.cost A H)+RHContourInitialDiskModel.error q d J T F

def input (g h : Grid) (r P : PTm 1) (x y q d J k L m t l p W C E D K κ A H R F : PTm n) :=
  guards g h r x y k L (succ m) p W C E D K κ (normalizer q) A H ⋏
  clocks h P q d k y L m R ⋏ RHContourQueryStages.guards q d J t l m ⋏
  scalarAt h.source.twist y ≐ d ⋏ scalarAt h.source.modulus y ≐ q ⋏
  le one R ⋏ le (mesh k L (succ m)) R ⋏
  le (RHContourInitialDiskPoint.cost (regular q J t l) (twistedRoots q d J t) F*unit m) R

ipra_subst cost [RHContourMellinExplicitCompare.cost,RHContourInitialDiskModel.error]
ipra_subst input [subst_scalarAt,SegmentPositivityTwisted.subst_twistedRoots]

theorem clocks_at (h : Grid) (P : PTm 1) (q d k x y L m R : PTm n)
    (base : Γ ⊢[PRAAx] clocks h P q d k x L m R)
    (fixed : Γ ⊢[PRAAx] same h x y)
    (obs : Γ ⊢[PRAAx] scalarAt P x ≐ scalarAt P y) :
    Γ ⊢[PRAAx] clocks h P q d k y L m R := by
  unfold same sameSource at fixed
  ipra_rcases fixed as ⟨⟨_,_,cut,_,_⟩,_,grid,logs⟩
  simp only [clocks] at base ⊢
  ipra_transport base with [cut,grid,logs,obs]

#print axioms clocks_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialBudget
