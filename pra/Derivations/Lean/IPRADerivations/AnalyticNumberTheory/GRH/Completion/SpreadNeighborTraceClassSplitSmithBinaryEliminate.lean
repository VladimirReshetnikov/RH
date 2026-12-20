import IPRADerivations.Core.Chain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryEquations

/-! Eliminate the forward real block using both orders of the product. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalNaturalScale (naturalPoint)
open SpreadMatrixTrace (same chain flip pre post assoc)
open SpreadCodedMatrixAlgebra
open SpreadCodedTraceFamily (matZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B G H u : PTm n}

theorem zero_left (A u : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (matZero u u) A u u u) (matZero u u) u u :=
  GaussianKroneckerOperations.rightMap_zero_left A u u u

theorem eliminate_real (h : Γ ⊢[PRAAx] inverses A B G H u)
    (f : Γ ⊢[PRAAx] canonicalCells H u u) :
    let v := rightMap (rightMap H A u u u) G u u u
    let d := rightMap (rightMap H B u u u) H u u u
    Γ ⊢[PRAAx] same (matSub v (matScale (naturalPoint (num 2310)) d u u) u u) H u u := by
  have g := chain (pre H u (equations h).andE₁) (rightMap_id_right _ _ _ f)
  have s := chain (rightMap_scale_right (Γ := Γ) (naturalPoint (num 2310)) H
    (rightMap B H u u u) u u u) (matScale_congr (.eqRefl _) (flip (assoc H B H u u u u)))
  exact ipra_chain chain [matSub_congr (assoc H A G u u u u) (flip s),
    flip (rightMap_sub_right _ _ _ _ _ _), g]

theorem eliminate_imag (h : Γ ⊢[PRAAx] inverses A B G H u) :
    let a := rightMap (rightMap G B u u u) G u u u
    let b := rightMap (rightMap H A u u u) G u u u
    let c := rightMap (rightMap H B u u u) G u u u
    Γ ⊢[PRAAx] same (matAdd (matAdd a b u u) c u u) (matZero u u) u u := by
  have g := chain (post G u (equations h).andE₂) (zero_left G u)
  exact ipra_chain chain [matAdd_congr (flip (rightMap_add_left _ _ _ _ _ _)) (same_refl _ _ _),
    flip (rightMap_add_left _ _ _ _ _ _), g]

#print axioms zero_left
#print axioms eliminate_real
#print axioms eliminate_imag

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
