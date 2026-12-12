import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCenterReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsCofinal

/-! Compare the actual moving near-source centre with the fixed
real-window pair at every packed cutoff in the cofinal range. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMovingCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit)
open GaussianSignedObservationGrid (rounded)
open NearRowsCofinal (cutoffCoordinate movingConfig movingSource movingNeg movingPos)
open PrimeRemainderCofinalNearScale (cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs orderedGrid)
open RHContourCenterRow (ready)
open SignedGammaMomentBudget (order)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem order_pays {Δ : List (Fm PTm 1)} (b : PTm 1) :
    Δ ⊢[PRAAx] le (succ b) (order (succ (num 13+(b+two)))) := by ipra_le! using [order]

theorem at_cutoff (s : Inputs) (t : PTm 1) (G : Fm PTm 1)
    (large : [G] ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (k x : PTm n) (guard : Γ ⊢[PRAAx] G.subst (fun _ => pairT k x))
    (u m κ L D : PTm n)
    (h : Γ ⊢[PRAAx] ready (scalarAt s.leftModulus (pairT k x)) (scalarAt s.twist (pairT k x))
      (scalarAt s.length (pairT k x)) u m κ L D)
    (hk : Γ ⊢[PRAAx] le k (unit L)) :
    let y := pairT k x
    let w := rounded κ D
    let F := fact (scalarAt (movingSource s t).horizon y)
    Γ ⊢[PRAAx] le (num 3*k*(F*w.neg+D*scalarAt (movingPos s t) y))
      (num 3*k*(D*scalarAt (movingNeg s t) y+F*w.pos)+F*D) := by
  let c := movingConfig s t
  let a := c.geometry.scale
  have costs := cofinal_guards s cutoffCoordinate t (le_trans (le_add_right _ _) large)
  have ha : [G] ⊢[PRAAx] le (num 16) a :=
    le_trans (le_of_eq_add (d := num 62485) (by ipra_ring)) costs.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have fit : [G] ⊢[PRAAx] le cutoffCoordinate (pw a (orderedGrid c).order) :=
    le_trans (le_of_lt costs.andE₁.andE₂)
      (pw_le_pw_exp (le_trans (by ipra_pos) ha) (order_pays (nearExponent t)))
  exact NearRowsCenterReadback.packed c G ha fit k x guard u m κ L D h hk

#print axioms at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMovingCenter
