import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRepeatedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSingleLevel

/-! The level residual has energy at most d if the error before projection
has energy at most J d and the J selected rows are translates of the residual. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale.Level

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalRightMapRank (rightMap)
open SpreadGramError (centered)
open SpreadMatrixCompression (energy)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (gram)
open SpreadInducedAction (coisometry same_self)
open SpreadRepeatedEnergy (translated contracted copies_of_translated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem residual_of_projection (s : Level n) (U : PTm 2) (b d M X P R F G J y : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hp : Γ ⊢[PRAAx] orthogonal P G) (hr : Γ ⊢[PRAAx] coisometry R J G)
    (budget : Γ ⊢[PRAAx] positive (qsub (naturalPoint (J*d)) (energy F G (d*d)))) :
    let D := centered (gram X M d) (s.principal b d) d (num 32+num 32)
    let Z := rightMap R (rightMap P F G G (d*d)) J G (d*d)
    (Γ ⊢[PRAAx] translated U Z D J d y) →
    (Γ ⊢[PRAAx] s.residual b d M X) := by
  intro D Z links
  exact contracted P R F Z G J (d*d) d (energy D d d) hj hp hr (same_self _ _ _)
    (copies_of_translated U Z D J d y hd links) budget

#print axioms residual_of_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale.Level
