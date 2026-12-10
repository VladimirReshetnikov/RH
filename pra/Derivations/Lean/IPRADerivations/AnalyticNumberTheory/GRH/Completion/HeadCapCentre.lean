import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinCap

/-!
# The negative centre of the moving source

Notation of `NodeJoinCap`: the moving source of the cofinal near bound at a packed input `X` has the
two rounded centre charges `c₊ = movingPos`, `c₋ = movingNeg` (integers over the factorial
`F = H(X)!` of the moving configuration). `PrimeRemainderUniformCenterCap.center_column_bound`
bounds their SUM by `F·cap(q, d, J)`; `NodeJoinCap.moving_centre_cap` keeps the summand `c₊`.

## Results (arbitrary terms, arbitrary context)

* `moving_centres_cap`: `c₊(X) + c₋(X) ≤ F(X)·cap(q(X), d(X), J(X))` at every packed input at which
  `q, d` form a source;
* `moving_neg_cap`: **`c₋(X) ≤ F(X)·cap(q(X), d(X), J(X))`**;
* `node_neg_cap`: `c₋(X_i) ≤ F_i·C(x)` at every node, `C(x) = NodeJoinCap.centreCap s₀ x`, from the
  source guard `srcF` at the datum.

Not proved here: nothing beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs configuredSource centerStage fineDenominator orderedGrid)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderCenterProgram (original_center_at)
open PrimeRemainderChosenCenterFloor (center_floor_le_chosen)
open PrimeRemainderChartProgramReadback (subst_chosenCenterClock subst_uniformCenterCap)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderUniformCenterCap (cap center_column_bound)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsCofinal (movingConfig movingSource movingNeg movingPos)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open BlockNodesLift (source_at_packed subst_source)
open NodeSourceDensity (nodeInput)
open NodeJoinCap (centreCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The two centre charges of the moving source at a packed input** are together at most
`F · cap(q, d, J)` read at that input. -/
theorem moving_centres_cap (S : Inputs) (t : PTm 1) (X : PTm n)
    (hSrc : Γ ⊢[PRAAx] source (scalarAt S.leftModulus X) (scalarAt S.twist X)) :
    Γ ⊢[PRAAx] le (scalarAt (movingPos S t) X+scalarAt (movingNeg S t) X)
      (fact (scalarAt (movingSource S t).horizon X)*
        cap (scalarAt S.leftModulus X) (scalarAt S.twist X) (scalarAt S.length X)) := by
  let c := movingConfig S t
  let data := configuredSource c S.leftModulus
  have readS : scalarAt (centerStage c S.leftModulus) X = PrimeRemainderChosenMeshChart.centerClock
      (scalarAt S.leftModulus X) (scalarAt S.length X) (scalarAt c.geometry.scale X)
      (scalarAt (fineDenominator c) X) (scalarAt (orderedGrid c).order X) := by
    simp only [centerStage, scalarAt, subst_chosenCenterClock]
    rfl
  have ha : Γ ⊢[PRAAx] le one (scalarAt c.geometry.scale X) := by
    show Γ ⊢[PRAAx] le one (scalarAt (PrimeRemainderAdmissibleScale.chosenNearScale NearRowsCofinal.cutoffCoordinate
      (PrimeRemainderCofinalNearScale.nearExponent t)) X)
    simp only [PrimeRemainderAdmissibleScale.chosenNearScale, scalarAt, pw, subst_ap2, two, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact pw_one_le Common.one_le_two _
  have hQ : Γ ⊢[PRAAx] le one (scalarAt (fineDenominator c) X) := by
    show Γ ⊢[PRAAx] le one (scalarAt (PrimeRemainderPairFineClock.pairFineDenominator _ _ _ _ _ _ _ _) X)
    simp only [PrimeRemainderPairFineClock.pairFineDenominator, scalarAt, unit, pw, subst_ap2, two, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact pw_one_le Common.one_le_two _
  exact center_column_bound data _ X _ _ _ _ hSrc
    (center_floor_le_chosen _ _ _ _ _ ha hQ)
    (by show Γ ⊢[PRAAx] scalarAt (center (centerStage c S.leftModulus) data.arithmetic.modulus data.arithmetic.twist
          c.length (table data.arithmetic.modulus data.arithmetic.twist)) X ≐ _
        rw [original_center_at, readS]; exact .eqRefl _)

/-- **The negative centre of the moving source at a packed input** is at most `F · cap(q, d, J)`
read at that input. -/
theorem moving_neg_cap (S : Inputs) (t : PTm 1) (X : PTm n)
    (hSrc : Γ ⊢[PRAAx] source (scalarAt S.leftModulus X) (scalarAt S.twist X)) :
    Γ ⊢[PRAAx] le (scalarAt (movingNeg S t) X)
      (fact (scalarAt (movingSource S t).horizon X)*
        cap (scalarAt S.leftModulus X) (scalarAt S.twist X) (scalarAt S.length X)) :=
  le_trans (le_add_left _ _) (moving_centres_cap S t X hSrc)

/-- **The negative centre at a node** is at most `F_i · C(x)`. -/
theorem node_neg_cap (g : Grid) (s₀ : Inputs) (i x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x)) :
    Γ ⊢[PRAAx] le (scalarAt (movingNeg (liftInputs s₀) (lift (blockOrder g))) (nodeInput g i x))
      (fact (scalarAt (movingSource (liftInputs s₀) (lift (blockOrder g))).horizon (nodeInput g i x))*
        centreCap s₀ x) := by
  let k := integerCutoff g i x
  have eC : Γ ⊢[PRAAx] cap (scalarAt (lift s₀.leftModulus) (pairT k x)) (scalarAt (lift s₀.twist) (pairT k x))
      (scalarAt (lift s₀.length) (pairT k x)) ≐ centreCap s₀ x := by
    unfold centreCap lift
    ipra_congr (cap (var 0) (var 1) (var 2) : PTm 3)
      with [at_cutoff_field s₀.leftModulus k x, at_cutoff_field s₀.twist k x, at_cutoff_field s₀.length k x]
      using [subst_uniformCenterCap]
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) eC)
    (moving_neg_cap (liftInputs s₀) (lift (blockOrder g)) (pairT k x)
      (by simpa only [subst_source, scalarAt, liftInputs] using source_at_packed s₀.leftModulus s₀.twist k x srcF))

#print axioms moving_centres_cap
#print axioms moving_neg_cap
#print axioms node_neg_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadCapCentre
