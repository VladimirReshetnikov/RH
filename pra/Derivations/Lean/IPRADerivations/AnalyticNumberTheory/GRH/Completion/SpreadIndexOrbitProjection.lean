import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbit

/-! # Read the orbit projection from the two moment estimates

The trace frame must have as many columns as the rank of the
product of the two commuting projections. The subsequent greedy
selection can have smaller rank. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode_congr)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalIndependentColumns (isometries selectedRank)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalMetricTraceInequalities (orthProjector_product_trace)
open RationalProjectedEnergy (gramOp nearIdentity leftAction preserves preserves_product ProjectionData OrbitTests)
open RationalSymmetricFactorization (symmetric positivePivots)
open TerminalJoinNearBound (base)

variable {Γ : List (Fm PTm 1)}

theorem orbitInputs_of_commuting (S : Inputs) (n t : PTm 1) {U p q : PTm 2}
    {D D' : ProjectionData 1} {O : OrbitTests 1} {G H E F Z ρ N m s v y w : PTm 1}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (commute : Γ ⊢[PRAAx] matEq (matMul E F m m m) (matMul F E m m m) m m)
    (width : Γ ⊢[PRAAx] v ≐ selectedRank G (matMul E F m m m) m m)
    (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (comm : Γ ⊢[PRAAx] preserves U (matMul E F m m m) N m y)
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (first : Γ ⊢[PRAAx] D.estimates U G H E (scaleMat ρ Z m s) m s (base S n t) N y)
    (second : Γ ⊢[PRAAx] D'.estimates U G H F (scaleMat ρ Z m s) m s (base S n t) N y)
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H (scaleMat ρ Z m s) m s) s (base S n t))
    (check : Γ ⊢[PRAAx] O.check U q G H (scaleMat ρ Z m s) N m s v (base S n t) y w) :
    Γ ⊢[PRAAx] orbitInputs S n t U p q D D' O G H E F Z ρ N m s v y w := by
  have proj := orthProjector_product_trace gs gp first.andE₁ second.andE₁ commute
  have trace := proj.andE₂.eqTrans (natCode_congr width.eqSymm)
  dsimp only [orbitInputs]
  ipra_split!
  · exact hs
  · exact hp
  · exact proj.andE₁
  · exact trace
  · exact iso
  · exact comm
  · exact act
  · exact first
  · exact second
  · exact near
  · exact check

theorem orbitInputs_of_factors (S : Inputs) (n t : PTm 1) {U p q : PTm 2}
    {D D' : ProjectionData 1} {O : OrbitTests 1} {G H E F Z ρ N m s v y w : PTm 1}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (width : Γ ⊢[PRAAx] v ≐ selectedRank G (matMul E F m m m) m m)
    (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (keepE : Γ ⊢[PRAAx] preserves U E N m y)
    (keepF : Γ ⊢[PRAAx] preserves U F N m y)
    (act : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (first : Γ ⊢[PRAAx] D.estimates U G H E (scaleMat ρ Z m s) m s (base S n t) N y)
    (second : Γ ⊢[PRAAx] D'.estimates U G H F (scaleMat ρ Z m s) m s (base S n t) N y)
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H (scaleMat ρ Z m s) m s) s (base S n t))
    (check : Γ ⊢[PRAAx] O.check U q G H (scaleMat ρ Z m s) N m s v (base S n t) y w) :
    Γ ⊢[PRAAx] orbitInputs S n t U p q D D' O G H E F Z ρ N m s v y w :=
  orbitInputs_of_commuting S n t gs gp hs hp (ProjectionData.commute_of_estimates keepE second)
    width iso (preserves_product keepE keepF) act first second near check

#print axioms orbitInputs_of_commuting
#print axioms orbitInputs_of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
