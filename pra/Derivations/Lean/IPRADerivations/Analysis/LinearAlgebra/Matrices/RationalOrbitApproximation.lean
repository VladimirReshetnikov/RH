import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCounting
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitComparison
import IPRADerivations.Combinatorics.WeightedTests.SpreadScaledCosts

/-! # Charge a selected set using an approximating matrix family

In the terminal case the count applies only on the labelled subset.
In the other case the approximation concerns the open subset. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixFamilies (squares squareData scaleOf scale_positive)
open RationalClearedSums (weights)
open RationalMatrixAverages (defectBody)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalIndependentColumns (isometries)
open LeanProofs.IPRA.Combinatorics.WeightedTests (portion compare_portions proper_scaled
  terminal_scaled terminal_of_split)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (multiplier terminal opened)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def approximation (U B f h : PTm 2) (G H A N m s y r z u P b a c : PTm n) :=
  let Z := defectBody U B
  let w := gapData G H A m s y r
  let L := portion squares f h N (squareData B H s N r) z u
  let R := portion squares f h N (squareData Z H s N w) z u
  let budget := N*(s*s)
  le (a*(P*L)) (c*(scaleOf B H s N r*budget)) ⋏
    le (pw b (num 30)*(P*R)) (scaleOf Z H s N w*budget)

variable {U B f h rank : PTm 2} {G H A N m s v b y r z i u k : PTm n}

theorem opened_of_approximation
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hb : Γ ⊢[PRAAx] le two b)
    (test : Γ ⊢[PRAAx] approximation U B f (remainder h) G H A N m s y r (pairT i z) u
      (multiplier rank b k z i v) b (pw b (num 4)) (pw b (num 4)+one)) :
    Γ ⊢[PRAAx] opened (weights (orbitTerm U)) f rank h N b k (weightData U G H A N m s y)
      z i u v (mainTerm U G H A N m s y) := by
  have sq := compare_portions f (remainder h) (pairT i z) u
    (compare_orbit U B A N y r (pw b (num 4)) gs gp hs hp)
  exact proper_scaled hb (scale_positive _ _ _ _ _) (scale_positive _ _ _ _ _) sq test.andE₁ test.andE₂

theorem terminal_of_approximation
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (hb : Γ ⊢[PRAAx] le (num 3) b) (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (size : Γ ⊢[PRAAx] le (num 4*multiplier rank b k z i v*total f h N (pairT i z) u) (N*s))
    (test : Γ ⊢[PRAAx] approximation U B f (remainder h) G H A N m s y r (pairT i z) u
      (multiplier rank b k z i v) b (num 8) one) :
    Γ ⊢[PRAAx] terminal (weights (orbitTerm U)) f rank N b k (weightData U G H A N m s y)
      z i v (mainTerm U G H A N m s y) := by
  have sq := compare_portions f (remainder h) (pairT i z) u (compare_orbit U B A N y r one gs gp hs hp)
  refine terminal_of_split (weights_capped gs gp hs hp iso hb near) size ?_
  have h2 : Γ ⊢[PRAAx] le two b := by ipra_le! with [hb]
  exact terminal_scaled h2 (scale_positive _ _ _ _ _) (scale_positive _ _ _ _ _) sq
    (le_congr (.eqRefl _) (one_mul _) test.andE₁) test.andE₂

#print axioms opened_of_approximation
#print axioms terminal_of_approximation

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
