import IPRADerivations.Combinatorics.WeightedTests.SpreadPortionInclusion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkSums

/-! # Common upper bounds for the two residual sums

The cross terms and the squared defect have different weights. A
single inclusion of the selected portion into a larger set permits
both bounds to be checked on that set. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests (included portion_le)
open RationalMatrixFamilies
open RationalClearedSums (weights params)
open RationalFiniteSum (denominator)
open RationalMatrixAverages (defectBody)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residualBound (U X g : PTm 2) (G H A N m s K y x v b I t : PTm n) :=
  let B := pieceSum X
  let r := sumData s K x
  let Z := errorBody (crossError B X)
  let e := pairT K (errorData H H s r x)
  let V := defectBody U B
  let w := gapData G H A m s y r
  le (pw b t*total (weights Z) g N (params Z N e) v) (denominator Z N e*I) ⋏
    le (pw b (num 40)*total squares g N (squareData V H s N w) v) (scaleOf V H s N w*I)

theorem residual_of_included {U X f h g : PTm 2} {G H A N m s K y x z u v b I t : PTm n}
    (inc : Γ ⊢[PRAAx] included f h g N z u v)
    (bounds : Γ ⊢[PRAAx] residualBound U X g G H A N m s K y x v b I t) :
    Γ ⊢[PRAAx] residualTests U X f h G H A N m s K y x z u b I t :=
  .andI (le_trans (mul_le_mul_left _ (portion_le _ _ inc)) bounds.andE₁)
    (le_trans (mul_le_mul_left _ (portion_le squares _ inc)) bounds.andE₂)

#print axioms residual_of_included

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
