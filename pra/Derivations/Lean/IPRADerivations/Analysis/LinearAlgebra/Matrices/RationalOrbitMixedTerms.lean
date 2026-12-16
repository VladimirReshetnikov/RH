import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitApproximation
import IPRADerivations.Combinatorics.WeightedTests.SpreadMixedTerms

/-! # Approximation from the diagonal link contribution and two errors

The cut family B is a sum of links. Its squared norm may exceed
the diagonal contribution C/Q. Allow a mixed contribution and an
independent error for the difference between the orbit and B. -/

set_option autoImplicit false
set_option maxHeartbeats 810000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixFamilies (squares squareData scaleOf)
open RationalMatrixAverages (defectBody)
open LeanProofs.IPRA.Combinatorics.WeightedTests (portion mixed_room mixed_budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linkComparison (U B f h : PTm 2) (G H A N m s y r z u P b a c C Q : PTm n) :=
  let Z := defectBody U B
  let w := gapData G H A m s y r
  let L := portion squares f h N (squareData B H s N r) z u
  let R := portion squares f h N (squareData Z H s N w) z u
  let budget := N*(s*s)
  let F := scaleOf B H s N r
  le one Q ⋏ le (a*(P*C)) (c*(Q*budget)) ⋏
    le (pw b (num 40)*(Q*(P*L))) (pw b (num 40)*(F*(P*C))+Q*(F*budget)) ⋏
    le (pw b (num 40)*(P*R)) (scaleOf Z H s N w*budget)

theorem approximation_of_links {U B f h : PTm 2} {G H A N m s y r z u P b a c C Q : PTm n}
    (hb : Γ ⊢[PRAAx] le two b)
    (mode : a = pw b (num 4) ∨ a = num 8)
    (test : Γ ⊢[PRAAx] linkComparison U B f h G H A N m s y r z u P b a c C Q) :
    Γ ⊢[PRAAx] approximation U B f h G H A N m s y r z u P b a c := by
  have room : Γ ⊢[PRAAx] le (two*a) (pw b (num 40)) := by
    rcases mode with rfl | rfl
    · exact (mixed_room hb).andE₁
    · exact (mixed_room hb).andE₂
  unfold linkComparison at test
  ipra_rcases test as ⟨hq,main,mixed,cut⟩
  exact mixed_budget hb hq room main mixed cut

#print axioms approximation_of_links

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
