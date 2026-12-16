import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitMixedTerms

/-! # Charge the two errors to the identity term

The estimate for mixed pairs saves t powers, while deleting the
cutoff saves forty. I measures the identity contribution before
scaling by the multiplier P of the chosen assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 810000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixFamilies (squares squareData scaleOf)
open RationalMatrixAverages (defectBody)
open LeanProofs.IPRA.Combinatorics.WeightedTests (portion mixed_charge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linkMoments (U B f h : PTm 2) (G H A N m s y r z u P b a c C Q I t : PTm n) :=
  let Z := defectBody U B
  let w := gapData G H A m s y r
  let L := portion squares f h N (squareData B H s N r) z u
  let R := portion squares f h N (squareData Z H s N w) z u
  let budget := N*(s*s)
  let F := scaleOf B H s N r
  le one Q ⋏ le (a*(P*C)) (c*(Q*budget)) ⋏
    le (pw b t*(Q*L)) (pw b t*(F*C)+Q*(F*I)) ⋏
    le (pw b (num 40)*R) (scaleOf Z H s N w*I)

theorem charge_identity {U B f h : PTm 2} {G H A N m s y r z u P b a c C Q I t : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (ht : Γ ⊢[PRAAx] le (num 40) t)
    (size : Γ ⊢[PRAAx] le (P*I) (N*(s*s)))
    (test : Γ ⊢[PRAAx] linkMoments U B f h G H A N m s y r z u P b a c C Q I t) :
    Γ ⊢[PRAAx] linkComparison U B f h G H A N m s y r z u P b a c C Q := by
  unfold linkMoments at test
  ipra_rcases test as ⟨hq,main,pairs,cut⟩
  refine .andI hq (.andI main (.andI
    (mixed_charge (pw_one_le hb _) (pw_le_pw_exp hb ht) size pairs) ?_))
  exact le_trans (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left P cut)) (mul_le_mul_left _ size)

#print axioms charge_identity

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
