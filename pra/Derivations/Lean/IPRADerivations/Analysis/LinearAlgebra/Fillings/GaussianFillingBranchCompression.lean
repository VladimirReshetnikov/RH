import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRestriction

/-! Compressing a filling operator along the branch inclusion amounts
to extending both its row and its column selectors. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingAction (operator matrix value subst_value identityInputs matrix_at
  matrix_cross_gram_at value_equal adjoint_identityInputs_composition operator_restriction)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (decodedFilling increasingFillings subst_diagramRowValid)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d i j : PTm n}

theorem compression_at (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount A d))
    (hj : Γ ⊢[PRAAx] lt j (retainedFillingCount A d)) :
    let J := embedding A D d
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    Γ ⊢[PRAAx] cell (rightMap (adjoint J m k) (rightMap (operator D W d) J m m k) k m k) i j ≐
      value D W (extend A D (decodedFilling A d i) d) (extend A D (decodedFilling A d j) d) d := by
  intro J m k
  have hy : Γ ⊢[PRAAx] markedRowsValid D (embedded A D d) d (retainedFillingCount A d) := by
    unfold markedRowsValid
    ipra_enter [hl] with [ha,b] using [subst_fillingValid,subst_branches,subst_embedded,
      subst_retainedFillingCount,subst_entry,subst_diagramRowValid]
    exact (embedded_at ha b hl).andE₁
  have e : Γ ⊢[PRAAx] rightMap (operator D W d) J m m k ≐
      matrix D W d (increasingFillings D d) (embedded A D d) m k := operator_restriction W hd hy
  ipra_rw [e] using [subst_cell,subst_rightMap]
  have p := (embedded_at ha b hi).andE₁
  have q := (embedded_at ha b hj).andE₁
  refine (matrix_cross_gram_at D (identityInputs D d) W d (embedded A D d) (embedded A D d)
    hd hi hj p q).eqSymm.eqTrans ?_
  refine (matrix_at _ _ _ _ _ hi hj).eqTrans ((value_equal (adjoint_identityInputs_composition D W d)
    p q).eqTrans ?_)
  ipra_rw [embedded_entry D hi,embedded_entry D hj] using [subst_value]

#print axioms compression_at

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
