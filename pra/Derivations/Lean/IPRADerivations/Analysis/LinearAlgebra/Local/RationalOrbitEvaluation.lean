import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNorm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowerReduction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # Exact transport of Gaussian row evaluations along a periodic action -/

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicAction (power power_add power_rem)
open RationalMatrixAlgebra (matEq matMul identityMat matEq_trans matEq_symm
  matMul_congr_right matMul_congr_left matMul_assoc product_code cell_congr)
open RationalRowEvaluation (dot evaluate)

section
variable {m : ℕ} {Γ : List (Fm PTm m)} {S d n α Y v : PTm m}

/-- Evaluation commutes with transport as an equality of rational codes. -/
theorem orbit_dot (R k : PTm m) (hn : Γ ⊢[PRAAx] le one n)
    (per : Γ ⊢[PRAAx] matEq (power S d n) (identityMat d) d d)
    (eq : Γ ⊢[PRAAx] matEq Y (matMul (power S d α) v d d one) d one) :
    Γ ⊢[PRAAx] dot (matMul R (power S d k) one d d) d Y ≐
      dot (matMul R (power S d (rem (k+α) n)) one d d) d v := by
  have step := matEq_trans (matEq_symm (power_add S d k α)) (power_rem (k+α) hn per)
  have row := matEq_trans (matMul_assoc R (power S d k) (power S d α) one d d d)
    (matMul_congr_right R one d d step)
  unfold dot
  refine cell_congr (product_code ?_) (.eqRefl _) (.eqRefl _)
  exact ipra_chain matEq_trans [
    matMul_congr_right (matMul R (power S d k) one d d) one d one eq,
    matEq_symm (matMul_assoc (matMul R (power S d k) one d d) (power S d α) v one d d one),
    matMul_congr_left v one d one row]

end

theorem PeriodicAction.orbit_evaluate {M : PRAModel} {x : M.V} {p : OrderProgram}
    {S n α Y v : PTm 1} (t : PeriodicAction M x p S n) (U V : PTm 2) (k l : PTm 1)
    (eq : matEq Y (matMul (power S p.d α) v p.d p.d one) p.d one ∈ theory M x) :
    let g := PlaceRows.orbit U V S p.d
    (evaluate (g.real k l) (g.imag k l) p.d Y ≐
      evaluate (g.real (rem (k+α) n) l) (g.imag (rem (k+α) n) l) p.d v) ∈ theory M x := by
  intro g
  simp only [g,PlaceRows.orbit_real,PlaceRows.orbit_imag]
  ipra_derive [hn := t.positive,per := t.period,eq]
  have a := congrFst (orbit_dot (inst2 U l (var 0)) k hn per eq)
  have b := congrFst (orbit_dot (inst2 V l (var 0)) k hn per eq)
  exact congrPairT (congrPairT (congrFst a) (congrSnd a)) (congrPairT (congrFst b) (congrSnd b))

#print axioms orbit_dot
#print axioms PeriodicAction.orbit_evaluate

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
