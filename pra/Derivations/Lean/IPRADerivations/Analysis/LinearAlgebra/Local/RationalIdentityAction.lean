import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNorm

/-! # The identity action has period one -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicAction (power_zero power_succ)
open RationalCyclicProduct (respects)
open RationalIntegralBlocks (integer_identity)
open RationalMatrixAlgebra (identityMat subst_identityMat subst_matEq subst_matMul
  matEq_trans matEq_symm matMul_id_left matMul_id_right)
open RationalStarAlgebraTraceForm (stdCol regRep_congr_matEq)

theorem respects_identity {n : ℕ} {Γ : List (Fm PTm n)} (E d : PTm n) :
    Γ ⊢[PRAAx] respects E (identityMat d) d := by
  unfold respects
  ipra_enter [_hj] using [subst_identityMat]
  ipra_scope j _ _ shifting [E,d]
  exact ipra_chain matEq_trans [
    matMul_id_right _ _ _,
    regRep_congr_matEq (E := E') (matMul_id_left (stdCol d' j) d' one),
    matEq_symm (matMul_id_left _ _ _)]

theorem identity_action {M : PRAModel} {x : M.V} {p : OrderProgram}
    (ord : orderData p.E p.e p.d p.D ∈ theory M x) : PeriodicAction M x p (identityMat p.d) one := by
  refine ⟨ord,?_,?_,?_,?_,?_⟩
  · ipra_derive []
    exact le_refl one
  · ipra_derive []
    exact integer_identity p.d
  · ipra_derive []
    exact matMul_id_left p.e p.d one
  · ipra_derive []
    exact respects_identity p.E p.d
  · ipra_derive []
    ipra_rw [power_succ (identityMat p.d) p.d zero,power_zero] using [subst_matEq,subst_matMul]
    exact matMul_id_right _ _ _

#print axioms respects_identity
#print axioms identity_action

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
