import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilteredHilbert90

/-! # The cyclic trace has fixed image and the filter recovers the identity -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_one)
open RationalSignedInteger (natCode)
open RationalCyclicAction (power)
open RationalMatrixValuation (nat_scale_congr)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {E d S P n A B m X : PTm 1}

private theorem scale_unit_power {k : ℕ} {Γ : List (Fm PTm k)} (W d i : PTm k) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (pw one i)) W d d) W d d :=
  matEq_trans (nat_scale_congr _ _ _ (pw_base_one i)) (scaleMat_one W d d)

theorem trace_fixed {k : ℕ} {Γ : List (Fm PTm k)} {S d n : PTm k}
    (period : Γ ⊢[PRAAx] matEq (power S d n) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (matMul S (scaledOrbit S d one n) d d d) (scaledOrbit S d one n) d d :=
  matEq_trans (scaledOrbit_eigen (matEq_trans period
    (matEq_symm (scale_unit_power (identityMat d) d n)))) (scaleMat_one _ _ _)

theorem CyclicDescent.fixed_trace (t : CyclicDescent M x p q S P n) (X : PTm 1) :
    let Y := matMul (scaledOrbit S p.d one n) X p.d p.d one
    matEq (matMul S Y p.d p.d one) Y p.d one ∈ theory M x := by
  ipra_derive [period := t.period]
  exact matEq_trans (matEq_symm (matMul_assoc S (scaledOrbit S p.d one n) X p.d p.d p.d one))
    (matMul_congr_left X p.d p.d one (trace_fixed period))

theorem Separates.trace (f : Separates M x E S d n A B m) (hn : le one n ∈ theory M x) :
    matEq (filtered E d A B (scaledOrbit S d one n) m) (identityMat d) d d ∈ theory M x := by
  ipra_derive [hn,unit := f.unit,kill := f.kill]
  exact matEq_trans (filtered_orbit E d A B S m one n hn unit kill)
    (scale_unit_power _ _ _)

#print axioms trace_fixed
#print axioms CyclicDescent.fixed_trace
#print axioms Separates.trace

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
