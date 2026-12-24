import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Powers of a transported endomorphism

For a map from an order to itself the two denominator factors
agree up to commutation. Cancelling them gives the intertwining
relation for the numerator of the new basis. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 930000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicAction (power power_intertwine)
open RationalIntegralAdjugate (weight)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq matMul matEq_symm matEq_trans matMul_congr_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left)
open RationalMatrixValuation (nat_scale_congr)
open RationalSignedInteger (natCode)

variable {Γ : List (Fm PTm 1)} {p : OrderProgram} {S V : PTm 1}

theorem transport_commute (op : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (eq : Γ ⊢[PRAAx] matEq (transportNum p p S)
      (scaleMat (natCode (transportDen p p)) V p.d p.d) p.d p.d) :
    Γ ⊢[PRAAx] matEq (matMul p.basis V p.d p.d p.d) (matMul S p.basis p.d p.d p.d) p.d p.d := by
  apply cancel_scale (transport_positive (q := p) p op)
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_left (natCode (transportDen p p)) p.basis V p.d p.d p.d),
    matMul_congr_right p.basis p.d p.d p.d (matEq_symm eq),
    transport_basis (q := p) p S op,
    nat_scale_congr _ _ _ (mul_comm p.denom (weight p.basis p.d))]

variable {M : PRAModel} {x : M.V}

theorem UnitalTransport.commute (t : UnitalTransport M x p p S)
    (law : ∀ X, preservesAction p p S X ∈ theory M x) :
    matEq (matMul p.basis (transportMatrix p p S) p.d p.d p.d)
      (matMul S p.basis p.d p.d p.d) p.d p.d ∈ theory M x :=
  ipra_fact [op := t.source,eq := (t.matrix law).2.1] => transport_commute (p := p) op eq

theorem UnitalTransport.power (t : UnitalTransport M x p p S)
    (law : ∀ X, preservesAction p p S X ∈ theory M x) (j : PTm 1) :
    matEq (matMul p.basis (power (transportMatrix p p S) p.d j) p.d p.d p.d)
      (matMul (power S p.d j) p.basis p.d p.d p.d) p.d p.d ∈ theory M x :=
  ipra_fact [eq := t.commute law] => matEq_symm (power_intertwine j (matEq_symm eq))

#print axioms transport_commute
#print axioms UnitalTransport.commute
#print axioms UnitalTransport.power

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
