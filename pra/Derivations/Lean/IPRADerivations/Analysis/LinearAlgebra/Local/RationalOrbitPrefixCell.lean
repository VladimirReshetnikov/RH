import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPeakExponent
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomialZero
import IPRADerivations.Foundations.GeneratedModels.BoxPrefixStep

/-! # Building an orbit monomial one cell at a time -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation cutBox cellBox cutBox_full cutBox_out
  cutBox_step scaleBox flatEntry)
open RationalMatrixAlgebra (matEq matEq_trans)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q k a : PTm 1}

theorem PeriodicAction.cut_value_zero (t : PeriodicAction M x p S n) (V : PTm 2) (A : PTm 3)
    (q : PTm 1) : matEq (orbitValue p S n q V (cutBox A q zero)) p.e p.d one ∈ theory M x :=
  t.orbitMonomial_zero V fun _ _ _ _ => cutBox_out A (of_derivation .nil (zero_le _))

theorem cut_value_full (p : OrderProgram) (S n q : PTm 1) (V : PTm 2) (A : PTm 3) :
    matEq (orbitValue p S n q V (cutBox A q (n*q))) (orbitValue p S n q V A)
      p.d one ∈ theory M x :=
  orbitMonomial_congr _ _ _ _ _ fun _ _ hi hj => cutBox_full A hi hj

theorem PeriodicAction.cut_value_succ (t : PeriodicAction M x p S n) (V : PTm 2) (A : PTm 3)
    (q k : PTm 1) :
    matEq (orbitValue p S n q V (cutBox A q (succ k)))
      (powerTimes p.E p.e p.d (orbitValue p S n q V (cellBox (quo k q) (rem k q)))
        (orbitValue p S n q V (cutBox A q k)) (flatEntry A q k)) p.d one ∈ theory M x := by
  let F := cellBox (quo k q) (rem k q)
  let c := flatEntry A q k
  have e := orbitMonomial_congr p.E p.e S p.d V (k := n) (q := q) (M := M) (x := x)
    (fun i _ _ hj => cutBox_step A k i hj)
  unfold orbitValue powerTimes
  ipra_derive [ord := t.source,e,h := t.orbitMonomial_add V (cutBox A q k)
    (scaleBox c F) q n (var 0),pow := t.scale_power V F q c]
  refine matEq_trans e (matEq_trans h ?_)
  ipra_alg_expr ord.andE₁.andE₁ with [pow]
  rw [pow,_root_.mul_comm]

#print axioms PeriodicAction.cut_value_zero
#print axioms cut_value_full
#print axioms PeriodicAction.cut_value_succ

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
