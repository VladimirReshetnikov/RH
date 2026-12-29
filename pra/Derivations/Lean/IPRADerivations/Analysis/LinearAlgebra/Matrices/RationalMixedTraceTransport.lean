import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMixedTraces

/-! # Mixed trace tests on spaces of different dimensions

With P = C H D on the common space, move C and D around the trace
so that H stays on its original space. The maps need not be inverses.
The order Aⁱ Tʲ in the transported operator avoids a commutation law. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalArgmin (rationalEq rationalEq_congr)
open RationalCyclicAction (power subst_power projectedTrace)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transport (C H D m r : PTm n) :=
  matMul (matMul C H m r r) D m r m

def mixedOperator (A T C D m r i j : PTm n) :=
  let B := matMul (power A m i) (power T m j) m m m
  matMul (matMul D B r m m) C r m r

ipra_subst transport [subst_matMul]
ipra_subst mixedOperator [subst_matMul,subst_power]

theorem mixedOperator_trace (A T C D H m r i j : PTm n) :
    Γ ⊢[PRAAx] matTrace (matMul (mixedOperator A T C D m r i j) H r r r) r ≐
      projectedTrace T (matMul (transport C H D m r) (power A m i) m m m) m j := by
  unfold mixedOperator projectedTrace transport
  ipra_mat_trace

theorem compare_mixedOperators {A T C D H C' D' H' m r s i j : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq
      (matTrace (matMul (mixedOperator A T C D m r i j) H r r r) r)
      (matTrace (matMul (mixedOperator A T C' D' m s i j) H' s s s) s)) :
    Γ ⊢[PRAAx] rationalEq
      (projectedTrace T (matMul (transport C H D m r) (power A m i) m m m) m j)
      (projectedTrace T (matMul (transport C' H' D' m s) (power A m i) m m m) m j) :=
  rationalEq_congr (mixedOperator_trace A T C D H m r i j)
    (mixedOperator_trace A T C' D' H' m s i j) h

#print axioms mixedOperator_trace
#print axioms compare_mixedOperators

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
