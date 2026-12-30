import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotatedTraceExponent

/-! # The quadratic argument as a matrix pairing

Combine the coordinate index first, in the product P* U. Only the
A by B rectangle is needed to compute the coefficients in z.
The rotation then acts by right multiplication on U. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadProjectionPairing (pairing)
open SpreadMatrixTrace (tr cyclic trace_eq assoc)
open GaussianMinorProjection (count count_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianExponentialPolynomialSum (exponent)
open GaussianRationalHorner (evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cross (P U C A B : PTm n) := rightMap (adjoint P C B) U B C A
ipra_subst cross

theorem trace_pairing (X P U C A B : PTm n) :
    Γ ⊢[PRAAx] tr (rightMap X (cross P U C A B) A B A) A ≐
      pairing P (rightMap U X C A B) C B :=
  (cyclic X (cross P U C A B) A B).eqTrans (trace_eq (assoc (adjoint P C B) U X B C A B))

def samples (P U C A B : PTm 1) := cross P U (count C) (count A) (count B)

theorem samples_at (P U C A B : PTm 1) (j i x : PTm n) :
    let y := pairT j (pairT i x)
    Γ ⊢[PRAAx] inst1 (samples P U C A B) y ≐
      cross (inst1 P y) (inst1 U y) (inst1 C x) (inst1 A x) (inst1 B x) := by
  intro y
  have read : inst1 (samples P U C A B) y =
      cross (inst1 P y) (inst1 U y) (inst1 (count C) y) (inst1 (count A) y) (inst1 (count B) y) := by
    simp only [inst1,samples,subst_cross]
  rw [read]
  ipra_congr_app cross [.eqRefl (inst1 P y),.eqRefl (inst1 U y),
    count_at C j i x,count_at A j i x,count_at B j i x] using [y,GaussianMinorProjection.datum]

def quadratic (X P U C A B : PTm 1) := traceCoefficients X (samples P U C A B) A B

theorem pairing_exponent (X P U C A B : PTm 1) (j i x z : PTm n) :
    let y := pairT j (pairT i x)
    let r := inst1 A x
    let s := inst1 B x
    let c := inst1 C x
    Γ ⊢[PRAAx] evaluate (exponent (quadratic X P U C A B) (succ (inst1 (bound A B) x)) j i x) z ≐
      pairing (inst1 P y) (rightMap (inst1 U y) (twist (inst1 X y) r s z) c r s) c s := by
  intro y r s c
  let T := twist (inst1 X y) r s z
  refine (trace_exponent X (samples P U C A B) A B j i x z).eqTrans
    (Prf.eqTrans ?_ (trace_pairing T (inst1 P y) (inst1 U y) c r s))
  ipra_congr (tr (rightMap (var 0) (var 1) (var 2) (var 3) (var 2)) (var 2) : PTm 4)
    with [.eqRefl T,samples_at P U C A B j i x,.eqRefl r,.eqRefl s] using [T,y,c,r,s]

#print axioms trace_pairing
#print axioms samples_at
#print axioms pairing_exponent

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
