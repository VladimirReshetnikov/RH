import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerMatrixWeight

/-! # Summing a matrix character over a list of arguments

The same two-variable term supplies the arguments in the integral
matrix sum and in the natural power sum. The matrix sum is independent
of the chosen precision. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights

open_ipra
open LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection (matSum subst_matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powersOf (F : PTm 2) : PTm 2 :=
  pw (inst2 F (var 0) (fstT (var 1))) (sndT (var 1))

def powerSum (F : PTm 2) (N z e : PTm n) :=
  ap2 (sumF (powersOf F)) N (pairT z e)
ipra_subst powerSum [subst_ap2,subst_pairT]

theorem powersOf_at (F : PTm 2) (i z e : PTm n) :
    Γ ⊢[PRAAx] inst2 (powersOf F) i (pairT z e) ≐ pw (inst2 F i z) e := by
  ipra_eval! [powersOf,subst_inst2,pw]

def params (q v T m z : PTm n) := pairT (pairT q v) (pairT (pairT T m) z)
ipra_subst params [subst_pairT]

def terms (F : PTm 2) : PTm 2 :=
  let qv := fstT (var 1)
  let tm := fstT (sndT (var 1))
  matrixWeight (fstT qv) (sndT qv) (fstT tm) (sndT tm)
    (inst2 F (var 0) (sndT (sndT (var 1))))

theorem terms_at (F : PTm 2) (i q v T m z : PTm n) :
    Γ ⊢[PRAAx] inst2 (terms F) i (params q v T m z) ≐ matrixWeight q v T m (inst2 F i z) := by
  ipra_eval! [terms,params,subst_inst2,subst_matrixWeight]

def matrixSum (F : PTm 2) (N z q v T m : PTm n) :=
  matSum (terms F) N (params q v T m z) m
ipra_subst matrixSum [subst_matSum,subst_params]

#print axioms subst_powerSum
#print axioms powersOf_at
#print axioms subst_params
#print axioms terms_at
#print axioms subst_matrixSum

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights
