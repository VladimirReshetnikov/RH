import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.JetDilationEvaluation

/-! # Iterate the factor in a rescaling identity

Keep only the factor before dilation. At step i raise the
original witness to m^i and rescale the previous witness by z.
All products and powers are truncated at the same length. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def initialFactor : PTm 1 :=
  let a := fstT (fstT (var 0))
  let b := sndT (fstT (var 0))
  jetUnit (fstT a) (sndT a) (fstT b) (sndT b) (fstT (sndT (var 0)))

private def nextFactor : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let N := fstT (sndT (var 2))
  let c := sndT (sndT (var 2))
  let power := jetPower (fstT a) (sndT a) (fstT b) (sndT b) N (sndT c)
    (pw (sndT (fstT c)) (var 0))
  let update := jetRescale (fstT a) (sndT a) (fstT b) (sndT b) N (fstT (fstT c)) (var 1)
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) N power update

def factorIteration (q F R S N z m W i : PTm n) :=
  ap2 (rec2 initialFactor nextFactor) i (productData q F R S N (pairT (pairT z m) W))
omit [Coefficients] in
ipra_subst factorIteration [subst_ap2,subst_productData]

theorem factor_iteration_zero (q F R S N z m W : PTm n) :
    Γ ⊢[PRAAx] factorIteration q F R S N z m W zero ≐ jetUnit q F R S N := by
  refine (rec2_zero initialFactor nextFactor _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 initialFactor (productData q F R S N (pairT (pairT z m) W)) ≐ _
  ipra_eval [inst1,initialFactor,productData,subst_jetUnit]

theorem factor_iteration_succ (q F R S N z m W i : PTm n) :
    Γ ⊢[PRAAx] factorIteration q F R S N z m W (succ i) ≐
      jetMul q F R S N (jetPower q F R S N W (pw m i))
        (jetRescale q F R S N z (factorIteration q F R S N z m W i)) := by
  refine (rec2_succ initialFactor nextFactor i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 nextFactor i (factorIteration q F R S N z m W i)
    (productData q F R S N (pairT (pairT z m) W)) ≐ _
  ipra_eval [nextFactor,productData,subst_jetMul,subst_jetPower,subst_jetRescale,pw]

#print axioms factor_iteration_zero
#print axioms factor_iteration_succ

end LeanProofs.IPRA.Algebra.FiniteSeries
