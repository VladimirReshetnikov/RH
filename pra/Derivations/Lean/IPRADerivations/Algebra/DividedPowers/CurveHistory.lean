import IPRADerivations.Algebra.DividedPowers.CurveRows
import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution
import IPRADerivations.Foundations.SequenceHistory

/-! # Compute the translated coordinates and theta derivatives together

Use the differential equations X' = 2Y + aX, Y' = 1 + 3X² − aY,
V' = b + X and T' = −TV. Here V is the derivative of the negative
logarithm of T and b is the initial value of its derivative.
Natural scaling by q−1 implements a minus sign modulo q.

In divided powers differentiation shifts by one and products use
binomial convolution. The update works through multiples of q
without an inverse of the differentiation index. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceHistory (history subst_history history_prefix history_initial history_next)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def curveInitial (q F R S : PTm n) :=
  let z := coeffZero q F
  curveRow z z z (coeffUnit q F R S)
omit [Coefficients] in
ipra_subst curveInitial [subst_curveRow,subst_coeffZero,subst_coeffUnit]

def nextX (q F R S a H i : PTm n) :=
  coeffAdd q F (coeffScale q F two (inst2 readY i H))
    (coeffMul q F R S a (inst2 readX i H))
omit [Coefficients] in
ipra_subst nextX [subst_coeffAdd,subst_coeffScale,subst_coeffMul,subst_inst2]

def nextY (q F R S a H i : PTm n) :=
  let c := inst2 constantBody i (constantData q F (coeffUnit q F R S))
  let sq := binomialConvolution readX readX q F R S H H i
  coeffAdd q F (coeffAdd q F c (coeffScale q F (succ two) sq))
    (coeffScale q F (pred q) (coeffMul q F R S a (inst2 readY i H)))
omit [Coefficients] in
ipra_subst nextY [subst_coeffAdd,subst_coeffScale,subst_coeffMul,subst_inst2,
  subst_constantData,subst_coeffUnit,subst_binomialConvolution]

def nextV (q F b H i : PTm n) :=
  coeffAdd q F (inst2 constantBody i (constantData q F b)) (inst2 readX i H)
omit [Coefficients] in
ipra_subst nextV [subst_coeffAdd,subst_constantData,subst_inst2]

def nextT (q F R S H i : PTm n) :=
  coeffScale q F (pred q) (binomialConvolution readT readV q F R S H H i)
omit [Coefficients] in
ipra_subst nextT [subst_coeffScale,subst_binomialConvolution]

def curveUpdate (q F R S a b H i : PTm n) :=
  curveRow (nextX q F R S a H i) (nextY q F R S a H i)
    (nextV q F b H i) (nextT q F R S H i)
omit [Coefficients] in
ipra_subst curveUpdate [subst_curveRow,subst_nextX,subst_nextY,subst_nextV,subst_nextT]

def curveStart : PTm 1 :=
  let a := fstT (fstT (var 0))
  let b := sndT (fstT (var 0))
  curveInitial (fstT a) (sndT a) (fstT b) (sndT b)

def curveStep : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  curveUpdate (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 1) (var 0)

def curveHistory (q F R S a b N : PTm n) :=
  history curveStart curveStep N (productData q F R S a b)
omit [Coefficients] in
ipra_subst curveHistory [subst_history,subst_productData]

theorem curve_start_at (q F R S a b : PTm n) :
    Γ ⊢[PRAAx] inst1 curveStart (productData q F R S a b) ≐ curveInitial q F R S := by
  ipra_eval [inst1,curveStart,productData,subst_curveInitial]

theorem curve_step_at (q F R S a b H i : PTm n) :
    Γ ⊢[PRAAx] inst3 curveStep i H (productData q F R S a b) ≐ curveUpdate q F R S a b H i := by
  ipra_eval [curveStep,productData,subst_curveUpdate]

theorem curve_history_zero (q F R S a b N : PTm n) :
    Γ ⊢[PRAAx] entry (curveHistory q F R S a b N) zero ≐ curveInitial q F R S :=
  (history_initial _ _ _ _).eqTrans (curve_start_at _ _ _ _ _ _)

theorem curve_history_step (q F R S a b N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (curveHistory q F R S a b N) (succ i) ≐
      curveUpdate q F R S a b (curveHistory q F R S a b i) i :=
  (history_next _ _ _ _ _ hi).eqTrans (curve_step_at _ _ _ _ _ _ _ _)

#print axioms curve_start_at
#print axioms curve_step_at
#print axioms curve_history_zero
#print axioms curve_history_step

end LeanProofs.IPRA.Algebra.DividedPowers
