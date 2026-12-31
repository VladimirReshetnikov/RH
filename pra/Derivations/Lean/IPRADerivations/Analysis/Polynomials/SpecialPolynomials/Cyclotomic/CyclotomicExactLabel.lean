import IPRADerivations.Core.Descent
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPointQuotient

/-! # Exact class indices as labels for first covers

Input zero supplies the row index. Input one instantiates all the
parameters in the original one-variable table. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 59000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open RationalDoubleCoset (TransportLevel)

def exactLabel (F : TransportLevel) (Y L mask : PTm 2) (N E a C P U D b K c w x : PTm 1) : PTm 2 :=
  let s := fun t : PTm 1 => inst1 t (var 1 : PTm 2)
  exactIndex F Y L mask (s N) (s E) (s a) (s C) (s P) (s U) (s D) (s b) (s K) (s c) (s w) (s x) (var 0)

theorem exactLabel_at (F : TransportLevel) (Y L mask : PTm 2) (N E a C P U D b K c w x i : PTm 1) :
    inst2 (exactLabel F Y L mask N E a C P U D b K c w x) i (var 0) =
      exactIndex F Y L mask N E a C P U D b K c w x i := by
  change Syn.subst ![i,var 0] (exactLabel F Y L mask N E a C P U D b K c w x) = _
  simp only [exactLabel,subst_exactIndex,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

#print axioms exactLabel_at

end LeanProofs.IPRA.Analysis.CyclotomicFrame
