import IPRADerivations.Algebra.DividedPowers.CurveHistory

/-! # Ordinary Taylor equations for the translated curve

Multiplication by i+1 records the derivative. The products of power
series are ordinary Cauchy products. The data need only satisfy the
equations through the specified cutoff, with no invertibility assumptions. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def taylorY (q F R S a H i : PTm n) :=
  let c := inst2 constantBody i (constantData q F (coeffUnit q F R S))
  let sq := cauchy readX readX q F R S H H i
  coeffAdd q F (coeffAdd q F c (coeffScale q F (succ two) sq))
    (coeffScale q F (pred q) (coeffMul q F R S a (inst2 readY i H)))
omit [Coefficients] in
ipra_subst taylorY [subst_coeffAdd,subst_coeffScale,subst_coeffMul,subst_inst2,
  subst_constantData,subst_coeffUnit,subst_cauchy]

def taylorT (q F R S H i : PTm n) :=
  coeffScale q F (pred q) (cauchy readT readV q F R S H H i)
omit [Coefficients] in
ipra_subst taylorT [subst_coeffScale,subst_cauchy]

def taylorStep (q F R S a b H i : PTm n) :=
  let scale := coeffScale q F (succ i)
  (scale (inst2 readX (succ i) H) ≐ nextX q F R S a H i) ⋏
  (scale (inst2 readY (succ i) H) ≐ taylorY q F R S a H i) ⋏
  (scale (inst2 readV (succ i) H) ≐ nextV q F b H i) ⋏
  (scale (inst2 readT (succ i) H) ≐ taylorT q F R S H i)
omit [Coefficients] in
ipra_subst taylorStep [subst_coeffScale,subst_inst2,subst_nextX,subst_taylorY,subst_nextV,subst_taylorT]

def taylorEquations (q F R S a b N H : PTm n) :=
  (entry H zero ≐ curveInitial q F R S) ⋏
    Fm.all (lt (var 0) (Syn.shift N) ⟶ taylorStep (Syn.shift q) (Syn.shift F)
      (Syn.shift R) (Syn.shift S) (Syn.shift a) (Syn.shift b) (Syn.shift H) (var 0))
omit [Coefficients] in
ipra_subst taylorEquations [subst_entry,subst_curveInitial,subst_taylorStep,Syn.subst_shift,Syn.shift_subst]

theorem taylor_equations_at {q F R S a b N H i : PTm n}
    (eqs : Γ ⊢[PRAAx] taylorEquations q F R S a b N H) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] taylorStep q F R S a b H i := by
  have steps := eqs.andE₂
  ipra_elim steps at i with [hi] using [subst_taylorStep]

#print axioms taylor_equations_at

end LeanProofs.IPRA.Algebra.DividedPowers
