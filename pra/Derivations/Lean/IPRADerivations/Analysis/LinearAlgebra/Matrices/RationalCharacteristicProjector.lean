import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommonCharacteristic

/-! # One polynomial test for a characteristic polynomial

Check the scaled projector identity on the companion matrix and
the desired trace on one representative. Both conclusions then
hold on any matrix with the same first m power traces. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 19700

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalCharacteristicVariation (coefficients common_characteristic)
open RationalCyclicAction (sameTraces)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {A B m d y c t : PTm n}

def projectorTest (F : PTm 2) (A m d y c t : PTm n) :=
  let C := hornerCompanion coefficients m (pairT A m)
  le d m ⋏ scaledProjector c (scalarHorner F C m d y (succ d)) m ⋏
    matTrace (scalarHorner F A m d y (succ d)) m ≐ t

ipra_subst projectorTest [subst_scaledProjector,subst_scalarHorner,subst_hornerCompanion,subst_matTrace]

theorem projectorTest.apply (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] projectorTest F A m d y c t) (e : Γ ⊢[PRAAx] sameTraces A B m) :
    let P := scalarHorner F B m d y (succ d)
    Γ ⊢[PRAAx] scaledProjector c P m ⋏ matTrace P m ≐ t := by
  ipra_obtain ⟨hd,sq,tr⟩ := h
  exact .andI (scaledProjector.of_companion hm (common_characteristic e) sq)
    ((trace_scalarHorner_of_sameTraces F y e hd).eqSymm.eqTrans tr)

#print axioms projectorTest.apply

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
