import IPRADerivations.Algebra.FiniteSeries.Tables

/-! # Four derivative sequences for a translated elliptic curve

At order i a row stores the derivatives of X, Y, the first derivative
V of the negative logarithm, and the theta factor T. The coefficients
are derivatives at zero, or equivalently i! times Taylor coefficients.
In particular, the entry for V has one extra derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def curveRow (X Y V T : PTm n) := pairT (pairT X Y) (pairT V T)
ipra_subst curveRow

def readX : PTm 2 := fstT (fstT (entry (var 1) (var 0)))
def readY : PTm 2 := sndT (fstT (entry (var 1) (var 0)))
def readV : PTm 2 := fstT (sndT (entry (var 1) (var 0)))
def readT : PTm 2 := sndT (sndT (entry (var 1) (var 0)))

theorem readX_at (H i : PTm n) :
    Γ ⊢[PRAAx] inst2 readX i H ≐ fstT (fstT (entry H i)) := by
  ipra_eval [readX,subst_entry]

theorem readX_row {H i X Y V T : PTm n} (h : Γ ⊢[PRAAx] entry H i ≐ curveRow X Y V T) :
    Γ ⊢[PRAAx] inst2 readX i H ≐ X :=
  (readX_at _ _).eqTrans h.fstE.fstE

theorem readY_at (H i : PTm n) :
    Γ ⊢[PRAAx] inst2 readY i H ≐ sndT (fstT (entry H i)) := by
  ipra_eval [readY,subst_entry]

theorem readY_row {H i X Y V T : PTm n} (h : Γ ⊢[PRAAx] entry H i ≐ curveRow X Y V T) :
    Γ ⊢[PRAAx] inst2 readY i H ≐ Y :=
  (readY_at _ _).eqTrans h.fstE.sndE

theorem readV_at (H i : PTm n) :
    Γ ⊢[PRAAx] inst2 readV i H ≐ fstT (sndT (entry H i)) := by
  ipra_eval [readV,subst_entry]

theorem readV_row {H i X Y V T : PTm n} (h : Γ ⊢[PRAAx] entry H i ≐ curveRow X Y V T) :
    Γ ⊢[PRAAx] inst2 readV i H ≐ V :=
  (readV_at _ _).eqTrans h.sndE.fstE

theorem readT_at (H i : PTm n) :
    Γ ⊢[PRAAx] inst2 readT i H ≐ sndT (sndT (entry H i)) := by
  ipra_eval [readT,subst_entry]

theorem readT_row {H i X Y V T : PTm n} (h : Γ ⊢[PRAAx] entry H i ≐ curveRow X Y V T) :
    Γ ⊢[PRAAx] inst2 readT i H ≐ T :=
  (readT_at _ _).eqTrans h.sndE.sndE

#print axioms readX_at
#print axioms readX_row
#print axioms readY_at
#print axioms readY_row
#print axioms readV_at
#print axioms readV_row
#print axioms readT_at
#print axioms readT_row

end LeanProofs.IPRA.Algebra.DividedPowers
