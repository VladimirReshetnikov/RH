import IPRADerivations.Algebra.FiniteSeries.CharacterOrthogonality
import IPRADerivations.Algebra.FiniteSeries.CharacterPartners

/-! # Pointwise tests for a pair of character tables -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The difference 1 - A is invertible. -/
def separatedFromOne (p F R S A : PTm n) :=
  Fm.ex (var 0 ≐ coeffAdd (Syn.shift p) (Syn.shift F)
    (coeffUnit (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S))
    (coeffMul (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A) (var 0)))
omit [Coefficients] in
ipra_subst separatedFromOne [subst_coeffAdd,subst_coeffUnit,subst_coeffMul,Syn.subst_shift,Syn.shift_subst]

def separatedRoot (p F R S A m : PTm n) :=
  (coeffPower p F R S A m ≐ coeffUnit p F R S) ⋏ separatedFromOne p F R S A
omit [Coefficients] in
ipra_subst separatedRoot [subst_coeffPower,subst_coeffUnit,subst_separatedFromOne]

def characterPoint (p F R S t m X Y j : PTm n) :=
  (coeffMul p F R S (entry Y j) (entry X j) ≐ coeffUnit p F R S) ⋏
  Fm.all (lt (var 0) (Syn.shift t) ⟶ neg (Syn.shift j ≐ var 0) ⟶
    separatedRoot (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (coeffMul (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (entry (Syn.shift Y) (Syn.shift j)) (entry (Syn.shift X) (var 0))) (Syn.shift m))
omit [Coefficients] in
ipra_subst characterPoint [subst_coeffMul,subst_entry,subst_coeffUnit,neg,subst_separatedRoot,
  Syn.subst_shift,Syn.shift_subst]

def characterPoints (p F R S t m X Y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶ characterPoint (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift t) (Syn.shift m) (Syn.shift X) (Syn.shift Y) (var 0))
omit [Coefficients] in
ipra_subst characterPoints [subst_characterPoint,Syn.subst_shift,Syn.shift_subst]

variable [ModularCoefficients]

theorem character_zero (p F R S t m U X Y a j v : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j t) (hv : Γ ⊢[PRAAx] lt v t)
    (other : Γ ⊢[PRAAx] separatedRoot p F R S (coeffMul p F R S (entry Y j) (entry X v)) m) :
    Γ ⊢[PRAAx] crossGram p F R S (characterTable p F R S t m U X)
      (characterTable p F R S t m U Y) (constantWeights m a) m j v ≐ coeffZero p F := by
  unfold separatedRoot separatedFromOne at other
  have period := other.andE₁
  have sep := other.andE₂
  ipra_obtain inv := sep with [hp,hF,hR,hj,hv,period] using [pw,subst_coeffPower,subst_coeffMul,
    subst_coeffUnit,subst_entry,subst_crossGram,subst_characterTable,subst_constantWeights,subst_coeffZero]
  exact character_off_diagonal _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR hj hv period inv

theorem character_dual_row (p F R S t m U X Y a j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (norm : Γ ⊢[PRAAx] coeffScale p F (m*a) (coeffPower p F R S U two) ≐ coeffUnit p F R S)
    (hj : Γ ⊢[PRAAx] lt j t) (pt : Γ ⊢[PRAAx] characterPoint p F R S t m X Y j) :
    Γ ⊢[PRAAx] dualRow p F R S t (characterTable p F R S t m U X)
      (characterTable p F R S t m U Y) (constantWeights m a) m j := by
  unfold characterPoint at pt
  have off := pt.andE₂
  refine .andI ((character_diagonal _ _ _ _ _ _ _ _ _ _ _ hp hF hR hj pt.andE₁).eqTrans norm) ?_
  ipra_enter [hv,ne] with [hp,hF,hR,hj] using [pw]
  exact character_zero _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR hj hv ((off.allOpen.wk2.impE hv).impE ne)

/-- Construct the frame from a normalization and root tests on the points.
The hypotheses do not refer to the sum over the m character powers. -/
theorem character_dual_frame (p F R S t m U X Y a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (norm : Γ ⊢[PRAAx] coeffScale p F (m*a) (coeffPower p F R S U two) ≐ coeffUnit p F R S)
    (points : Γ ⊢[PRAAx] characterPoints p F R S t m X Y) :
    Γ ⊢[PRAAx] dualFrame p F R S t (characterTable p F R S t m U X)
      (characterTable p F R S t m U Y) (constantWeights m a) m := by
  unfold dualFrame
  unfold characterPoints at points
  ipra_enter [hj] with [hp,hF,hR,norm] using [pw,subst_coeffScale,subst_coeffPower,subst_coeffUnit,
    subst_characterTable,subst_constantWeights]
  exact character_dual_row _ _ _ _ _ _ _ _ _ _ _ hp hF hR norm hj (points.allOpen.wk.impE hj)

#print axioms character_zero
#print axioms character_dual_row
#print axioms character_dual_frame

end LeanProofs.IPRA.Algebra.FiniteSeries
