import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityBudget

/-! For any requested dyadic precision a common linear cutoff gives a full skew sum with controlled error against the product of the original Jacobi windows. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul)
open TerminalVacuumJacobiWindow (window)
open TerminalVacuumJacobiSigmaParityRadius (margin width)
open TerminalVacuumJacobiSigmaParityBudget (cutoff extent dimensions budget)
open TerminalVacuumJacobiSigmaParityCut (skew)
open TerminalVacuumJacobiSigmaParityError (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem accuracy (p q N c e T m : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hT : Γ ⊢[PRAAx] le (num 20) T) (late : Γ ⊢[PRAAx] le (T*T) q)
    (fit : Γ ⊢[PRAAx] lt (margin N b s) T) (hm : Γ ⊢[PRAAx] le m T) :
    Γ ⊢[PRAAx] le (width N (cutoff T) b s) (extent T) ⋏
      distanceBounded (qmul (window p q N c e (extent T) a b) (window p q N c e (extent T) r s))
        (skew p q N c e (cutoff T) (extent T) a b r s) one (unit m) := by
  have size := dimensions N T b s fit
  have h1 := le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 20)) hT
  have err := TerminalVacuumJacobiSigmaParityError.product p q N c e T _ (extent T) a b r s
    hN he scale h1 late size.andE₁
  exact .andI size.andE₂ (distance_radius_mono _ _ _ _ _ _ (unit_positive _)
    (unit_positive _) (budget T m hT hm) err)

def stage (N m : PTm n) (b s : ZT n) := num 20+margin N b s+m
def statement (p N c e m : PTm n) (a b r s : ZT n) :=
  let T := stage N m b s
  let q := T*T
  let H := extent T
  let L := cutoff T
  (le one N ⋏ le one e ⋏ le e c) ⟶ le (width N L b s) H ⋏
    distanceBounded (qmul (window p q N c e H a b) (window p q N c e H r s))
      (skew p q N c e L H a b r s) one (unit m)

theorem result (p N c e m : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] statement p N c e m a b r s := by
  let T := stage N m b s
  have big : Γ ⊢[PRAAx] le (num 20) T :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have fit : Γ ⊢[PRAAx] lt (margin N b s) T := by unfold T stage; ipra_le!
  have paid : Γ ⊢[PRAAx] le m T := le_add_left _ _
  refine .impI ?_
  have h : (le one N ⋏ le one e ⋏ le e c) :: Γ ⊢[PRAAx] le one N ⋏ le one e ⋏ le e c := Prf.hyp0
  exact accuracy p (T*T) N c e T m a b r s h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ big.wk
    (le_refl _) fit.wk paid.wk

theorem result_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 13
    (statement (var 0) (var 1) (var 2) (var 3) (var 4)
      ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩ ⟨var 11,var 12⟩) :=
  closeUniv 13 (result _ _ _ _ _ _ _ _ _)

#print axioms accuracy
#print axioms result
#print axioms result_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPrecision
