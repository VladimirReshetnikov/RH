import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelAllSlices

/-! Projective coincidence has an explicit invertible witness acting on both kernel orientations for every auxiliary signed address. Both candidate multipliers are computed before the universal quantifiers. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelFiberLaw

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (oneF multiply_associative)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaZeroAction (action charts)
open TerminalVacuumJacobiSigmaZeroRatio (ratioF ratio carries)
open TerminalVacuumJacobiSigmaPeakSection (squareCost rowCost cover)
open TerminalVacuumJacobiSigmaPeakEither (here there)
open TerminalVacuumJacobiSigmaZeroReciprocal (recovery recover)
local notation "o" => ZT.ofNat zero
open TerminalVacuumJacobiSigmaKernelCoincidence (coincident witnesses from_action)
open TerminalVacuumJacobiSigmaZeroActionUnit (invertible)
open TerminalVacuumJacobiSigmaKernelAllSlices (uniform simultaneous)
local notation "RF" => ratioF kernelF
local notation "firstRatio" => TerminalVacuumJacobiSigmaZeroAction.first
local notation "secondRatio" => TerminalVacuumJacobiSigmaZeroAction.second

variable {n : ℕ} {Γ : List (Fm PTm n)}

def certificate (f : PR 2) (B d H R : PTm n) (a b x y : ZT n) :=
  action f B d H R a b x y ⋏ invertible f B d H R a b x y ⋏ uniform f B d H R a b x y

def choices (B d H : PTm n) (a b x y : ZT n) :=
  certificate RF B d H (firstRatio B d H a b x y) a b x y ⋎
    certificate RF B d H (secondRatio B d H a b x y) a b x y

theorem certify (f : PR 2) (B d H R : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] action f B d H R a b x y) :
    Γ ⊢[PRAAx] certificate f B d H R a b x y :=
  .andI h (.andI (TerminalVacuumJacobiSigmaZeroActionUnit.unit _ _ _ _ _ _ _ _ _ hB hd h)
    (simultaneous _ _ _ _ _ _ _ _ _ hB hd h))

theorem classify (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] Fm.iff (coincident B d H a b x y) (choices B d H a b x y) := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact .orE (witnesses B d H a b x y hB.wk hd.wk Prf.hyp0)
      (.orI₁ (certify _ _ _ _ _ _ _ _ _ hB.wk.wk hd.wk.wk Prf.hyp0))
      (.orI₂ (certify _ _ _ _ _ _ _ _ _ hB.wk.wk hd.wk.wk Prf.hyp0))
  · exact .orE Prf.hyp0
      (from_action _ _ _ _ _ _ _ _ _ hB.wk.wk hd.wk.wk Prf.hyp0.andE₁)
      (from_action _ _ _ _ _ _ _ _ _ hB.wk.wk hd.wk.wk Prf.hyp0.andE₁)

def statement (B d H : PTm n) (a b x y : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶ Fm.iff (coincident B d H a b x y) (choices B d H a b x y)

theorem result (B d H : PTm n) (a b x y : ZT n) :
    Γ ⊢[PRAAx] statement B d H a b x y :=
  .impI (classify B d H a b x y Prf.hyp0.andE₁ Prf.hyp0.andE₂)

theorem classification_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (statement (var 0) (var 1) (var 2)
      ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ ⟨var 7,var 8⟩ ⟨var 9,var 10⟩) :=
  closeUniv 11 (result _ _ _ _ _ _ _)

#print axioms certify
#print axioms classify
#print axioms result
#print axioms classification_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelFiberLaw
