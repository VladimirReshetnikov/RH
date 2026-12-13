import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelFiberLaw

/-! The origin fiber has a canonical multiplier with no chart choice. A point is a sigma zero exactly when its origin-column value supplies the invertible transport from the origin. -/

set_option autoImplicit false
set_option maxHeartbeats 295000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelOriginFiber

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
open TerminalVacuumJacobiSigmaKernelFiberLaw (certificate certify)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn origin_name)
open TerminalVacuumJacobiSigmaKernelScalar (scale_name scale_unit)
open TerminalVacuumJacobiSigmaKernel (right_zero)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaLatticeZero (vanishes)
open TerminalVacuumJacobiSigmaMeshZero (sigma_zero)
open TerminalVacuumJacobiSigmaPeakSquare (square_zero)
open TerminalVacuumJacobiSigmaZeroShift (square_vanishes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atOrigin (B d H : PTm n) (a b : ZT n) :=
  certificate columnF B d H (originColumn B d H a b) o o a b

theorem canonical (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] vanishes B d H a b) :
    Γ ⊢[PRAAx] atOrigin B d H a b := by
  have C := origin_name B d H a b hB hd
  have Z := square_vanishes B d H o o (sigma_zero B d H zero hB hd)
  have A := square_vanishes B d H a b hz
  refine certify columnF B d H _ o o a b hB hd (.andI C (.andI ?_ ?_))
  · unfold carries
    exact cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross C Z)
      (cross_trans _ _ _ _ _ _ (GaussianNameRingLaws.multiply_zero_right _ _ _ zero)
        (cross_symm _ _ _ _ A))
  · unfold carries
    ipra_name_ring with [kernel_name B d H (halfPoint B) o a b hB hd,
      right_zero B d H (halfPoint B) o hB hd,square_name B d H (halfPoint B) o hB hd,
      scale_name B d H hB hd,scale_unit B d H zero hB hd] using [columnF,originColumn]

theorem detect (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] atOrigin B d H a b) :
    Γ ⊢[PRAAx] vanishes B d H a b := by
  have v := from_action _ _ _ _ _ _ _ _ _ hB hd h.andE₁
  have e := cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (right_zero B d H a b hB hd)) v
  exact square_zero sigmaF _ (sigma_name B d H a b hB hd) e

def law (B d H : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶ Fm.iff (vanishes B d H a b) (atOrigin B d H a b)

theorem result (B d H : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] law B d H a b := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d) :: Γ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp0
  exact .andI (.impI (canonical B d H a b h.andE₁.wk h.andE₂.wk Prf.hyp0))
    (.impI (detect B d H a b h.andE₁.wk h.andE₂.wk Prf.hyp0))

theorem origin_fiber_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (law (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩) :=
  closeUniv 7 (result _ _ _ _ _)

#print axioms canonical
#print axioms detect
#print axioms result
#print axioms origin_fiber_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelOriginFiber
