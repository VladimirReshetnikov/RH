import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakDivision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakEither
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelHalfSquare

/-! At every point one of the two degree-two sections has a certified finite reciprocal height. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakSection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart nameF nameData name_fast product_one)
open GaussianNameRingLaws (oneF zeroF)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open GaussianNamedProductApartness (original_apart)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel square square_name kernel_name)
open TerminalVacuumJacobiSigmaPeakEither (here there either)
open TerminalVacuumJacobiSigmaHalfMultiplier (mu mu_name)
open TerminalVacuumJacobiSigmaKernelHalfSquare (shift_square)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def squareCost (h : PTm n) := GaussianNamedProductApartness.height h h
def rowCost (B d H k : PTm n) (a b : ZT n) :=
  TerminalVacuumJacobiSigmaPeakDivision.cost kernelF multiplierF kernelF
    (square B d H (a+halfPoint B) b) (mu B d (a-halfPoint B) b)
    (kernel B d H (halfPoint B) o a b) (squareCost k)

theorem square_apart (B d H k : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H a b)) :
    Γ ⊢[PRAAx] apart kernelF (squareCost k) (square B d H a b) :=
  original_apart _ _ _ _ _ _ (sigma_name B d H a b hB hd) (sigma_name B d H a b hB hd) h h

theorem row_apart (B d H k : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (a+halfPoint B) b)) :
    Γ ⊢[PRAAx] apart kernelF (rowCost B d H k a b) (kernel B d H (halfPoint B) o a b) :=
  TerminalVacuumJacobiSigmaPeakDivision.extract kernelF multiplierF kernelF _ _ _ (squareCost k)
    (square_name B d H (a+halfPoint B) b hB hd) (mu_name B d (a-halfPoint B) b hB hd)
    (kernel_name B d H (halfPoint B) o a b hB hd) (shift_square B d H a b hB hd)
    (square_apart B d H k (a+halfPoint B) b hB hd h)

def alternatives (B d H : PTm n) (a b : ZT n) :=
  apart kernelF (squareCost (here B d H a b)) (square B d H a b) ⋎
  apart kernelF (rowCost B d H (there B d H a b) a b) (kernel B d H (halfPoint B) o a b)

theorem cover (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] alternatives B d H a b :=
  .orE (either B d H a b hB hd)
    (.orI₁ (square_apart B d H (here B d H a b) a b hB.wk hd.wk Prf.hyp0))
    (.orI₂ (row_apart B d H (there B d H a b) a b hB.wk hd.wk Prf.hyp0))

#print axioms square_apart
#print axioms row_apart
#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakSection
