import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelColumns

/-! The normalized interpolation columns admit complementary reciprocal charts on the entire signed mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakColumns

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
open GaussianBoundedInverseApartness (height anchor_apart)
open GaussianNameBounds (U U_positive)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn)
open TerminalVacuumJacobiSigmaKernelScalar (scaleF scale scale_name scale_unit)
open TerminalVacuumJacobiSigmaPeakSection (squareCost rowCost cover)
open private small from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaLatticeApart

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def scaleCost (B d H : PTm n) :=
  let y := square B d H (halfPoint B) o
  height scaleF kernelF (scale B d H) y (U kernelF y)

theorem scale_apart (B d H : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] apart scaleF (scaleCost B d H) (scale B d H) := by
  have hy := square_name B d H (halfPoint B) o hB hd
  exact anchor_apart _ _ _ _ _ (U_positive _ _) (scale_name B d H hB hd) hy (small _ _ hy)
    (scale_unit B d H _ hB hd)

def originCost (B d H : PTm n) (a b : ZT n) :=
  GaussianNamedProductApartness.height (scaleCost B d H) (rowCost B d H (there B d H a b) a b)
def halfCost (B d H : PTm n) (a b : ZT n) :=
  GaussianNamedProductApartness.height (scaleCost B d H) (squareCost (here B d H a b))

def alternatives (B d H : PTm n) (a b : ZT n) :=
  apart columnF (originCost B d H a b) (originColumn B d H a b) ⋎
  apart columnF (halfCost B d H a b) (halfColumn B d H a b)

theorem columns (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] alternatives B d H a b := by
  have hs := scale_name B d H hB hd
  have ha := scale_apart B d H hB hd
  have hx := square_name B d H a b hB hd
  have hy := kernel_name B d H (halfPoint B) o a b hB hd
  exact .orE (cover B d H a b hB hd)
    (.orI₂ (original_apart _ _ _ _ _ _ hs.wk hx.wk ha.wk Prf.hyp0))
    (.orI₁ (original_apart _ _ _ _ _ _ hs.wk hy.wk ha.wk Prf.hyp0))

#print axioms scale_apart
#print axioms columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakColumns
