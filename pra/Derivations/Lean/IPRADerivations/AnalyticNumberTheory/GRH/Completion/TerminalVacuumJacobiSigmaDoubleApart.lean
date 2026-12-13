import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDoubleHeight

/-! Finite descent of sigma apartness through doubling. The peak test controls one factor in each branch and the output height is independent of the choice. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleApart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (zeroF)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name)
open TerminalVacuumJacobiSigmaKernelColumns (columnF originColumn halfColumn origin_name half_name)
open TerminalVacuumJacobiSigmaKernelDeterminant (termF term detF det)
open TerminalVacuumJacobiSigmaKernelAddition (addition)
open TerminalVacuumJacobiSigmaKernelScalar (scale_name)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open GaussianNameArithmetic (addF addData add_fast)
open GaussianNameRingLaws (negativeF negativeData)
open TerminalVacuumJacobiSigmaZeroReciprocal (recovery recover)
open TerminalVacuumJacobiSigmaKernelDeterminant (term_name)
open TerminalVacuumJacobiSigmaDoubleFactor (cofactorF cofactor cofactor_name factor)
open TerminalVacuumJacobiSigmaPeakEither (here there either)
open TerminalVacuumJacobiSigmaPeakSection (squareCost square_apart rowCost row_apart)
open TerminalVacuumJacobiSigmaPeakColumns (originCost scale_apart)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open GaussianNamedProductApartness (original_apart height)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def recoveredCost (B d H k : PTm n) (a b : ZT n) :=
  recovery termF sigmaF cofactorF (term B d H (a+a) (b+b) a b)
    (sigma B d H a b) (cofactor B d H a b) (height (squareCost k) (originCost B d H a b))

def cost (B d H k : PTm n) (a b : ZT n) :=
  height (here B d H a b) (recoveredCost B d H k a b)

theorem recover_here (B d H k : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (a+a) (b+b)))
    (ht : Γ ⊢[PRAAx] apart sigmaF (there B d H a b) (sigma B d H (a+halfPoint B) b)) :
    Γ ⊢[PRAAx] apart sigmaF (recoveredCost B d H k a b) (sigma B d H a b) := by
  have x := scale_name B d H hB hd
  have y := kernel_name B d H (halfPoint B) (ZT.ofNat zero) a b hB hd
  have hc := original_apart _ _ _ _ _ _ x y (scale_apart B d H hB hd)
    (row_apart B d H _ a b hB hd ht)
  have ha := original_apart _ _ _ _ _ _ (square_name B d H (a+a) (b+b) hB hd)
    (origin_name B d H a b hB hd) (square_apart B d H _ _ _ hB hd h) hc
  exact recover _ _ _ _ _ _ _ (term_name B d H (a+a) (b+b) a b hB hd)
    (sigma_name B d H a b hB hd) (cofactor_name B d H a b hB hd) (factor B d H a b hB hd) ha

theorem descend (B d H k : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (a+a) (b+b))) :
    Γ ⊢[PRAAx] apart sigmaF (cost B d H k a b) (sigma B d H a b) :=
  TerminalVacuumJacobiSigmaDoubleHeight.merge sigmaF _ _ _ (sigma_name B d H a b hB hd)
    (.orE (either B d H a b hB hd) (.orI₁ Prf.hyp0)
      (.orI₂ (recover_here B d H k a b hB.wk hd.wk h.wk Prf.hyp0)))

#print axioms recover_here
#print axioms descend

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleApart
