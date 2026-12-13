import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelHalfSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfApart

/-! For the two unnormalized sections σ² and K(t,·), a common
zero would force σ² to vanish at both real half-period translates. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelBase

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameReciprocal (apart name_fast product_one)
open GaussianNameRingLaws (zeroF)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaHalfMultiplier (mu mu_name)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel square square_name kernel_name)
open TerminalVacuumJacobiSigmaKernelHalfSquare (shift_row shift_square)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriodFactor (undo_name multiplier_unit)
open TerminalVacuumJacobiSigmaZeroSeparation (zero_ne_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def base (B d H : PTm n) (a b : ZT n) :=
  crossEquivalent kernelF zeroF (square B d H a b) zero ⋏
    crossEquivalent kernelF zeroF (kernel B d H (halfPoint B) o a b) zero

theorem next_square (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] base B d H a b) :
    Γ ⊢[PRAAx] crossEquivalent kernelF zeroF (square B d H (a+halfPoint B) b) zero := by
  refine cross_trans _ _ _ _ _ _ (shift_square B d H a b hB hd) ?_
  ipra_name_ring with [h.andE₂,mu_name B d (a-halfPoint B) b hB hd]

theorem previous_square (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] base B d H (a+halfPoint B) b) :
    Γ ⊢[PRAAx] crossEquivalent kernelF zeroF (square B d H a b) zero := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have eq := cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (shift_row B d H a b hB hd)) h.andE₂
  ipra_name_ring with [eq,square_name B d H a b hB hd,mu_name B d a b hB hd,
    undo_name _ d a b (-ZT.ofNat one) o hN hd,multiplier_unit _ d a b (-ZT.ofNat one) o hN hd] using [mu]

theorem square_nonzero (B d H k : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ha : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H a b)) :
    Γ ⊢[PRAAx] neg (crossEquivalent kernelF zeroF (square B d H a b) zero) := by
  refine .impI ?_
  let Δ := crossEquivalent kernelF zeroF (square B d H a b) zero :: Γ
  have vanish : Δ ⊢[PRAAx] crossEquivalent kernelF zeroF (square B d H a b) zero := Prf.hyp0
  have hx := sigma_name B d H a b (Γ := Δ) hB.wk hd.wk
  apply (zero_ne_one zero zero).impE
  ipra_name_ring with [vanish,hx,name_fast _ _ _ hx ha.wk,product_one _ _ _ hx ha.wk] using [kernelF,square]

#print axioms next_square
#print axioms previous_square
#print axioms square_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelBase
