import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernel

/-! In the row through the real half-period, the two factors of
the sigma kernel differ by one period and a reflection. The resulting
two square identities avoid any assumption of nonvanishing at z. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfSquare

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameRingLaws (oneF negativeF negativeData)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaHalfTwisted (halfPoint)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel kernel_name square square_name right_zero left_zero skew)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriod (sigma_period)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier multiplier_name)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open TerminalVacuumJacobiSigmaHalfMultiplier (mu mu_name move fixed_sign)
open TerminalVacuumJacobiSigmaOdd (sigma_odd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

theorem split (B d H : PTm n) (a b x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hx : Γ ⊢[PRAAx] ZT.eq (halfPoint B+a) x)
    (hy : Γ ⊢[PRAAx] ZT.eq (halfPoint B-a) (-y)) :
    Γ ⊢[PRAAx] crossEquivalent kernelF (negativeF kernelF) (kernel B d H (halfPoint B) o a b)
      (negativeData (multiplyData sigmaF sigmaF (sigma B d H x b) (sigma B d H y b))) := by
  have plus := sigma_congr B d H (halfPoint B+a) (o+b) x b hB hd hx (by ipra_lc)
  have minus := cross_trans _ _ _ _ _ _ (sigma_congr B d H (halfPoint B-a) (o-b) (-y) (-b) hB hd hy (by ipra_lc))
    (sigma_odd B d H y b hB hd)
  ipra_name_ring with [plus,minus,sigma_name B d H y b hB hd] using [kernelF,kernel]

theorem shift_row (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent kernelF (negativeF (multiplyF multiplierF kernelF))
      (kernel B d H (halfPoint B) o (a+halfPoint B) b)
      (negativeData (multiplyData multiplierF kernelF (mu B d a b) (square B d H a b))) := by
  let x := halfPoint B+(a+halfPoint B)
  have pair := split B d H (a+halfPoint B) b x a hB hd (by ipra_lc [x]) (by ipra_lc)
  have period := move B d H a b x hB hd (by ipra_lc [x,displace,halfPoint])
  refine cross_trans _ _ _ _ _ _ pair ?_
  ipra_name_ring with [period,mu_name B d a b hB hd,sigma_name B d H a b hB hd] using [kernelF,square]

theorem shift_square (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent kernelF (negativeF (multiplyF multiplierF kernelF))
      (square B d H (a+halfPoint B) b)
      (negativeData (multiplyData multiplierF kernelF (mu B d (a-halfPoint B) b)
        (kernel B d H (halfPoint B) o a b))) := by
  let x := a+halfPoint B
  let y := a-halfPoint B
  have pair := split B d H a b x y hB hd (by ipra_lc [x]) (by ipra_lc [y])
  have period := move B d H y b x hB hd (by ipra_lc [x,y,displace,halfPoint])
  ipra_name_ring with [pair,period,mu_name B d y b hB hd,sigma_name B d H x b hB hd,
    sigma_name B d H y b hB hd,kernel_name B d H (halfPoint B) o a b hB hd]
    using [square,kernelF,x,y]

#print axioms split
#print axioms shift_row
#print axioms shift_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfSquare
