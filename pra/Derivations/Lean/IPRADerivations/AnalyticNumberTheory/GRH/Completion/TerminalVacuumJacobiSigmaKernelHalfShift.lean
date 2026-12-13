import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfUnit

/-! Translating both arguments of K by any common half-period
translates their sum by a whole period and leaves the difference
unchanged. The resulting factor is the degree-one multiplier at the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfShift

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem joint (B d H : PTm n) (a b r s x y p q u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hx : Γ ⊢[PRAAx] ZT.eq x (displace B a u)) (hy : Γ ⊢[PRAAx] ZT.eq y (displace B b v))
    (hp : Γ ⊢[PRAAx] ZT.eq p (displace B r u)) (hq : Γ ⊢[PRAAx] ZT.eq q (displace B s v)) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF kernelF) kernelF
      (multiplyData multiplierF kernelF (multiplier (two*B) d (a+r) (b+s) u v) (kernel B d H a b r s))
      (kernel B d H x y p q) := by
  have plus := cross_trans _ _ _ _ _ _ (sigma_period B d H (a+r) (b+s) u v hB hd)
    (sigma_congr B d H _ _ (x+p) (y+q) hB hd
      (by ipra_lc [displace] -ZT.toZ_eq hx-ZT.toZ_eq hp) (by ipra_lc [displace] -ZT.toZ_eq hy-ZT.toZ_eq hq))
  have minus := sigma_congr B d H (a-r) (b-s) (x-p) (y-q) hB hd
    (by ipra_lc [displace] -ZT.toZ_eq hx+ZT.toZ_eq hp) (by ipra_lc [displace] -ZT.toZ_eq hy+ZT.toZ_eq hq)
  refine cross_trans _ _ _ _ _ _ ?_ (NameTactics.multiply_cross plus minus)
  ipra_name_ring with [multiplier_name (two*B) d (a+r) (b+s) u v (Common.one_le_mul _ _ Common.one_le_two hB) hd,
    sigma_name B d H (a+r) (b+s) hB hd,sigma_name B d H (a-r) (b-s) hB hd] using [kernelF,kernel]

theorem simultaneous (B d H : PTm n) (a b r s u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF multiplierF kernelF) kernelF
      (multiplyData multiplierF kernelF (multiplier (two*B) d (a+r) (b+s) u v) (kernel B d H a b r s))
      (kernel B d H (displace B a u) (displace B b v) (displace B r u) (displace B s v)) :=
  joint _ _ _ _ _ _ _ _ _ _ _ _ _ hB hd (by ipra_lc) (by ipra_lc) (by ipra_lc) (by ipra_lc)

#print axioms joint
#print axioms simultaneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelHalfShift
