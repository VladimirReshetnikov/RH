import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPolarMultiplier
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeriod

/-! Transport of K(z,w) in its first argument by the square
of the sigma multiplier, without dividing by either value. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel square kernel_name skew)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open TerminalVacuumJacobiSigmaPeriod (sigma_period)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier multiplier_name)
open TerminalVacuumJacobiSigmaPolarMultiplier (doubleF double balanced)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem double_name (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN doubleF (double N d a b u v) :=
  multiply_fast _ _ _ _ (multiplier_name _ _ _ _ _ _ hN hd) (multiplier_name _ _ _ _ _ _ hN hd)

theorem first (B d H : PTm n) (a b r s u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF doubleF kernelF) kernelF
      (multiplyData doubleF kernelF (double N d a b u v) (kernel B d H a b r s))
      (kernel B d H (displace N a u) (displace N b v) r s) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have plus := cross_trans _ _ _ _ _ _ (sigma_period B d H (a+r) (b+s) u v hB hd)
    (sigma_congr B d H _ _ (displace N a u+r) (displace N b v+s) hB hd
      (by ipra_lc [N,displace]) (by ipra_lc [N,displace]))
  have minus := cross_trans _ _ _ _ _ _ (sigma_period B d H (a-r) (b-s) u v hB hd)
    (sigma_congr B d H _ _ (displace N a u-r) (displace N b v-s) hB hd
      (by ipra_lc [N,displace]) (by ipra_lc [N,displace]))
  refine cross_trans _ _ _ _ _ _ ?_ (NameTactics.multiply_cross plus minus)
  ipra_name_ring with [balanced N d a b r s u v hN hd,multiplier_name N d (a+r) (b+s) u v hN hd,
    multiplier_name N d (a-r) (b-s) u v hN hd,multiplier_name N d a b u v hN hd,
    sigma_name B d H (a+r) (b+s) hB hd,sigma_name B d H (a-r) (b-s) hB hd]
    using [doubleF,double,kernelF,kernel,N]

theorem second (B d H : PTm n) (a b r s u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF doubleF kernelF) kernelF
      (multiplyData doubleF kernelF (double N d r s u v) (kernel B d H a b r s))
      (kernel B d H a b (displace N r u) (displace N s v)) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have transport := first B d H r s a b u v hB hd
  dsimp only at transport
  ipra_name_ring with [transport,double_name N d r s u v hN hd,
    skew B d H r s a b hB hd,skew B d H (displace N r u) (displace N s v) a b hB hd,
    kernel_name B d H r s a b hB hd,kernel_name B d H (displace N r u) (displace N s v) a b hB hd]
    using [N]

theorem square_period (B d H : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF doubleF kernelF) kernelF
      (multiplyData doubleF kernelF (double N d a b u v) (square B d H a b))
      (square B d H (displace N a u) (displace N b v)) := by
  intro N
  have step := sigma_period B d H a b u v hB hd
  refine cross_trans _ _ _ _ _ _ ?_ (NameTactics.multiply_cross step step)
  ipra_name_ring with [sigma_name B d H a b hB hd,
    multiplier_name N d a b u v (Common.one_le_mul _ _ Common.one_le_two hB) hd]
    using [doubleF,double,kernelF,square,N]

#print axioms double_name
#print axioms first
#print axioms second
#print axioms square_period

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelPeriod
