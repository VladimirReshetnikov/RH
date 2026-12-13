import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaKernelPeriod

/-! Universal balanced-product and square transformation laws, together
with the two normalizations and the alternating relation. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelLaw

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (zeroF negativeF negativeData)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaKernel (kernelF kernel square skew diagonal right_zero left_zero)
open TerminalVacuumJacobiSigmaKernelPeriod (first second square_period)
open TerminalVacuumJacobiSigmaPolarMultiplier (doubleF double)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "Z0" => ZT.ofNat zero

def transform (m x y : PTm n) :=
  crossEquivalent (multiplyF doubleF kernelF) kernelF (multiplyData doubleF kernelF m x) y

def statement (B d H : PTm n) (a b r s u v : ZT n) :=
  let N := two*B
  let k := kernel B d H
  let sq := square B d H
  let m := double N d
  (le one B ⋏ le (num 5) d) ⟶
    transform (m a b u v) (k a b r s) (k (displace N a u) (displace N b v) r s) ⋏
    transform (m r s u v) (k a b r s) (k a b (displace N r u) (displace N s v)) ⋏
    transform (m a b u v) (sq a b) (sq (displace N a u) (displace N b v)) ⋏
    crossEquivalent kernelF (negativeF kernelF) (k r s a b) (negativeData (k a b r s)) ⋏
    crossEquivalent kernelF zeroF (k a b a b) zero ⋏
    crossEquivalent kernelF kernelF (k a b Z0 Z0) (sq a b) ⋏
    crossEquivalent kernelF (negativeF kernelF) (k Z0 Z0 a b) (negativeData (sq a b))

theorem kernel_law (B d H : PTm n) (a b r s u v : ZT n) :
    Γ ⊢[PRAAx] statement B d H a b r s u v := by
  refine .impI ?_
  have h : (le one B ⋏ le (num 5) d) :: Γ ⊢[PRAAx] le one B ⋏ le (num 5) d := Prf.hyp0
  exact .andI (first _ _ _ _ _ _ _ _ _ h.andE₁ h.andE₂)
    (.andI (second _ _ _ _ _ _ _ _ _ h.andE₁ h.andE₂)
      (.andI (square_period _ _ _ _ _ _ _ h.andE₁ h.andE₂)
        (.andI (skew _ _ _ _ _ _ _ h.andE₁ h.andE₂)
          (.andI (diagonal _ _ _ _ _ _ h.andE₁ h.andE₂)
            (.andI (right_zero _ _ _ _ _ h.andE₁ h.andE₂) (left_zero _ _ _ _ _ h.andE₁ h.andE₂))))))

theorem kernel_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (statement (var 0) (var 1) (var 2) (decode (var 3)) (decode (var 4)) (decode (var 5))
      (decode (var 6)) (decode (var 7)) (decode (var 8))) :=
  closeUniv 9 (kernel_law _ _ _ _ _ _ _ _ _)

#print axioms kernel_law
#print axioms kernel_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaKernelLaw
