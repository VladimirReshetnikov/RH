import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReversePeriod

/-! Universal iPRA certificate for composing, reversing and
reducing the sigma multipliers, independent of the base section. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaTransportLaw

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaPeriodCocycle (cocycle)
open TerminalVacuumJacobiSigmaPeriodFactor (multiplierF multiplier undo)
open TerminalVacuumJacobiSigmaReducedPeriod (reduced reduced_equiv)
open TerminalVacuumJacobiSigmaReversePeriod (reverse_multiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def statement (N d : PTm n) (a b u v x y : ZT n) :=
  let r := displace N a u
  let s := displace N b v
  let m := multiplier N d a b u v
  let t := multiplier N d r s x y
  (le one N ⋏ le (num 5) d) ⟶
    crossEquivalent (multiplyF multiplierF multiplierF) multiplierF
      (multiplyData multiplierF multiplierF m t) (multiplier N d a b (u+x) (v+y)) ⋏
    crossEquivalent multiplierF multiplierF (multiplier N d r s (-u) (-v)) (undo N d a b u v) ⋏
    crossEquivalent multiplierF multiplierF (reduced N d a b u v) m

theorem transport (N d : PTm n) (a b u v x y : ZT n) :
    Γ ⊢[PRAAx] statement N d a b u v x y := by
  refine .impI ?_
  have h : (le one N ⋏ le (num 5) d) :: Γ ⊢[PRAAx] le one N ⋏ le (num 5) d := Prf.hyp0
  exact .andI (cocycle N d a b u v x y h.andE₁ h.andE₂)
    (.andI (reverse_multiplier N d a b u v h.andE₁ h.andE₂) (reduced_equiv N d a b u v h.andE₁ h.andE₂))

theorem transport_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (statement (var 0) (var 1) (decode (var 2)) (decode (var 3)) (decode (var 4))
      (decode (var 5)) (decode (var 6)) (decode (var 7))) :=
  closeUniv 8 (transport _ _ _ _ _ _ _ _)

#print axioms transport
#print axioms transport_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaTransportLaw
