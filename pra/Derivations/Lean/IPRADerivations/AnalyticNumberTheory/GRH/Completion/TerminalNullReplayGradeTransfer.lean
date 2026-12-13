import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedCoupling

/-! A larger grade and a scalar multiple modulo the residue prime
preserve the divisibility needed for a graded coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

theorem transfer_grade (p W D I g z a y c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D)
    (hg : Γ ⊢[PRAAx] le g a) (eq : Γ ⊢[PRAAx] rem y p ≐ rem (c * z) p)
    (h : Γ ⊢[PRAAx] gradedEquations p W D I g z) :
    Γ ⊢[PRAAx] gradedEquations p W D I a y := by
  refine .andI (graded_shift W D I a hI) (graded_scalar p W I a y hp ?_)
  ipra_cases (lt_or_le g (W*I)) as [low,high] with [hp,hg,eq,h]
  · have dz := h.andE₂
    ipra_rw [graded_factor_low W I g low,Common.pw_one] at dz
    refine .orI₁ (eq.eqTrans (dvd_of_eq' (Common.pos_of_two_le hp.andE₁)
      (w := c * gradedScalar p W I g z) ?_))
    exact (congrMul (.eqRefl _) dz).eqTrans (by ipra_ring)
  · exact .orI₂ (le_trans high hg)

#print axioms transfer_grade

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
