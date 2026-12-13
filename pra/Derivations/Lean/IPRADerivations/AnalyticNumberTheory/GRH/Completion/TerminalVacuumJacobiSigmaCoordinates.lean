import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiReferenceCharacteristic
import IPRADerivations.Core.AlgebraTactics

/-! Shift the native degree-one section back by the real half-period.
Removing the Hermitian weight leaves a phase exp(-π i b/(2N)) at
the original coordinate (a+βb)/N. On a lattice translation this
phase changes the half-period characteristic into the sigma sign. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaCoordinates

open_ipra
open TerminalVacuumJacobiLatticeLaw (displace characteristic multiplierIndex)
open TerminalVacuumJacobiReferenceCharacteristic (sigmaExponent)
open TerminalVacuumJacobiSummand (phaseOrder)
open TerminalVacuumPeriodPhase (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def halfAddress (B : PTm n) (a : ZT n) := a+ZT.ofNat B

def gaugeIndex (N : PTm n) (b : ZT n) := -(ZT.ofNat (num 4*N)*b)

def sigmaIndex (N : PTm n) (a b u v : ZT n) :=
  ZT.ofNat (num 8*N)*(ZT.ofNat N*sigmaExponent u v-pairing a b u v)

ipra_subst halfAddress [ZT.subst_add,ZT.subst_ofNat]
ipra_subst gaugeIndex [ZT.subst_neg,ZT.subst_mul,ZT.subst_ofNat]
ipra_subst pairing [ZT.subst_mul,ZT.subst_sub]
ipra_subst sigmaExponent [ZT.subst_add,ZT.subst_mul]
ipra_subst sigmaIndex [ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat]

/-- Translating in the lattice commutes with the real half-period
move at the exact rational denominator. -/
theorem half_address_shift (B : PTm n) (a u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (halfAddress B (displace (two*B) a u))
      (displace (two*B) (halfAddress B a) u) := by
  ipra_lc [halfAddress,displace]

/-- The correction from the shifted Jacobi phase to the original
odd sigma phase is the displayed whole-turn quotient −v. -/
theorem sigma_turn (B : PTm n) (a b u v : ZT n) :
    let N := two*B
    Γ ⊢[PRAAx] ZT.eq
      ((gaugeIndex N (displace N b v)+multiplierIndex N (halfAddress B a) b u v) -
        (sigmaIndex N a b u v+gaugeIndex N b))
      (ZT.ofNat (phaseOrder N)*(-v)) := by
  intro N
  ipra_lc [N,halfAddress,displace,gaugeIndex,sigmaIndex,sigmaExponent,multiplierIndex,characteristic,phaseOrder,pairing]

#print axioms half_address_shift
#print axioms sigma_turn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaCoordinates
