import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNamedPhaseAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianSection

/-! The shifted native Jacobi series supplies actual sigma candidate
samples, with the Hermitian factor at the original unshifted point.
The phase-product relation uses the sigma sign at every lattice
translate, independently of the observation clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameReciprocal (name_fast)
open TerminalVacuumJacobiChartOverlap (jF jData tF)
open TerminalVacuumJacobiHermitianSection (inverseF inverseData factorData factorHeight factor_name factor_apart)
open TerminalVacuumJacobiLatticeLaw (displace multiplierIndex)
open TerminalVacuumJacobiNamedPhaseAdd (data mulData name multiplication modulus)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex sigmaIndex sigma_turn)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twistedF : PR 2 := multiplyF nameF jF

def twistedData (B d : PTm n) (a b : ZT n) :=
  let N := two*B
  multiplyData nameF jF (data (phaseOrder N) (gaugeIndex N b)) (jData N d (halfAddress B a) b)

def candidateF : PR 2 := multiplyF inverseF twistedF

def candidateData (B d : PTm n) (a b : ZT n) :=
  multiplyData inverseF twistedF (inverseData (two*B) d a b) (twistedData B d a b)

private theorem double_positive (B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (two*B) := Common.one_le_mul _ _ Common.one_le_two hB

theorem twisted_name (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN twistedF (twistedData B d a b) :=
  multiply_fast _ _ _ _ (name _ _ (order_positive _ (double_positive B hB)))
    (TerminalVacuumJacobiPointName.point_name _ _ _ _ (double_positive B hB) hd)

/-- The candidate is effective before rescaling the derivative at
the origin. Its sample program is the translated original Jacobi
program times the computed phase and inverse Hermitian weight. -/
theorem candidate_name (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN candidateF (candidateData B d a b) := by
  have hN := double_positive B hB
  exact multiply_fast _ _ _ _ (name_fast tF (factorHeight d a b) (factorData (two*B) d a b)
    (factor_name (two*B) d a b hN hd) (factor_apart (two*B) d a b hN hd))
    (twisted_name B d a b hB hd)

/-- The two actual products of wrapped angular names agree, including
the signed shift by the original half-period. -/
theorem sigma_phase_product (B : PTm n) (a b u v : ZT n) (hB : Γ ⊢[PRAAx] le one B) :
    let N := two*B
    let P := phaseOrder N
    let F := multiplyF nameF nameF
    Γ ⊢[PRAAx] crossEquivalent F F
      (mulData P (gaugeIndex N (displace N b v)) (multiplierIndex N (halfAddress B a) b u v))
      (mulData P (sigmaIndex N a b u v) (gaugeIndex N b)) := by
  intro N P F
  let A := gaugeIndex N (displace N b v)
  let B' := multiplierIndex N (halfAddress B a) b u v
  let C := sigmaIndex N a b u v
  let D := gaugeIndex N b
  have hP := order_positive N (double_positive B hB)
  have left := multiplication P A B' hP
  have right := multiplication P C D hP
  have eq := modulus P (A+B') (C+D) (-v) hP (sigma_turn B a b u v)
  exact cross_trans _ _ _ _ _ _ (cross_trans _ _ _ _ _ _ left eq) (cross_symm _ _ _ _ right)

#print axioms candidate_name
#print axioms sigma_phase_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaName
