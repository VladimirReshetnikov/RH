import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaReflectName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaJacobiPeriod

/-! Reflection at the real half-period introduces exactly one real
lattice translation, with its original characteristic multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectJacobi

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open TerminalVacuumJacobiChartOverlap (jF jData)
open TerminalVacuumJacobiLatticeLaw (displace multiplierIndex)
open TerminalVacuumJacobiNamedLattice (phaseF lattice_shift)
open TerminalVacuumJacobiNamedPhaseAdd (data)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaJacobiPeriod (multiplier)
open TerminalVacuumJacobiSummand (phaseOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (N : PTm n) (x b : ZT n) :=
  multiplierIndex N (-x) (-b) (ZT.ofNat one) (ZT.ofNat zero)

theorem reflected_shift (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    let x := halfAddress B a
    Γ ⊢[PRAAx] crossEquivalent (multiplyF phaseF jF) jF
      (multiplyData phaseF jF (data (phaseOrder N) (correction N x b)) (jData N d x b))
      (jData N d (halfAddress B (-a)) (-b)) := by
  intro N x
  let u : ZT n := ZT.ofNat one
  let v : ZT n := ZT.ofNat zero
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have gate := multiplier N d (-x) (-b) u v hN
  have even := TerminalVacuumJacobiSigmaReflectName.even N d x b hN hd
  have address := TerminalVacuumJacobiNameCoordinates.name_congr N d (displace N (-x) u)
    (halfAddress B (-a)) (displace N (-b) v) (-b) hN hd
    (by ipra_lc [N,x,u,halfAddress,displace]) (by ipra_lc [v,displace])
  refine cross_trans _ _ _ _ _ _ ?_ address
  refine cross_trans _ _ _ _ _ _ ?_ (lattice_shift N d (-x) (-b) u v hN hd)
  unfold correction
  dsimp only [u,v] at gate ⊢
  ipra_name_ring with [gate,even] using [jF,jData]

#print axioms reflected_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaReflectJacobi
