import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaRationalPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNamedLattice

/-! Read the Jacobi period law in the phase convention of the
shifted sigma section. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaJacobiPeriod

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameConjugation (equal_samples_cross pointwiseEqual)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiCanonicalPhase (multiplier_agrees)
open TerminalVacuumJacobiChartOverlap (jF jData)
open TerminalVacuumJacobiLatticeLaw (displace multiplierIndex subst_multiplierIndex)
open TerminalVacuumJacobiNamedLattice (phaseF phaseData subst_phaseData multiplier_name lattice_shift)
open TerminalVacuumJacobiNamedPhaseAdd (name data subst_data)
open TerminalVacuumJacobiPhaseName (name_at snapshot)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress half_address_shift)
open TerminalVacuumJacobiSummand (phaseOrder subst_phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multiplier (N d : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent phaseF phaseF
      (data (phaseOrder N) (multiplierIndex N a b u v)) (phaseData N d a b u v) := by
  apply equal_samples_cross _ _ _ _ (name _ _ (order_positive N hN)) (multiplier_name N d a b u v hN)
  unfold pointwiseEqual
  ipra_enter with [hN] using [subst_data,subst_phaseOrder,subst_multiplierIndex,subst_phaseData]
  ipra_scope j sh Δ
  let w := fun (x : ZT n) => x.subst (fun i => var i.succ)
  have turn := multiplier_agrees (sh d) (phasePrecisionFloor (snapshot j)) (sh N) (w a) (w b) (w u) (w v) hN
  exact (name_at _ _ j).eqTrans (turn.eqTrans (name_at _ _ j).eqSymm)

theorem shifted_point (B d : PTm n) (a b u v : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    let x := halfAddress B a
    Γ ⊢[PRAAx] crossEquivalent (multiplyF phaseF jF) jF
      (multiplyData phaseF jF (data (phaseOrder N) (multiplierIndex N x b u v)) (jData N d x b))
      (jData N d (halfAddress B (displace N a u)) (displace N b v)) := by
  intro N x
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have gate := multiplier N d x b u v hN
  have pt := TerminalVacuumJacobiPointName.point_name N d x b hN hd
  have address := TerminalVacuumJacobiNameCoordinates.name_congr N d (halfAddress B (displace N a u))
    (displace N x u) (displace N b v) (displace N b v) hN hd (half_address_shift B a u) (by ipra_lc)
  refine cross_trans _ _ _ _ _ _ ?_ (GaussianNameEquivalence.cross_symm _ _ _ _ address)
  refine cross_trans _ _ _ _ _ _ ?_ (lattice_shift N d x b u v hN hd)
  ipra_name_ring with [gate,pt] using [jF,jData]

#print axioms multiplier
#print axioms shifted_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaJacobiPeriod
