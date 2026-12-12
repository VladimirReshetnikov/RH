import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiLatticeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindow
import IPRADerivations.Core.LogicTactics

/-! The complete finite Hermitian-normalized Jacobi sum obeys the
degree-one torus automorphy law at its original observation clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWindowLaw

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumJacobiLatticeLaw (displace subst_displace multiplier subst_multiplier)
open TerminalVacuumJacobiLatticeRows (rowBudget subst_rowBudget paired_lattice_shift)
open TerminalVacuumJacobiWindow (window subst_data body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact finite sample at the displaced lattice coordinate is
within `K*rowBudget/2^t` of the computed degree-one multiplier times
the original sample. The Gaussian coefficient and its observation
clock are unrestricted apart from the positive scale denominator. -/
theorem window_lattice_shift (p q N c d K t : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded
      (window p q N c d K (displace N a u) (displace N b v))
      (qmul (multiplier p N a b u v) (window p q N c d K a b)) (K*rowBudget) (unit t) := by
  ipra_qsum_dist rowBudget (unit t) [_hj] with [hN,hd,late] using
    [window,subst_data,subst_rowBudget,subst_unit,subst_displace,subst_multiplier,subst_phasePrecisionFloor]
  ipra_scope j sh Δ
  let w := fun (r : ZT n) => r.subst (fun i => var i.succ)
  have row := paired_lattice_shift (sh p) (sh q) (sh N) (sh c) (sh d) (sh t) j
    (w a) (w b) (w u) (w v) hN hd late
  exact distance_congr
    (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j _ _).eqSymm
    (qmul_congr (.eqRefl _) (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j (w a) (w b)).eqSymm)
    (.eqRefl _) (.eqRefl _) row

#print axioms window_lattice_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWindowLaw
