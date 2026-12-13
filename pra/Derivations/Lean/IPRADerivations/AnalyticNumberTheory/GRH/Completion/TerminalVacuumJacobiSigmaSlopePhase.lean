import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeWeight

/-! Separate the residual rotation after the parity sign has
been removed. A small step controls both orientations of the
signed Riemann pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopePhase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (data)
open TerminalVacuumJacobiPhaseName (name_at snapshot)
open TerminalVacuumJacobiSigmaSlopePair (imag_bound)
open TerminalVacuumJacobiSigmaWeightPhase (phase_close cost)
open TerminalVacuumJacobiSignedGeometry (size)
open TerminalVacuumPeriodPhase (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def radius (t : PTm n) (u v : ZT n) := binaryLength (unit t*size u v)

def spin (m : PTm n) (a b u v : ZT n) := data (two*(two*m)) (-pairing a b u v)

theorem spin_bound (m j : PTm n) (a b u v : ZT n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] bounded (ap2 phaseF j (spin m a b u v)) (pw (num 3) (num 8)) one := by
  have hP := Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ Common.one_le_two hm)
  exact bound_congr (name_at _ _ j).eqSymm (.eqRefl _) (.eqRefl _)
    (root_sample_bounded _ _ (remainder _ _) hP (le_of_lt (remainder_range _ _ hP)))

theorem spin_close (m t j : PTm n) (a b u v : ZT n) (hm : Γ ⊢[PRAAx] le one m)
    (small : Γ ⊢[PRAAx] le (unit (radius t u v)*size a b) m) (late : Γ ⊢[PRAAx] le t j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 phaseF j (spin m a b u v)) qone cost (unit t) := by
  have hP := Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ Common.one_le_two hm)
  have room := le_trans (mul_le_mul_right _ (binary_length_correct _).andE₁) small
  have paid : Γ ⊢[PRAAx] le (unit t*(num 8*LeanProofs.IPRA.Foundations.GapDecision.zabs (-pairing a b u v)))
      (two*(two*m)) := by
    ipra_le 4*sl room+4*𝔞(unit t)*sl (imag_bound (Γ := Γ) a b u v)
  have late' : Γ ⊢[PRAAx] le t (snapshot j) := le_trans late (le_add_right _ _)
  exact distance_congr (name_at _ _ j).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (phase_close (phasePrecisionFloor (snapshot j)) _ _ _ hP paid (add_le_add_right _ late'))

#print axioms spin_bound
#print axioms spin_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopePhase
