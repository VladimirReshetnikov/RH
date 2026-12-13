import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFourierDephase
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity

/-! Equality on the dephased periodic grid determines equality of
the original antiperiodic values at the same rational vertex. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerRephase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_range)
open ChangedLevelPrimeIdentity (root_at_zero)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open TerminalVacuumJacobiFourierDephase (halfPhase halfIndex)
open TerminalVacuumJacobiFourierFrequencyShift (turn)
open TerminalVacuumSignedPhaseAdd (phase_product remainder_nat)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def rephase (p N a : PTm n) := turn p N (ZT.ofNat a)

private theorem phase_bound (p N a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (rephase p N a) C one := by
  have h := Common.one_le_mul two N Common.one_le_two hN
  exact root_sample_bounded p _ _ h (le_of_lt (remainder_range (ZT.ofNat a) _ h))

private theorem inverse_phase (p N a t : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rephase p N a) (halfPhase p N a)) qone
      TerminalVacuumSignedPhaseAdd.budget (unit t) := by
  let P := two*N
  let x := ZT.ofNat a
  let y := halfIndex a
  have hP := Common.one_le_mul two N Common.one_le_two hN
  have turns : Γ ⊢[PRAAx] ZT.eq (x+y-ZT.ofNat zero) (ZT.ofNat P*ZT.ofNat zero) := by
    ipra_lc [x,y,halfIndex]
  have r := (remainder_nat P zero hP).eqTrans (rem_zero P)
  have zero_phase : Γ ⊢[PRAAx] turn p N (ZT.ofNat zero) ≐ rootSample p P zero := by
    unfold turn
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,.eqRefl P,r] using [subst_rootSample]
  have eq := (phase_congr p P (x+y) (ZT.ofNat zero) _ hP turns).eqTrans
    (zero_phase.eqTrans (root_at_zero p P hP))
  exact distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _) (phase_product p P t x y hP hp)

/-- Restore one actual vertex after removing the half-frequency. -/
theorem restore (p N a t z B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hc : Γ ⊢[PRAAx] canonical z) (cap : Γ ⊢[PRAAx] bounded z B one) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rephase p N a) (qmul (halfPhase p N a) z)) z
      (B*TerminalVacuumSignedPhaseAdd.budget) (unit t) := by
  let w := rephase p N a
  let v := halfPhase p N a
  have hU := unit_positive (Γ := Γ) t
  have raw := distance_mul_left_one hU cap (inverse_phase p N a t hN hp)
  have read := (qmul_commutative (Γ := Γ) z (qmul w v)).eqTrans (qmul_associative w v z)
  exact distance_congr read (qmul_one_right z hc) (.eqRefl _) (.eqRefl _) raw

/-- A common comparison of dephased point values transfers back to
the original theta values with the two finite phase errors exposed. -/
theorem compare_points (p N a t u v E B D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v)
    (capU : Γ ⊢[PRAAx] bounded u B one) (capV : Γ ⊢[PRAAx] bounded v D one)
    (dephased : Γ ⊢[PRAAx] distanceBounded (qmul (halfPhase p N a) u) (qmul (halfPhase p N a) v) E (unit t)) :
    Γ ⊢[PRAAx] distanceBounded u v
      (B*TerminalVacuumSignedPhaseAdd.budget+C*E+D*TerminalVacuumSignedPhaseAdd.budget) (unit t) := by
  have hU := unit_positive (Γ := Γ) t
  have left := restore p N a t u B hN hp hu capU
  have mid := distance_mul_left_one hU (phase_bound p N a hN) dephased
  have right := restore p N a t v D hN hp hv capV
  exact distance_triangle_same _ _ _ _ _ _ hU
    (distance_triangle_same _ _ _ _ _ _ hU (distance_symmetric _ _ _ _ hU left) mid) right

#print axioms restore
#print axioms compare_points

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerRephase
