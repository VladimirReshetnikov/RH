import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierIntegralObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRelativeGaussCoordinate

/-! The paid integral coordinate observation uses the same common
phase that fixes the quadratic generator and moves the cyclotomic one. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralPhase

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open TerminalVacuumCyclotomicPowers (generator)
open TerminalVacuumFourierIntegralCoordinate (clearedCoordinate)
open TerminalVacuumFourierIntegralObservation (clock observed_paid)
open TerminalVacuumFourierShiftMatrix (table table_shape)
open TerminalVacuumFourierShiftRows (sourceData torsionDenominator)
open TerminalVacuumFourierTorsionCoordinate (integralBasis)
open TerminalVacuumQuadraticCoordinate (sample)
open TerminalVacuumRelativeGaussCoordinate (basis phase_packet)
open TerminalVacuumRelativePhaseLabels (selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def betaAt (P d p z : PTm n) := qmul (radiusPoint one two) (qadd qone (basis P d p z))

private theorem sample_basis_congr (F H P k a t : PTm n) {w v : PTm n} (h : Γ ⊢[PRAAx] w ≐ v) :
    Γ ⊢[PRAAx] sample F H P k w a t ≐ sample F H P k v a t := by
  unfold sample TerminalVacuumZetaCoordinate.observedCoordinateAtUnit
    TerminalVacuumZetaCoordinate.observedNumeratorAtUnit
  have dataEq : Γ ⊢[PRAAx] TerminalVacuumQuadraticCoordinate.data F H P w ≐
      TerminalVacuumQuadraticCoordinate.data F H P v := congrPairT h (.eqRefl _)
  exact qmul_congr (.eqRefl _)
    (sum_index_congr _ (.eqRefl _) (congrPairT (congrPairT (.eqRefl _) dataEq) (.eqRefl _)))

/-- The same unit address at the common conductor certifies the
cyclotomic phase, the fixed quadratic basis and the paid original
Fourier coordinate of the selected integral representative. -/
theorem paid_packet (d p b M X G Z j k a s : PTm n)
    (hd : Γ ⊢[PRAAx] lt one d) (hM : Γ ⊢[PRAAx] le one M) (hk : Γ ⊢[PRAAx] le k (succ b))
    (cop : Γ ⊢[PRAAx] gcd (succ b) d ≐ one) (ha : Γ ⊢[PRAAx] lt a (succ b))
    (unitAct : Γ ⊢[PRAAx] gcd a (succ b) ≐ one) :
    let P := succ b
    let x := sourceData M P X G Z j
    let F := table false P x
    let H := table true P x
    let w := integralBasis d p
    let z := selected P d a
    let D := torsionDenominator M P
    Γ ⊢[PRAAx] lt z (P*d) ⋏ gcd z (P*d) ≐ one ⋏
      rootSample p (P*d) (rem (d*z) (P*d)) ≐ generator p P a ⋏ betaAt P d p z ≐ w ⋏
      distanceBounded (qmul (naturalPoint D) (sample F H P k (betaAt P d p z) a (clock d M P x s)))
        (clearedCoordinate P k w x) one (P*unit s) := by
  intro P x F H w z D
  have phase := phase_packet b d F H k a p (clock d M P x s)
    (table_shape false P x) (table_shape true P x) hk hd cop ha unitAct
  have beta : Γ ⊢[PRAAx] betaAt P d p z ≐ w :=
    qmul_congr (.eqRefl _) (qadd_congr (.eqRefl _) phase.andE₂.andE₂.andE₂.andE₁)
  have positive := Common.succ_pos (Γ := Γ) b
  have cop' := DiophantineNumberTheory.Coprime.gcd_comm_one positive unitAct
  have compare := observed_paid d p b M X G Z j k a s (le_of_lt hd) hM hk cop'
  have read := qmul_congr (.eqRefl (naturalPoint D)) (sample_basis_congr F H P k a (clock d M P x s) beta)
  exact .andI phase.andE₁ (.andI phase.andE₂.andE₁
    (.andI phase.andE₂.andE₂.andE₁ (.andI beta (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) compare))))

#print axioms paid_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralPhase
