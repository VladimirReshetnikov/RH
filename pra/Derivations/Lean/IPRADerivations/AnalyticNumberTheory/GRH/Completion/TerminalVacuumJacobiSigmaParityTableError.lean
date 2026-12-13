import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityNativeMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityObservations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTable

/-! A direct numerical comparison of the actual observation matrix, scaled by one common phase, with the transposed matrix in the Plücker sum. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTableError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityPair (frequencyTerm)
open TerminalVacuumJacobiSigmaParityBlock (blockF block determinant)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaParityCommon (original original_name)
open TerminalVacuumJacobiSigmaParityWaves (modeF)
open TerminalVacuumJacobiSigmaParityGauged (scalarF scalar scalar_name base_name factor)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianNameArithmetic (multiplyModulus)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiSigmaParityNativeMinor (entry entry_name restore)
open TerminalVacuumJacobiSigmaParityNativeProgram (payload)
open TerminalVacuumJacobiSigmaParityObservations (observations observed_at)
open TerminalVacuumJacobiSigmaParityTable (table params table_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputs (B d L : PTm n) (a b r s : ZT n) :=
  payload (two*B) d L (halfAddress B (a+r)) (b+s) (halfAddress B (a-r)) (b-s)

def cost (B d : PTm n) (a b r s x y : ZT n) :=
  multiplyModulus scalarF blockF (scalar B b s) (entry B d a b r s x y)+one+two

theorem direct (B d j : PTm n) (a b r s x y : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 scalarF j (scalar B b s)) (ap2 blockF j (entry B d a b r s x y)))
      (ap2 blockF j (block B d a b r s x y))
      (cost B d a b r s x y) (unit j) := by
  have h := unit_positive (Γ := Γ) j
  have first := multiply_sample_error _ _ _ _ j (scalar_name B b s hB) (entry_name B d a b r s x y hB hd)
  have last := cross_diagonal_at j (restore B d a b r s x y hB hd)
  exact distance_triangle_same _ _ _ _ _ _ h (distance_symmetric _ _ _ _ h first) last

theorem comparison (B d L t u j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 scalarF j (scalar B b s))
        (inst2 observations u (pairT t (pairT j (inputs B d L a b r s)))))
      (ap2 blockF j (inst2 table t (pairT u (params B d L L a b r s))))
      (cost B d a b r s ⟨t,L⟩ ⟨u,L⟩) (unit j) := by
  have first := observed_at (Γ := Γ) (two*B) d L t u j (halfAddress B (a+r)) (b+s)
    (halfAddress B (a-r)) (b-s)
  have last := table_at (Γ := Γ) B d L L t u a b r s
  exact distance_congr (qmul_congr (.eqRefl _) first.eqSymm)
    (congrAp2 blockF (.eqRefl j) last.eqSymm) (.eqRefl _) (.eqRefl _)
    (direct B d j a b r s ⟨t,L⟩ ⟨u,L⟩ hB hd)

#print axioms direct
#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTableError
