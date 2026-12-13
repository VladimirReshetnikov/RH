import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialInverse

/-! The inverse denominators divide the conductor globally.
The bound is independent of the rank and of the chosen prime. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadCodedLatticeGeometry (splitDiagVal splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail subst_splitDiagVal)
open SpreadNeighborSplitWeak (fixed middle model modelRow supported subst_supported)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open RationalArithmetic (select select_zero select_one)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k u x y a b r m : PTm n}
variable {A B C D X Y : PTm n}

open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (ofGaussian qmul_canonical)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)
open GaussianReciprocalHorner (qmul_one_right)

private theorem rearrange (c d a b : PTm n) :
    Γ ⊢[PRAAx] qmul c (qmul a (qmul d b)) ≐ qmul (qmul a b) (qmul c d) := by
  ipra_gauss_eq

theorem cancellation (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] isIntCell a) (hb : Γ ⊢[PRAAx] isIntCell b) :
    Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint q) (qmul a (qmul (ofGaussian oneCode q) b))) := by
  have d := qmul_naturalPoint_ofGaussian_oneCode hq
  have e := (rearrange (naturalPoint q) (ofGaussian oneCode q) a b (Γ := Γ)).eqTrans
    ((qmul_congr (.eqRefl _) d).eqTrans (qmul_one_right _ (qmul_canonical _ _)))
  exact isIntCell_congr e.eqSymm (isIntCell_qmul ha hb)

theorem clear_packet (hq : Γ ⊢[PRAAx] le one q)
    (hx : Γ ⊢[PRAAx] integerCells X two) (hb : Γ ⊢[PRAAx] integerCells B u)
    (hi : Γ ⊢[PRAAx] lt i (two*u)) (hj : Γ ⊢[PRAAx] lt j (two*u)) :
    Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint q)
      (cell (kron X (divideForm B q u) two two u u) i j)) := by
  have a := flat_sides hi
  have b := flat_sides hj
  have t := isKron_at (kron_isKron X (divideForm B q u) two two u u) hi hj
  have v := matScale_at (ofGaussian oneCode q) B u u _ _ a.andE₂ b.andE₂
  have e := t.eqTrans (qmul_congr (.eqRefl _) v)
  exact isIntCell_congr (qmul_congr (.eqRefl _) e).eqSymm
    (cancellation hq (integerCells_at hx a.andE₁ b.andE₁) (integerCells_at hb a.andE₂ b.andE₂))

#print axioms cancellation
#print axioms clear_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
