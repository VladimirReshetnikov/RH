import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialTables
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialSupport

/-! Compute the Gram cells of the chart by splitting off the
binary trace block. Each column has an independent choice of the
residual basis or the integral dual basis. -/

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

open SpreadNeighborOrdinaryBlock (lt_two_cases)

def partialChart (X D u k : PTm n) :=
  front (expand X two u) (kron X D two two u u) u k
def basisAt (D u a : PTm n) := select a (matId u) D
ipra_subst partialChart [subst_front,subst_expand,subst_kron]
ipra_subst basisAt [subst_matId]

theorem packet_tensor (X D : PTm n) (hi : Γ ⊢[PRAAx] lt i (two*u))
    (hk : Γ ⊢[PRAAx] le k u) :
    Γ ⊢[PRAAx] isKron (packet (expand X two u) (kron X D two two u u) u k i)
      X (basisAt D u (side u k i)) two two u u := by
  unfold packet basisAt
  ipra_cases (lt_two_cases (unpack hk hi).andE₁) as [e,g]
  · ipra_rw [select_zero _ _ _ e,select_zero _ (matId u) D e] using [subst_isKron]
    exact expand_spec _ _ _
  · ipra_rw [select_one _ _ _ g,select_one _ (matId u) D g] using [subst_isKron]
    exact kron_isKron _ _ _ _ _ _

theorem pairing_tensor {R S T : PTm n}
    (h : Γ ⊢[PRAAx] isKron T A B two two u u)
    (w : Γ ⊢[PRAAx] isKron R X C two two u u) (z : Γ ⊢[PRAAx] isKron S X D two two u u) :
    Γ ⊢[PRAAx] isKron (pairFrame T R S (two*u)) (pull A X two) (pairFrame B C D u)
      two two u u :=
  tensor_product (tensor_star w) (tensor_product h z)

theorem chart_cell {T : PTm n} (X D : PTm n)
    (h : Γ ⊢[PRAAx] isKron T A B two two u u)
    (hk : Γ ⊢[PRAAx] le k u) (hi : Γ ⊢[PRAAx] lt i (two*u)) (hj : Γ ⊢[PRAAx] lt j (two*u)) :
    let P := pull T (partialChart X D u k) (two*u)
    let Q := pairFrame B (basisAt D u (side u k i)) (basisAt D u (side u k j)) u
    Γ ⊢[PRAAx] cell P i j ≐ qmul (cell (pull A X two) (side u k i) (side u k j))
      (cell Q (digit u k i) (digit u k j)) := by
  have t := pairing_tensor h (packet_tensor X D hi hk) (packet_tensor X D hj hk)
  have a := unpack hk hi
  have b := unpack hk hj
  exact (select_pull T hi hj (index_lt hk hi) (index_lt hk hj)
    (front_col _ _ _ hi) (front_col _ _ _ hj)).eqTrans
    (isKron_read t a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁)

#print axioms packet_tensor
#print axioms pairing_tensor
#print axioms chart_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
