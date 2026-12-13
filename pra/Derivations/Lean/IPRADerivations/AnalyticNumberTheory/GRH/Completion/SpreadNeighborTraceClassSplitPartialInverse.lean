import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialDelta
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialReverse

/-! Assemble the inverse rows from the unmodified packet and the
residual inverse packet. The left and right identities are exact. -/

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

open GaussianRationalFiberVandermonde (table_scalar_shape)

def partialBack (Y E u k : PTm n) :=
  rear (expand Y two u) (kron Y E two two u u) u k
ipra_subst partialBack [subst_rear,subst_expand,subst_kron]

theorem partial_left (hk : Γ ⊢[PRAAx] le k u)
    (g : Γ ⊢[PRAAx] same (rightMap Y X two two two) (matId two) two two)
    (h : Γ ⊢[PRAAx] same (rightMap B D u u u) (matId u) u u) :
    let m := two*u
    Γ ⊢[PRAAx] same (rightMap (partialBack Y B u k) (partialChart X D u k) m m m) (matId m) m m := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hk,g,h]
    using [subst_same,subst_rightMap,subst_partialBack,subst_partialChart,subst_matId]
  ipra_scope [i,j] sh Δ shifting [X,Y,B,D,u,k]
  have a := unpack hk hi
  have b := unpack hk hj
  have t := tensor_product (packet_tensor Y' B' hi hk) (packet_tensor X' D' hj hk)
  have d := isKron_read t a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁
  refine (select_product hi hj (index_lt hk hi) (index_lt hk hj)
    (rear_row _ _ _ hi) (front_col _ _ _ hj)).eqTrans (d.eqTrans ?_)
  exact (qmul_congr (read g a.andE₁ b.andE₁) (.eqRefl _)).eqTrans
    ((tensor_identity_entry a.andE₁ b.andE₁ a.andE₂.andE₁ b.andE₂.andE₁ h).eqTrans
      (identity_index hk hi hj))

theorem partial_right (hk : Γ ⊢[PRAAx] le k u)
    (g : Γ ⊢[PRAAx] same (rightMap Y X two two two) (matId two) two two)
    (h : Γ ⊢[PRAAx] same (rightMap B D u u u) (matId u) u u) :
    let m := two*u
    Γ ⊢[PRAAx] same (rightMap (partialChart X D u k) (partialBack Y B u k) m m m) (matId m) m m :=
  reverse_pair (table_scalar_shape _ _ _ _) (partial_left hk g h)

#print axioms partial_left
#print axioms partial_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
