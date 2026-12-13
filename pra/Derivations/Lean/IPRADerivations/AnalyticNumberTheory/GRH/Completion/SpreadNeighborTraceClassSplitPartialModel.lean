import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialInteger

/-! Any split binary block and integral scaled inverse of the
residual factor give a chart at each intermediate rank. -/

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

open GaussianRationalConjugation (point subst_point)
variable {d T : PTm n}

theorem partial_support (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k u)
    (ht : Γ ⊢[PRAAx] isKron T A B two two u u)
    (hb : Γ ⊢[PRAAx] matIntegral p B u u) (hc : Γ ⊢[PRAAx] matIntegral p D u u)
    (hB : Γ ⊢[PRAAx] same (adjoint B u u) B u u)
    (hd : Γ ⊢[PRAAx] point d ≐ d)
    (h : Γ ⊢[PRAAx] same (rightMap B D u u u) (matScale d (matId u) u u) u u)
    (hz : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell (pull A X two) zero zero))
    (ho : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell (pull A X two) one one)) :
    Γ ⊢[PRAAx] model p r k (pull T (partialChart X D u k) (two*u)) (two*u) := by
  unfold model modelRow
  ipra_enter [hi,hj] with [hp,hk,ht,hb,hc,hB,hd,h,hz,ho] using
    [subst_prime,subst_supported,subst_cell,subst_pull,subst_partialChart,
     subst_isKron,subst_matIntegral,subst_same,subst_adjoint,subst_point,subst_rightMap,
     subst_matScale,subst_matId,subst_qDivisible]
  ipra_scope [i,j] sh Δ shifting [X,D]
  have a := unpack hk hi
  have b := unpack hk hj
  have t := chart_cell X' D' ht hk hi hj
  ipra_rw [t] using [subst_supported]
  exact blocks_of_dual hp hk hb hc hB hd h hz ho a.andE₁ a.andE₂.andE₁
    b.andE₁ b.andE₂.andE₁ a.andE₂.andE₂ b.andE₂.andE₂

theorem partial_integer (hk : Γ ⊢[PRAAx] le k u)
    (hx : Γ ⊢[PRAAx] integerCells X two) (hd : Γ ⊢[PRAAx] integerCells D u) :
    Γ ⊢[PRAAx] integerCells (partialChart X D u k) (two*u) :=
  front_integer hk (integerCells_of_isKron (expand_spec _ _ _) hx (id_integer _))
    (integerCells_of_isKron (kron_isKron _ _ _ _ _ _) hx hd)

#print axioms partial_support
#print axioms partial_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
