import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialColumns

/-! An integral scaled inverse gives the same mixed pairing
in both orientations when the residual form and scale are self-adjoint. -/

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

open SpreadMatrixTrace (star reverse_product)
open GaussianRationalConjugation (point)
variable {d : PTm n}

theorem dual_products (hB : Γ ⊢[PRAAx] same (adjoint B u u) B u u)
    (hd : Γ ⊢[PRAAx] point d ≐ d)
    (h : Γ ⊢[PRAAx] same (rightMap B D u u u) (matScale d (matId u) u u) u u) :
    Γ ⊢[PRAAx] same (pairFrame B (matId u) D u) (matScale d (matId u) u u) u u ⋏
      same (pairFrame B D (matId u) u) (matScale d (matId u) u u) u u := by
  have a := adjoint_id (Γ := Γ) u
  have left := chain (post _ _ a) (rightMap_id_left _ _ _ (rightMap_canonical B D u u u))
  have right := chain (rightMap_id_right B u u (canonical_of_self_adjoint hB)) (flip hB)
  exact .andI (chain left h)
    (chain (pre _ _ right) (chain (flip (reverse_product B D u u u))
      (chain (star h) (self_adjoint_scale hd a))))

theorem paired_integral (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] matIntegral p B u u) (hd : Γ ⊢[PRAAx] matIntegral p D u u) :
    Γ ⊢[PRAAx] matIntegral p (pairFrame B D D u) u u :=
  matIntegral_pull hp hb hd

theorem same_packet {z : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] matIntegral p B u u) (hd : Γ ⊢[PRAAx] matIntegral p D u u)
    (hx : Γ ⊢[PRAAx] lt x u) (hy : Γ ⊢[PRAAx] lt y u)
    (f : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) z) :
    Γ ⊢[PRAAx] supported p r k i j (qmul z (cell (pairFrame B D D u) x y)) :=
  .orI₂ (qDivisible_congr_exp _ _ (add_zero _) (qDivisible_qmul hp f
    (matDivisible_at (paired_integral hp hb hd) hx hy)))

#print axioms dual_products
#print axioms paired_integral
#print axioms same_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
