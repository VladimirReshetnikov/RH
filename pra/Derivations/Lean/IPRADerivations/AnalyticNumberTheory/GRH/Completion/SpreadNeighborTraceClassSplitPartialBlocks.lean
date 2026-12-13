import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialMixed

/-! Check the four chart blocks. Same-packet entries have the
required divisibility. Across packets the scaled dual basis pairs only
at matching digits, which is exactly the allowed support. -/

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

open GaussianRationalConjugation (point)
open SpreadNeighborOrdinaryBlock (lt_two_cases)
ipra_subst pairFrame [subst_adjoint,subst_rightMap]
variable {d : PTm n}

private theorem oriented (hk : Γ ⊢[PRAAx] le k u)
    (l : Γ ⊢[PRAAx] place u k zero x ≐ i) (r : Γ ⊢[PRAAx] place u k one y ≐ j) :
    Γ ⊢[PRAAx] x ≐ y ⟶ fixed k i j :=
  .impI (place_pair hk.wk l.wk ((place_congr _ _ (.eqRefl _) Prf.hyp0).eqTrans r.wk))

theorem blocks_of_dual
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k u)
    (hb : Γ ⊢[PRAAx] matIntegral p B u u) (hc : Γ ⊢[PRAAx] matIntegral p D u u)
    (hB : Γ ⊢[PRAAx] same (adjoint B u u) B u u)
    (hd : Γ ⊢[PRAAx] point d ≐ d)
    (h : Γ ⊢[PRAAx] same (rightMap B D u u u) (matScale d (matId u) u u) u u)
    (hz : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell A zero zero))
    (ho : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell A one one))
    (ha : Γ ⊢[PRAAx] lt a two) (hx : Γ ⊢[PRAAx] lt x u)
    (hb' : Γ ⊢[PRAAx] lt b two) (hy : Γ ⊢[PRAAx] lt y u)
    (l : Γ ⊢[PRAAx] place u k a x ≐ i) (g : Γ ⊢[PRAAx] place u k b y ≐ j) :
    Γ ⊢[PRAAx] supported p r k i j (qmul (cell A a b)
      (cell (pairFrame B (basisAt D u a) (basisAt D u b) u) x y)) := by
  have t := dual_products hB hd h
  unfold basisAt
  ipra_cases (lt_two_cases ha) as [z,o] with [hp,hk,hb,hc,t,hz,ho,hx,hy,hb',l,g]
  · have f := (place_congr _ _ z.eqSymm (.eqRefl _)).eqTrans l
    ipra_rw [select_zero _ _ _ z,z] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
    ipra_cases (lt_two_cases hb') as [v,w] with [hp,hk,hb,t,hz,hx,hy,f,g]
    · ipra_rw [select_zero _ _ _ v,v] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
      exact same_packet hp hb (matIntegral_matId _ _ hp) hx hy hz
    · have b₁ := (place_congr _ _ w.eqSymm (.eqRefl _)).eqTrans g
      ipra_rw [select_one _ _ _ w] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
      exact diagonal_support hp hx hy (oriented hk f b₁) (qmul_congr (.eqRefl _) (read t.andE₁ hx hy))
  · have f := (place_congr _ _ o.eqSymm (.eqRefl _)).eqTrans l
    ipra_rw [select_one _ _ _ o,o] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
    ipra_cases (lt_two_cases hb') as [v,w] with [hp,hk,hb,hc,t,ho,hx,hy,f,g]
    · have b₀ := (place_congr _ _ v.eqSymm (.eqRefl _)).eqTrans g
      ipra_rw [select_zero _ _ _ v] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
      exact diagonal_support hp hx hy (.impI (fixed_swap ((oriented hk b₀ f).wk.impE Prf.hyp0.eqSymm)))
        (qmul_congr (.eqRefl _) (read t.andE₂ hx hy))
    · ipra_rw [select_one _ _ _ w,w] using [subst_supported,subst_pairFrame,subst_cell,subst_qmul]
      exact same_packet hp hb hc hx hy ho

#print axioms blocks_of_dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
