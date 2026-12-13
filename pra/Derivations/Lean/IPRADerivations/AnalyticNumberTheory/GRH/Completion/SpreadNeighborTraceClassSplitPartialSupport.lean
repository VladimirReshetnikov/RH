import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialOrder

/-! In the permuted rank-k order, paired equal digits either meet
across the two selected packets or lie together in the tail. Unequal
digits are orthogonal for a scaled identity pairing. -/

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

open GaussianRationalLagrangeCardinals (delta_unequal)
open GaussianRationalSyntheticDivision (qmul_zero_right)
open private eq_or_ne_nat from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeUnit

theorem place_pair (hk : Γ ⊢[PRAAx] le k u)
    (l : Γ ⊢[PRAAx] place u k zero x ≐ i) (r : Γ ⊢[PRAAx] place u k one x ≐ j) :
    Γ ⊢[PRAAx] fixed k i j := by
  ipra_cases (lt_or_le x k) as [s,t] with [hk,l,r]
  · have a := l.eqSymm.eqTrans (place_left u s).andE₁
    have b := r.eqSymm.eqTrans (place_left u s).andE₂
    refine .orI₁ (.andI (lt_congr a.eqSymm (.eqRefl _) s) (.andI ?_ ?_))
    · exact le_of_eq_add b
    · ipra_le! with [s,b]
  · have a := l.eqSymm.eqTrans (place_right u t).andE₁
    have b := r.eqSymm.eqTrans (place_right u t).andE₂
    exact .orI₂ (.orI₂ (.andI (by ipra_le! with [a,t]) (by ipra_le! with [b,t,hk])))

theorem fixed_swap (h : Γ ⊢[PRAAx] fixed k i j) : Γ ⊢[PRAAx] fixed k j i := by
  unfold fixed at h
  ipra_cases h as [l,v]
  · exact .orI₂ (.orI₁ (.andI l.andE₂ l.andE₁))
  ipra_cases v as [r,t]
  · exact .orI₁ (.andI r.andE₂ r.andE₁)
  · exact .orI₂ (.orI₂ (.andI t.andE₂ t.andE₁))

theorem diagonal_support {z d v : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] lt x u) (hy : Γ ⊢[PRAAx] lt y u)
    (h : Γ ⊢[PRAAx] x ≐ y ⟶ fixed k i j)
    (e : Γ ⊢[PRAAx] z ≐ qmul v (cell (matScale d (matId u) u u) x y)) :
    Γ ⊢[PRAAx] supported p r k i j z := by
  ipra_cases (eq_or_ne_nat x y) as [yes,no] with [h,e,hx,hy,hp]
  · exact .orI₁ (h.impE yes)
  · have g := (matId_at _ _ _ hx hy).eqTrans (delta_unequal _ _ no)
    have c := (matScale_at d _ _ _ _ _ hx hy).eqTrans
      ((qmul_congr (.eqRefl _) g).eqTrans (qmul_zero_right _))
    have w := e.eqTrans ((qmul_congr (.eqRefl _) c).eqTrans (qmul_zero_right _))
    exact .orI₂ (qDivisible_congr _ _ w.eqSymm (qDivisible_qzero _ _ hp))

#print axioms place_pair
#print axioms fixed_swap
#print axioms diagonal_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
