import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialOrder

/-! Selecting columns separately commutes with all terms in their
Gram pairFrame. The selections at the two indices may use different matrices. -/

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

open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalFiniteSum (sum_congr_bounded termsEqual)
open GaussianRationalConjugation (point_congr)

def matchesCol (A B i j m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift A) (var 0) (Syn.shift i) ≐
    cell (Syn.shift B) (var 0) (Syn.shift j))

def matchesRow (A B i j m : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift A) (Syn.shift i) (var 0) ≐
    cell (Syn.shift B) (Syn.shift j) (var 0))

ipra_subst matchesCol [Syn.subst_shift,Syn.shift_subst,subst_cell]
ipra_subst matchesRow [Syn.subst_shift,Syn.shift_subst,subst_cell]

theorem select_product (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hx : Γ ⊢[PRAAx] lt x m) (hy : Γ ⊢[PRAAx] lt y m)
    (h : Γ ⊢[PRAAx] matchesRow A X i x m) (g : Γ ⊢[PRAAx] matchesCol B Y j y m) :
    Γ ⊢[PRAAx] cell (rightMap A B m m m) i j ≐ cell (rightMap X Y m m m) x y := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hx hy).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] using [subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (h.allOpen.wk.impE ht)
    (g.allOpen.wk.impE ht)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem select_adjoint (hi : Γ ⊢[PRAAx] lt i m) (hx : Γ ⊢[PRAAx] lt x m)
    (h : Γ ⊢[PRAAx] matchesCol A X i x m) :
    Γ ⊢[PRAAx] matchesRow (adjoint A m m) (adjoint X m m) i x m := by
  unfold matchesRow
  ipra_enter [ht] with [hi,hx] using [subst_adjoint]
  exact (adjoint_at _ _ _ _ _ ht hi).eqTrans ((point_congr (h.allOpen.wk.impE ht)).eqTrans
    (adjoint_at _ _ _ _ _ ht hx).eqSymm)

theorem select_right (A : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (hy : Γ ⊢[PRAAx] lt y m)
    (g : Γ ⊢[PRAAx] matchesCol B Y j y m) :
    Γ ⊢[PRAAx] matchesCol (rightMap A B m m m) (rightMap A Y m m m) j y m := by
  unfold matchesCol
  ipra_enter [ht] with [hj,hy,g] using [subst_rightMap,subst_matchesCol]
  refine select_product ht hj ht hy ?_ g
  unfold matchesRow
  ipra_enter [_hv]
  exact .eqRefl _

def pairFrame (T X Y m : PTm n) := rightMap (adjoint X m m) (rightMap T Y m m m) m m m

theorem select_pull (T : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hx : Γ ⊢[PRAAx] lt x m) (hy : Γ ⊢[PRAAx] lt y m)
    (h : Γ ⊢[PRAAx] matchesCol A X i x m) (g : Γ ⊢[PRAAx] matchesCol A Y j y m) :
    Γ ⊢[PRAAx] cell (pull T A m) i j ≐ cell (pairFrame T X Y m) x y :=
  select_product hi hj hx hy (select_adjoint hi hx h) (select_right T hj hy g)

#print axioms select_product
#print axioms select_adjoint
#print axioms select_right
#print axioms select_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
