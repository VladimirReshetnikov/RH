import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGramGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLattice

/-! A uniform diagonal cap on two Gram matrices bounds the
real part of every mixed entry, with both signs. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMixedGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalConjugation (point point_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at scalarBody scalarData subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram conjugate_product involution)
open SpreadProjectionPairing (gap sum_gap)
open SpreadNeighborGramGap (body body_at turn turn_congr sum_at gap_congr both cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mixed (U V L N i j : PTm n) := cell (rightMap (adjoint U L N) V N L N) i j

theorem reflected (U V L N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] point (mixed U V L N i j) ≐ mixed V U L N j i := by
  refine (conjugate_product (adjoint U L N) V N L N i j hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hj hi).eqTrans
      (.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hj hi).eqSymm))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi] using [subst_scalarData,subst_adjoint]
  have e := (adjoint_at (adjoint (Syn.shift U) _ _) _ _ _ _ hi ht).eqTrans
    ((point_congr (adjoint_at _ _ _ _ _ ht hi)).eqTrans (involution _))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans
    ((qmul_recode_right _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem signed (neg : Bool) (U V L N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] positive (gap (cell (gram U L N) i i) (turn neg (mixed U V L N i j))
      (turn neg (mixed V U L N j i)) (cell (gram V L N) j j)) := by
  have a := right_map_cell (Γ := Γ) (adjoint U L N) U N L N i i hi hi
  have b := turn_congr neg (right_map_cell (Γ := Γ) (adjoint U L N) V N L N i j hi hj)
  have c := turn_congr neg (right_map_cell (Γ := Γ) (adjoint V L N) U N L N j i hj hi)
  have d := right_map_cell (Γ := Γ) (adjoint V L N) V N L N j j hj hj
  refine positive_congr (gap_congr a (b.eqTrans (sum_at neg _ _ _).eqSymm)
    (c.eqTrans (sum_at neg _ _ _).eqSymm) d).eqSymm ?_
  refine sum_gap scalarBody (body neg scalarBody) (body neg scalarBody) scalarBody _ _ _ _ L ?_
  ipra_enter [ht] with [hi,hj] using [subst_scalarData,subst_adjoint]
  rw [body_at,body_at]
  have u := adjoint_at (Syn.shift U) _ _ _ _ ht hi
  have v := adjoint_at (Syn.shift V) _ _ _ _ ht hj
  exact positive_congr (gap_congr
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr u (.eqRefl _)))
    (turn_congr neg ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr u (.eqRefl _))))
    (turn_congr neg ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr v (.eqRefl _))))
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr v (.eqRefl _)))).eqSymm (both neg _ _)

theorem estimate (neg : Bool) (U V L N i j C : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (u : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) (cell (gram U L N) i i)))
    (v : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) (cell (gram V L N) j j))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (C+C))
      (qadd (turn neg (mixed U V L N i j)) (turn neg (mixed V U L N j i)))) :=
  cancel _ _ _ _ _ (signed neg U V L N i j hi hj) u v

#print axioms estimate
#print axioms reflected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMixedGram
