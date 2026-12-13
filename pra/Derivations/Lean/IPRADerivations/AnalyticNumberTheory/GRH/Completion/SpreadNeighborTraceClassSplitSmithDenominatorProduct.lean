import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorColumn

/-! Read the two entries in a fixed residual row after multiplication
by a doubled matrix. The frame column has relatively prime coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}




theorem second_product (D X L R : PTm n) (hX : Γ ⊢[PRAAx] canonicalCells X two two)
    (hk : Γ ⊢[PRAAx] le k u) (ha : Γ ⊢[PRAAx] lt a two)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    let m := two*u
    Γ ⊢[PRAAx] cell (rightMap (doubled D u) (chart X L R u k) m m m)
        (u*a+i) (place u k one j) ≐
      qmul (cell X a one) (cell (rightMap D R u u u) i j) := by
  have b : Γ ⊢[PRAAx] lt one two := SpreadNeighborSplitChart.hi
  have h := second_col (kron X L two two u u) (kron X R two two u u) hk hj
  have s := select_right (doubled D u) (second_place hk hj).andE₁ (flat_lt b hj) h
  have v : Γ ⊢[PRAAx] cell (rightMap (doubled D u) (chart X L R u k) (two*u) (two*u) (two*u))
      (u*a+i) (place u k one j) ≐
      cell (rightMap (doubled D u) (kron X R two two u u) (two*u) (two*u) (two*u))
        (u*a+i) (u*one+j) := by
    unfold chart
    ipra_elim s at (u*a+i) with [flat_lt ha hi] using [matchesCol,subst_cell]
  have t := tensor_product (kron_isKron (Γ := Γ) (matId two) D two two u u)
    (kron_isKron X R two two u u)
  exact v.eqTrans ((isKron_read t ha hi b hj).eqTrans
    (qmul_congr (read (rightMap_id_left _ _ _ hX) ha b) (.eqRefl _)))

theorem primitive (x w : PTm n) (h : Γ ⊢[PRAAx] canonical A)
    (a : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint (x*w+one)) A))
    (b : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint w) A)) :
    Γ ⊢[PRAAx] isIntCell A := by
  have e : Γ ⊢[PRAAx] naturalPoint (x*w+one) ≐ qadd (qmul (naturalPoint x) (naturalPoint w)) qone :=
    (natural_point_add _ _).eqSymm.eqTrans (qadd_congr (natural_point_mul _ _).eqSymm natural_point_one)
  refine isIntCell_congr ?_ (isIntCell_qadd a (isIntCell_qnegative (isIntCell_qmul (isIntCell_natural x) b)))
  refine (qsub_congr (qmul_congr e (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  ipra_gauss_eq with [h]

theorem residual_cell (hk : Γ ⊢[PRAAx] le k u) (hi : Γ ⊢[PRAAx] lt i u)
    (hj : Γ ⊢[PRAAx] lt j u)
    (h : Γ ⊢[PRAAx] ready (doubled D u) (chart (frame x w) L R u k) (two*u) k) :
    Γ ⊢[PRAAx] isIntCell (cell (rightMap D R u u u) i j) := by
  have g := second_place hk hj
  have a := integer_canonical (Γ := Γ) (four_integer x (x*w+one) one w)
  have z : Γ ⊢[PRAAx] lt zero two := lo
  have b : Γ ⊢[PRAAx] lt one two := SpreadNeighborSplitChart.hi
  exact primitive x w (canonical_at (rightMap_canonical _ _ _ _ _) hi hj)
    (isIntCell_congr ((second_product D (frame x w) L R a hk z hi hj).eqTrans
      (qmul_congr (four01 _ _ _ _) (.eqRefl _))) (ready_at h (flat_lt z hi) g.andE₁ g.andE₂.andE₁))
    (isIntCell_congr ((second_product D (frame x w) L R a hk b hi hj).eqTrans
      (qmul_congr (four11 _ _ _ _) (.eqRefl _))) (ready_at h (flat_lt b hi) g.andE₁ g.andE₂.andE₁))

#print axioms second_product
#print axioms primitive
#print axioms residual_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
