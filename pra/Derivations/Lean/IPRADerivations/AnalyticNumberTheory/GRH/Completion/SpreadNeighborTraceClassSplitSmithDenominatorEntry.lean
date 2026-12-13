import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorMeet

/-! Transport from a smaller to a larger packet at one prime
has an entry exactly 1/p. -/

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




open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalSyntheticDivision (qone_canonical)
open SpreadCodedLatticeGeometry (rightMap_diagSplit_left_at)

theorem change_scalar (hp : Γ ⊢[PRAAx] le one p) (d : Γ ⊢[PRAAx] lt l k)
    (x : Γ ⊢[PRAAx] X ≐ qone) :
    Γ ⊢[PRAAx] qmul (splitDiagVal (ofGaussian oneCode p) (naturalPoint p) qone k l)
      (qmul X (splitDiagVal (naturalPoint p) (ofGaussian oneCode p) qone l (l+l))) ≐
      ofGaussian oneCode p := by
  have y := qmul_congr x (splitDiagVal_tail (naturalPoint p) (ofGaussian oneCode p) qone l (l+l)
    (le_refl _))
  exact (qmul_congr (splitDiagVal_lt _ _ _ _ _ d) (y.eqTrans (qmul_one_right _ qone_canonical))).eqTrans
    (qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical oneCode p hp))

theorem change_entry (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hl : Γ ⊢[PRAAx] lt l k) :
    let N := width s e
    Γ ⊢[PRAAx] cell (rightMap (inbound s e p k) (outbound s e p l) N N N) l (l+l) ≐
      ofGaussian oneCode p := by
  let N := width s e
  let A := inward p k N
  let B := towerBack s e p k
  let C := towerChart s e p l
  let D := outward p l N
  have t := lt_of_lt_of_le hl hk
  have a : Γ ⊢[PRAAx] lt l (two*halfRank s e) := by ipra_le! with [t]
  have b : Γ ⊢[PRAAx] lt (l+l) (two*halfRank s e) := by ipra_le! with [t]
  have g := chain (Γ := Γ) (assoc A B (rightMap C D N N N) N N N N)
    (pre A N (flip (assoc B C D N N N N)))
  exact (read g a b).eqTrans ((rightMap_diagSplit_left_at _ _ _ _ _ _ _ _ a b).eqTrans
    ((qmul_congr (.eqRefl _) (rightMap_diagSplit_right_at _ _ _ _ _ _ _ _ a b)).eqTrans
      (change_scalar hp hl (change_cell s e p hk hl))))

theorem rank_order (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (g : Γ ⊢[PRAAx] integerCells (rightMap (inbound s e p k) (outbound s e p l)
      (width s e) (width s e) (width s e)) (width s e)) : Γ ⊢[PRAAx] le k l := by
  ipra_cases (lt_or_le l k) as [d,b] with [hp,hk,g]
  · have t := lt_of_lt_of_le d hk
    have i := integerCells_at g (by change _ ⊢[PRAAx] lt l (two*halfRank s e); ipra_le! with [t])
      (by change _ ⊢[PRAAx] lt (l+l) (two*halfRank s e); ipra_le! with [t])
    have a := change_entry s e (prime_pos hp) hk d
    have f := (qmul_congr (Γ := _) natural_point_one (.eqRefl (ofGaussian oneCode p))).eqTrans
      ((qmul_commutative _ _).eqTrans
      (qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical oneCode p (prime_pos hp))))
    exact .botE _ ((not_unit hp).impE (scalar_dvd (prime_pos hp) (isIntCell_congr (a.eqTrans f.eqSymm) i)))
  · exact b

#print axioms change_scalar
#print axioms change_entry
#print axioms rank_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
