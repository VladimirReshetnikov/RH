import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimPacket

/-! The first packet detects the entire prefix of q denominators,
including all its internal indices. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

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
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





open Denominator (inward first_col_at first_head scalar_dvd not_unit)
open SpreadCodedLatticeGeometry (rightMap_diagSplit_left_at)

theorem front_identity (s e q : PTm n) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hj : Γ ⊢[PRAAx] lt j k) :
    let N := width s e
    Γ ⊢[PRAAx] cell (rightMap (towerBack s e q k) (bothInput s e q) N N N) j j ≐ qone := by
  let W := halfRank s e
  let N := width s e
  have a := first_lt s e (lt_of_lt_of_le hj hk)
  have c : Γ ⊢[PRAAx] matchesCol (towerChart s e q k) (bothInput s e q) j (W*zero+j) N :=
    first_col_at _ _ a (first_head W hj)
  have d : Γ ⊢[PRAAx] W*zero+j ≐ j := by ipra_ring
  ipra_rw [d] at c using [subst_matchesCol]
  have v := select_right (towerBack s e q k) a a c
  unfold matchesCol at v
  ipra_specialize v at j as h with [a] using [subst_cell]
  exact h.eqSymm.eqTrans ((read (integral_frame s e q hk).andE₂.andE₂.andE₂ a a).eqTrans
    ((matId_at _ _ _ a a).eqTrans (delta_equal _ _ (.eqRefl _))))

theorem read_reciprocal (s e : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hj : Γ ⊢[PRAAx] lt j k) :
    let N := width s e
    Γ ⊢[PRAAx] cell (rightMap (inbound s e q k) (bothInput s e q) N N N) j j ≐
      ofGaussian oneCode q := by
  let N := width s e
  have a := first_lt s e (lt_of_lt_of_le hj hk)
  have y := assoc (Γ := Γ) (inward q k N) (towerBack s e q k) (bothInput s e q) N N N N
  exact (read y a a).eqTrans ((rightMap_diagSplit_left_at _ _ _ _ _ _ _ _ a a).eqTrans
    ((qmul_congr (splitDiagVal_lt _ _ _ _ _ hj) (front_identity s e q hk hj)).eqTrans
      (qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical oneCode q hq))))

theorem forbidden (s e : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (hj : Γ ⊢[PRAAx] lt j k) :
    let N := width s e
    Γ ⊢[PRAAx] neg (column (rightMap (inbound s e q k) (bothInput s e q) N N N) N j) := by
  have g := read_reciprocal s e (prime_pos hq) hk hj
  have a := first_lt s e (lt_of_lt_of_le hj hk)
  have f := (qmul_congr natural_point_one (.eqRefl (ofGaussian oneCode q))).eqTrans
    ((qmul_commutative _ _).eqTrans
      (qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical oneCode q (prime_pos hq))))
  exact .impI ((not_unit hq.wk).impE (scalar_dvd (prime_pos hq.wk)
    (isIntCell_congr (g.eqTrans f.eqSymm).wk (column_at Prf.hyp0 a.wk))))

#print axioms front_identity
#print axioms read_reciprocal
#print axioms forbidden

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
