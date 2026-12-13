import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimWeight

/-! Each column of the elementary Smith basis costs one or two
units of absolute value. The pivot column costs only one. -/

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





open GaussianRationalMetric (qnegative)
open SpreadCodedCyclotomicGramInverse (isIntCell_delta)

theorem size_neg (h : Γ ⊢[PRAAx] isIntCell X) :
    Γ ⊢[PRAAx] size (qnegative X) ≐ size X := by
  have e : Γ ⊢[PRAAx] qnegative X ≐ signed (numOf X).neg (numOf X).pos := by
    refine Prf.eqTrans ?_ (signed_neg _ _)
    unfold numOf
    ipra_congr (qnegative (var 0) : PTm 1) with [eq_signed_of_isIntCell h]
      using [GaussianRationalMetric.subst_qnegative]
  have t := signed_num (a := -(numOf X)) (isIntCell_qnegative h) e
  exact (zabs_congr (ZT.toZ_eq t)).eqTrans (zabs_neg _)

theorem delta_size (i j : PTm n) : Γ ⊢[PRAAx] size (delta i j) ≐ eqb j i := by
  ipra_cases (eq_or_ne j i) as [d,b]
  · exact ((size_congr (delta_equal _ _ d.eqSymm)).eqTrans size_one).eqTrans (eqb_of_eq d).eqSymm
  · exact ((size_congr (delta_unequal _ _ (.impI (b.wk.impE Prf.hyp0.eqSymm)))).eqTrans
      size_zero).eqTrans (eqb_of_ne b).eqSymm

theorem pivot_size (t : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (ht : Γ ⊢[PRAAx] lt t u) :
    Γ ⊢[PRAAx] size (cell (left u t) i t) ≐ eqb t i := by
  refine (size_congr ((left_at t hi ht).eqTrans ?_)).eqTrans (delta_size _ _)
  ipra_rw [delta_equal t t (.eqRefl _)] using [subst_qsub,subst_qmul]
  have f := GaussianRationalFiberVandermonde.delta_canonical (Γ := Γ) i t
  ipra_gauss_eq with [f]

private theorem delta_size_right (i j : PTm n) :
    Γ ⊢[PRAAx] size (delta i j) ≐ eqb i j := by
  ipra_cases (eq_or_ne i j) as [d,b]
  · exact ((size_congr (delta_equal _ _ d)).eqTrans size_one).eqTrans (eqb_of_eq d).eqSymm
  · exact ((size_congr (delta_unequal _ _ b)).eqTrans size_zero).eqTrans (eqb_of_ne b).eqSymm

private theorem unit_sub (t i : PTm n) :
    Γ ⊢[PRAAx] qmul (delta t i) (qsub qone qzero) ≐ delta t i := by
  have f := GaussianRationalFiberVandermonde.delta_canonical (Γ := Γ) t i
  ipra_gauss_eq with [f]

theorem left_size (t : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] le (size (cell (left u t) i j)) (eqb j i + eqb t i) := by
  ipra_cases (eq_or_ne t j) as [d,b] with [hi,hj]
  · ipra_rw [← d] using [subst_size,subst_cell,subst_eqb]
    exact le_congr (pivot_size _ hi (lt_congr d.eqSymm (.eqRefl _) hj)).eqSymm (.eqRefl _) (le_add_right _ _)
  · have r := (left_at t hi hj).eqTrans (qsub_congr (.eqRefl _) (qmul_congr (.eqRefl _)
      (qsub_congr (.eqRefl _) (delta_unequal _ _ b))))
    exact le_congr (size_congr (r.eqTrans (qsub_congr (.eqRefl _) (unit_sub t i)))).eqSymm
      (congrAdd (delta_size _ _) ((size_neg (isIntCell_delta t i)).eqTrans (delta_size_right _ _)))
      (size_add (isIntCell_delta _ _) (isIntCell_qnegative (isIntCell_delta t i)))

#print axioms size_neg
#print axioms delta_size
#print axioms pivot_size
#print axioms left_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
