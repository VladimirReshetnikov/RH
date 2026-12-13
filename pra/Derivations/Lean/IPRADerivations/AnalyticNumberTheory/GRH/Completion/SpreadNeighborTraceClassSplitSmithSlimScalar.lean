import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorMass

/-! Absolute values of integral scalar cells. -/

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





def size (x : PTm n) := zabs (numOf x)
ipra_subst size [subst_zabs,subst_numOf]

theorem size_congr (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] size A ≐ size B := by
  ipra_rw [h] using [subst_size]

theorem signed_num {a : ZT n} (h : Γ ⊢[PRAAx] isIntCell X)
    (d : Γ ⊢[PRAAx] X ≐ signed a.pos a.neg) : Γ ⊢[PRAAx] ZT.eq (numOf X) a :=
  signed_balance ((eq_signed_of_isIntCell h).eqSymm.eqTrans d)

theorem size_natural (a : PTm n) : Γ ⊢[PRAAx] size (naturalPoint a) ≐ a :=
  (zabs_congr (ZT.toZ_eq (signed_num (a := ZT.ofNat a) (isIntCell_natural a)
    (SpreadNeighborCoefficientCount.natural_signed a)))).eqTrans (zabs_ofNat a)

theorem size_zero : Γ ⊢[PRAAx] size (qzero : PTm n) ≐ zero :=
  (size_congr natural_point_zero.eqSymm).eqTrans (size_natural _)

theorem size_one : Γ ⊢[PRAAx] size (qone : PTm n) ≐ one :=
  (size_congr natural_point_one.eqSymm).eqTrans (size_natural _)

theorem size_mul (h : Γ ⊢[PRAAx] isIntCell X) (g : Γ ⊢[PRAAx] isIntCell Y) :
    Γ ⊢[PRAAx] size (qmul X Y) ≐ size X * size Y := by
  have d := (qmul_congr (eq_signed_of_isIntCell h) (eq_signed_of_isIntCell g)).eqTrans (signed_mul _ _ _ _)
  have t := signed_num (a := numOf X * numOf Y) (isIntCell_qmul h g) d
  exact (zabs_congr (ZT.toZ_eq t)).eqTrans (Foundations.GapDecision.zabs_mul _ _)

theorem size_add (h : Γ ⊢[PRAAx] isIntCell X) (g : Γ ⊢[PRAAx] isIntCell Y) :
    Γ ⊢[PRAAx] le (size (qadd X Y)) (size X + size Y) := by
  have d := (qadd_congr (eq_signed_of_isIntCell h) (eq_signed_of_isIntCell g)).eqTrans (signed_add _ _ _ _)
  have t := signed_num (a := numOf X + numOf Y) (isIntCell_qadd h g) d
  exact zabs_tri ((ZT.toZ_eq t).trans (ZT.toZ_add _ _))

theorem size_nil (h : Γ ⊢[PRAAx] isIntCell X) (g : Γ ⊢[PRAAx] le (size X) zero) :
    Γ ⊢[PRAAx] X ≐ qzero := by
  have t := Ternary.int_zero g
  have u : Γ ⊢[PRAAx] ZT.eq (numOf X) (ZT.ofNat zero) := by
    apply ZT.derive
    simp [t]
  exact (eq_signed_of_isIntCell h).eqTrans ((signed_congr u).eqTrans signed_zero)

#print axioms size_congr
#print axioms signed_num
#print axioms size_natural
#print axioms size_zero
#print axioms size_one
#print axioms size_mul
#print axioms size_add
#print axioms size_nil

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
