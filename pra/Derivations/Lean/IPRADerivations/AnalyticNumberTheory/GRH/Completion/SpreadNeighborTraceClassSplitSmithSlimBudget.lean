import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimCut

/-! A shortfall on any initial segment forces at least two classes.
In particular the test need never count full-rank similitudes. -/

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





open Denominator (target_counts subst_targetArgs)

theorem same_index (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] le N one) : Γ ⊢[PRAAx] i ≐ j := by
  have a := le_antisymm (Common.le_of_lt_succ (lt_of_lt_of_le hi h)) (zero_le _)
  have b := le_antisymm (Common.le_of_lt_succ (lt_of_lt_of_le hj h)) (zero_le _)
  exact a.eqTrans b.eqSymm

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
include hp

theorem collapse_order (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (h : Γ ⊢[PRAAx] le (classCount s e p) one) :
    Γ ⊢[PRAAx] isoCount s e p zero p k ≐ baseOrder s e p := by
  have d := same_index (class_complete s e hp (zero_le _)).andE₁ (class_complete s e hp hk).andE₁ h
  have t := (class_criterion s e hp (zero_le _) hk).andE₂.impE d
  exact (isoCount_symm s e hp (zero_le _) hp hk).eqTrans
    (isoCount_left s e hp (zero_le _) hp hk hp (zero_le _) t)

theorem collapse_cost (hr : Γ ⊢[PRAAx] le r (sampleSize s e))
    (h : Γ ⊢[PRAAx] le (classCount s e p) one) :
    Γ ⊢[PRAAx] le (r * baseOrder s e p) (shortCount s e p r) := by
  have d : Γ ⊢[PRAAx] subtotal s e p p r ≐ r * baseOrder s e p := by
    refine Prf.eqTrans ?_ (sum_const_param _ _)
    unfold subtotal Foundations.DisjointSums.Sp
    apply sum_congr_bounded
    ipra_enter [hi] with [hp,hr,h] using [subst_prime,subst_classCount,subst_targetArgs,subst_inst2,
      subst_sampleSize,subst_baseOrder]
    rw [show ∀ (i y : PTm (n+1)), inst2 (var 1 : PTm 2) i y = y by simp [inst2]]
    exact (target_counts _ _ _ _ _ _).eqTrans
      (collapse_order _ _ hp (Common.le_of_lt_succ (lt_of_lt_of_le hi hr)) h)
  exact le_congr d (.eqRefl _) (short_bound s e hp hp hr)

theorem shortfall (hr : Γ ⊢[PRAAx] le r (sampleSize s e))
    (d : Γ ⊢[PRAAx] lt (shortCount s e p r) (r * baseOrder s e p)) :
    Γ ⊢[PRAAx] le two (classCount s e p) :=
  .orE (lt_or_le one (classCount s e p)) Prf.hyp0
    (le_lt_absurd _ (collapse_cost s e hp.wk hr.wk Prf.hyp0) d.wk)

#print axioms same_index
#print axioms collapse_order
#print axioms collapse_cost
#print axioms shortfall

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
