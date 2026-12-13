import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimPrefix

/-! Recover the target rank from the number of nonzero columns of
the q-cleared imaginary matrix in the first Smith basis. -/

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





open Denominator (imag subst_imag)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

def flags : PTm 2 := sg (weight (fstT (var 1)) (sndT (var 1)) (var 0))
def markedCount (N D : PTm n) := ap2 (sumF flags) N (pairT D N)
ipra_subst markedCount [subst_ap2]

theorem flags_at (D N j : PTm n) :
    Γ ⊢[PRAAx] inst2 flags j (pairT D N) ≐ sg (weight D N j) := by
  ipra_eval [flags,sg,subst_weight]

def active (s e p q k t : PTm n) :=
  transform s e (imag s e p zero q k (forward s e p zero q k t) q)
ipra_subst active [subst_transform,subst_imag,subst_forward]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
  (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (h : Γ ⊢[PRAAx] lt t (isoCount s e p zero q k))
include hp hq hk h

theorem prefix_on (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] inst2 flags j (pairT (active s e p q k t) (halfRank s e)) ≐ one := by
  have a := iso_sound s e hp (zero_le _) hq hk h
  have d := Common.pos_of_one_le (weight_pos s e (prime_pos hp) hq hk a hj)
  refine (flags_at _ _ _).eqTrans ?_
  unfold active
  ipra_rw [d,sg_succ] using [sg]

theorem suffix_off (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) (d : Γ ⊢[PRAAx] le k j) :
    Γ ⊢[PRAAx] inst2 flags j (pairT (active s e p q k t) (halfRank s e)) ≐ zero := by
  have z : Γ ⊢[PRAAx] weight (active s e p q k t) (halfRank s e) j ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [hi] with [hp,hq,hk,h,hj,d] using [subst_prime,subst_halfRank,subst_isoCount,
      subst_inst2,subst_active]
    have a := iso_sound _ _ hp (zero_le _) hq hk h
    exact (col_at _ _ _).eqTrans ((size_congr
      (vanish_at _ _ _ (prime_pos hq) a.andE₁ d hi hj).andE₂).eqTrans size_zero)
  refine (flags_at _ _ _).eqTrans ?_
  ipra_rw [z,sg_zero] using [sg]

theorem exact_support :
    Γ ⊢[PRAAx] markedCount (halfRank s e) (active s e p q k t) ≐ k := by
  refine Prf.eqTrans (SumTactics.sum_cut_at_bounded flags hk ?_) (Prf.eqTrans ?_ (sum_one_body k zero))
  · ipra_enter [hi] with [hp,hq,hk,h] using [subst_prime,subst_halfRank,subst_isoCount,subst_inst2,subst_active]
    have e := eq_add_of_le hk
    exact suffix_off _ _ hp hq hk h (by ipra_le! with [e,hi]) (le_add_right _ _)
  · apply sum_congr_bounded
    ipra_enter [hj] with [hp,hq,hk,h] using [subst_prime,subst_halfRank,subst_isoCount,subst_inst2,subst_active]
    rw [show ∀ (i y : PTm (n+1)), inst2 (one : PTm 2) i y = one by simp [inst2]]
    exact prefix_on _ _ hp hq hk h hj

#print axioms flags_at
#print axioms prefix_on
#print axioms suffix_off
#print axioms exact_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
