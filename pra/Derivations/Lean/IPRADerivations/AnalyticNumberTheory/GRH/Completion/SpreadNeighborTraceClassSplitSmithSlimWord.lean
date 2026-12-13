import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimReduced
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimExact

/-! Compute a rank label from the imaginary coefficient of a reduced
CM word. All target isometry indices have distinct words. -/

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





open Denominator (unscale_both)

def code (s e p q k t : PTm n) :=
  smallWord s e p q k (forward s e p zero q k t)

def readMatrix (s e q w : PTm n) :=
  transform s e (readB q (halfRank s e) w)

def label (s e q w : PTm n) := markedCount (halfRank s e) (readMatrix s e q w)

ipra_subst code [subst_smallWord,subst_forward]
ipra_subst readMatrix [subst_transform,subst_readB,subst_halfRank]
ipra_subst label [subst_markedCount,subst_readMatrix,subst_halfRank]

theorem weight_congr (h : Γ ⊢[PRAAx] same A B u u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] weight A u j ≐ weight B u j := by
  unfold weight
  apply sum_congr_bounded
  ipra_enter [hi] with [h,hj] using [subst_inst2,subst_same]
  exact (col_at _ _ _).eqTrans ((size_congr (read h hi hj)).eqTrans (col_at _ _ _).eqSymm)

theorem flags_congr (h : Γ ⊢[PRAAx] same A B u u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] inst2 flags j (pairT A u) ≐ inst2 flags j (pairT B u) := by
  refine (flags_at _ _ _).eqTrans (Prf.eqTrans ?_ (flags_at _ _ _).eqSymm)
  ipra_rw [weight_congr h hj] using [LeanProofs.IPRA.Signum.sg]

theorem count_congr (h : Γ ⊢[PRAAx] same A B u u) :
    Γ ⊢[PRAAx] markedCount u A ≐ markedCount u B := by
  unfold markedCount
  apply sum_congr_bounded
  ipra_enter [hj] with [h] using [subst_inst2,subst_same]
  exact flags_congr h hj

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
  (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (h : Γ ⊢[PRAAx] lt t (isoCount s e p zero q k))
include hp hq hk h

theorem code_matrix : Γ ⊢[PRAAx] same (readMatrix s e q (code s e p q k t))
    (active s e p q k t) (halfRank s e) (halfRank s e) :=
  post _ _ (small_decode s e p (prime_pos hq) hk (iso_sound s e hp (zero_le _) hq hk h).andE₁).andE₂.andE₁

theorem code_label : Γ ⊢[PRAAx] label s e q (code s e p q k t) ≐ k :=
  (count_congr (code_matrix s e hp hq hk h)).eqTrans (exact_support s e hp hq hk h)

theorem code_unique (g : Γ ⊢[PRAAx] lt j (isoCount s e p zero q k))
    (d : Γ ⊢[PRAAx] code s e p q k t ≐ code s e p q k j) : Γ ⊢[PRAAx] t ≐ j := by
  have a := (iso_sound s e hp (zero_le _) hq hk h).andE₁
  have b := (iso_sound s e hp (zero_le _) hq hk g).andE₁
  have r := (small_decode s e p (prime_pos hq) hk a).andE₁
  unfold code at d
  ipra_rw [d] at r using [subst_same,subst_pairOf]
  have e' := unscale_both (prime_pos hq) (rightMap_canonical _ _ _ _ _) (rightMap_canonical _ _ _ _ _)
    (chain r (flip (small_decode s e p (prime_pos hq) hk b).andE₁))
  have x := (inverse_transition s e (prime_pos hp) (zero_le _)).andE₂
  have y := (inverse_transition s e (prime_pos hq) hk).andE₂
  exact iso_unique s e hp (zero_le _) hq hk h g
    (chain (flip (transport_roundtrip x y (integer_canonical a.andE₁)))
      (chain (transport_mid _ _ e') (transport_roundtrip x y (integer_canonical b.andE₁))))

#print axioms weight_congr
#print axioms flags_congr
#print axioms count_congr
#print axioms code_matrix
#print axioms code_label
#print axioms code_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
