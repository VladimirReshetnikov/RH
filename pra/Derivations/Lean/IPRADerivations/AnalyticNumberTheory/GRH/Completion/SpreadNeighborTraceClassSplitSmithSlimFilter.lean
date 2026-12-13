import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimWord

/-! Retain both CM trace equations and the initial-segment condition
on the nonzero columns, without computing any neighbor isometries. -/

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





open SpreadCodedTraceFamily (matZero okPull0 okPull1 subst_matZero subst_okPull0 subst_okPull1)

def occupied (s e q w k : PTm n) :=
  ap2 (sumF flags) k (pairT (readMatrix s e q w) (halfRank s e))

def traceBits (s e q w : PTm n) :=
  let W := halfRank s e
  let C := residual s e
  let Z := matZero W W
  let A := readA q W w
  let B := readB q W w
  pairT (sameBit (okPull0 C Z A B W) (clearMap C (q*q) W) W W)
    (sameBit (okPull1 C Z A B W) Z W W)

def hit (s e q w : PTm n) :=
  let k := label s e q w
  eqb (pairT (traceBits s e q w) (occupied s e q w k)) (pairT (pairT one one) k)

ipra_subst occupied [subst_ap2,subst_readMatrix,subst_halfRank]
ipra_subst traceBits [subst_sameBit,subst_okPull0,subst_okPull1,subst_clearMap,subst_matZero,
  subst_halfRank,subst_residual,subst_readA,subst_readB]
ipra_subst hit [subst_eqb,subst_traceBits,subst_occupied,subst_label]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
  (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (h : Γ ⊢[PRAAx] lt t (isoCount s e p zero q k))
include hp hq hk h

theorem filled : Γ ⊢[PRAAx] occupied s e q (code s e p q k t) k ≐ k := by
  refine Prf.eqTrans ?_ (sum_one_body k zero)
  unfold occupied
  apply sum_congr_bounded
  ipra_enter [hj] with [hp,hq,hk,h] using [subst_prime,subst_halfRank,subst_isoCount,
    subst_inst2,subst_readMatrix,subst_code]
  rw [show ∀ (i y : PTm (n+1)), inst2 (one : PTm 2) i y = one by simp [inst2]]
  exact (flags_congr (code_matrix _ _ hp hq hk h) (lt_of_lt_of_le hj hk)).eqTrans
    (prefix_on _ _ hp hq hk h hj)

theorem traces : Γ ⊢[PRAAx] traceBits s e q (code s e p q k t) ≐ pairT one one := by
  have a := (iso_sound s e hp (zero_le _) hq hk h).andE₁
  have f := (small_decode s e p (prime_pos hq) hk a).andE₂.andE₂
  exact congrPairT (sameBit_of_same f.andE₁) (sameBit_of_same f.andE₂)

theorem pass : Γ ⊢[PRAAx] hit s e q (code s e p q k t) ≐ one := by
  dsimp only [hit]
  ipra_rw [code_label s e hp hq hk h] using [subst_eqb,subst_occupied]
  exact eqb_of_eq (congrPairT (traces s e hp hq hk h) (filled s e hp hq hk h))

#print axioms filled
#print axioms traces
#print axioms pass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
