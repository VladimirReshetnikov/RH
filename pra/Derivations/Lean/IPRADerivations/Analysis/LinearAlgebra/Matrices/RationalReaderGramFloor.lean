import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantGramMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyFullRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # A lower bound on the Gram determinant after charging a reader

If J R = I and c J is p-integral, clear R B by K. Then B (c K) is
p-integral. Its Gram determinant accounts for the signed valuation of c
once per column and for the determinant of K only once before squaring.
This separates a change of coordinates from the local index of R B.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalFullRankSolver (fullColumns gram_of_rank)
open RationalGreedySubspaceSelection (greedyBasis greedyRank)
open RationalIndependentColumns (greedy_full)
open RationalLocalInversion (scaleMat scaleMat_mul_left determinant_scaleMat)
open RationalLocalOptimalCarry (integralRect_transpose transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram_symmetric)
open RationalMatrixValuation (optimalScale integral_optimalScale optimalScale_value measured_prefix)
open RationalPrimeValuation (nonzero value value_multiply value_power congr_value)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m L r B R J K c : PTm n}

theorem gram_nonzero (rank : Γ ⊢[PRAAx] fullColumns B m r) :
    Γ ⊢[PRAAx] nonzero (determinant (matMul (transpose B m r) B r m r) r) := by
  have sym := RationalIdentityMetric.sym (Γ := Γ) m
  have pos := gram_of_rank _ _ _ _ sym (RationalIdentityMetric.pivots m) rank
  have nz := symmetric_positive_nonzero _ _ (metricGram_symmetric _ _ _ _ sym) pos
  exact nonzero_of_rationalEq nz (determinant_congr_matEq _ _ _
    (matMul_congr_left _ _ _ _ (matEq_symm (matMul_id_right _ _ _))))

theorem gram_floor_of_clear (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns B m r) (nz : Γ ⊢[PRAAx] nonzero (determinant K r))
    (cleared : Γ ⊢[PRAAx] integralRect p (matMul B K m r r) m r) :
    let q := determinant (matMul (transpose B m r) B r m r) r
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p q + ZT.ofNat two * value p (determinant K r)) := by
  intro q
  let H := matMul (transpose B m r) B r m r
  let T := matMul B K m r r
  let X := transpose K r r
  have eq : Γ ⊢[PRAAx] matEq (matMul (transpose T m r) T r m r) (gramMatrix H K r) r r := by
    refine matEq_trans (matMul_congr_left T r m r (transpose_matMul B K m r r)) ?_
    refine matEq_trans (matEq_symm (matMul_assoc _ B K r m r r)) ?_
    refine matEq_trans (matMul_congr_left K r r r (matMul_assoc X _ B r r m r)) ?_
    exact matEq_trans (matMul_congr_left K r r r (matEq_matMul_product X H r))
      (matEq_matMul_product _ K r)
  have g := gram_matrix_value p H K r hp (gram_nonzero rank) nz
  have v := congr_value p _ _ hp g.andE₁ (determinant_congr_matEq _ _ _ eq)
  have floor := integral_nonnegative p _ _ hp (integralMatrix_of_integralRect
    (integralRect_matMul _ _ _ _ _ _ hp (integralRect_transpose _ _ _ _ cleared) cleared))
  exact RationalPrimeValuationOrder.zle_congr (ZT.derive rfl)
    (ZT.derive ((ZT.toZ_eq v.andE₂).trans (ZT.toZ_eq g.andE₂))) floor

theorem scaled_gram_floor (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (rank : Γ ⊢[PRAAx] fullColumns B m r) (nc : Γ ⊢[PRAAx] nonzero c)
    (reader : Γ ⊢[PRAAx] integralRect p (scaleMat c J m L) m L) :
    let q := determinant (matMul (transpose B m r) B r m r) r
    let e := clearCost p (matMul R B L m r) L r
    Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (value p q + ZT.ofNat two * (ZT.ofNat r * value p c + ZT.ofNat e)) := by
  intro q e
  let T := matMul R B L m r
  let D := colClearMat p T L r
  have h := integralRect_congr_matEq p _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_symm (matMul_assoc R B D L m r r)) (colClearMat_clears p T L r hp)
  have cleared := integralRect_congr_matEq p _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (scaleMat_mul_left c B D m r r) (measured_prefix hp inv reader h)
  have d := colClearMat_det_val p T L r hp
  have pow := value_power p c r hp nc
  have mul := value_multiply p _ _ hp pow.andE₁ d.andE₁
  have det := congr_value p _ _ hp mul.andE₁ (determinant_scaleMat c D r)
  have floor := gram_floor_of_clear hp rank det.andE₁ cleared
  refine RationalPrimeValuationOrder.zle_congr (ZT.derive rfl) (ZT.derive ?_) floor
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq det.andE₂,ZT.toZ_eq mul.andE₂,
    ZT.toZ_eq pow.andE₂,ZT.toZ_eq d.andE₂]
  rfl

theorem reader_gram_floor (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (rank : Γ ⊢[PRAAx] fullColumns B m r) :
    let q := determinant (matMul (transpose B m r) B r m r) r
    let e := clearCost p (matMul R B L m r) L r
    Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (value p q + ZT.ofNat two * (ZT.ofNat r * value p (optimalScale p J m L) + ZT.ofNat e)) :=
  scaled_gram_floor hp inv rank (optimalScale_value _ _ _ hp).andE₁ (integral_optimalScale _ _ _ hp)

theorem greedy_gram_floor {U : PTm 2} {G N k y a : PTm n} (j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (tests : Γ ⊢[PRAAx] localBudget U p R L N m k y a) :
    let B := greedyBasis U G N m k y j
    let r := greedyRank U G N m k y j
    let q := determinant (matMul (transpose B m r) B r m r) r
    Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (value p q + ZT.ofNat two * (ZT.ofNat r * value p (optimalScale p J m L) + ZT.ofNat (j*a))) := by
  intro B r q
  have bound := (greedy_cost _ _ _ _ _ _ _ _ _ _ j hp sym piv hN tests).andE₂
  have floor := reader_gram_floor hp inv (greedy_full U G N m k y j sym piv)
  dsimp only [B,r,q] at floor ⊢
  ipra_zle zsl floor + 𝔞 two * sl bound

#print axioms greedy_gram_floor
#print axioms gram_nonzero
#print axioms gram_floor_of_clear
#print axioms scaled_gram_floor
#print axioms reader_gram_floor

end LeanProofs.IPRA.Analysis.RationalLocalClearing
