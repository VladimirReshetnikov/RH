import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorEnergy

/-! # Transfer of a squared operator bound through the row Gram matrix

For w = Bᵀv, the identity ⟨v,Bw⟩ = ‖w‖² and Cauchy–Schwarz
give ‖w‖⁴ ≤ ‖v‖² R ‖w‖². The zero case of cancellation only
requires R ≥ 0. The two rectangular matrices may have different
numbers of columns and any dimension may vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalOperator

open_ipra
open LeanProofs.IPRA.Order (zero_lt_one)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalLE rationalEq reflexive transitive rationalLE_congr eq_le)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_symm rationalEq_of_eq multiply_rationalEq_congr)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_congr_matEq)
open RationalIdentityMetric (sym pivots)
open RationalLocalInversion (scaleMat)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMatrixTranspose (transpose_matMul transpose_transpose)
open RationalNonzero (nonzero_or_rationalEq_zero)
open RationalOrderLaws (positive_of_nonzero_nonneg cancel_positive_rationalLE
  rationalLE_of_rationalEq rationalLE_mul_nonneg product_nonneg)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe loewnerLe_at
  quadForm_metricGram quadForm_scaleMat)
open RationalPositiveDefiniteInverse (bilinearForm quadForm metric_cauchy_schwarz quadForm_nonneg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B m k s R a b c d : PTm n}

/-- The identity-metric operator estimate AᵀA ≤ R I. -/
def squaredGain (A m k R : PTm n) :=
  loewnerLe (metricGram (identityMat m) A m k) (scaleMat R (identityMat k) k k) k

ipra_subst squaredGain

theorem squaredGain_at (v : PTm n) (h : Γ ⊢[PRAAx] squaredGain A m k R) :
    Γ ⊢[PRAAx] rationalLE (quadForm (identityMat m) (matMul A v m k one) m)
      (multiply R (quadForm (identityMat k) v k)) :=
  rationalLE_of_rationalEq (quadForm_metricGram _ _ _ _ _) (quadForm_scaleMat _ _ _ _)
    (loewnerLe_at (v := v) h)

theorem transpose_pair (A m k v : PTm n) :
    let w := matMul (transpose A m k) v k m one
    Γ ⊢[PRAAx] rationalEq (bilinearForm (identityMat m) v (matMul A w m k one) m)
      (quadForm (identityMat k) w k) := by
  dsimp only [quadForm,bilinearForm]
  refine matEq_at ?_ zero_lt_one zero_lt_one
  ipra_mat_mul [transpose_matMul (transpose A m k) v k m one,transpose_transpose A m k]

theorem dual_bound (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hb : Γ ⊢[PRAAx] rationalLE scalarZero b)
    (hc : Γ ⊢[PRAAx] rationalLE scalarZero c) (eq : Γ ⊢[PRAAx] rationalEq d a)
    (cs : Γ ⊢[PRAAx] rationalLE (multiply d d) (multiply b c))
    (h : Γ ⊢[PRAAx] rationalLE c (multiply R a)) :
    Γ ⊢[PRAAx] rationalLE a (multiply R b) := by
  have le := rationalLE_congr (multiply_rationalEq_congr eq eq)
    (ipra_chain [(multiply_associative b R a).eqSymm,multiply_commutative _ a,
      multiply_congr (.eqRefl a) (multiply_commutative b R)]) (transitive cs (rationalLE_mul_nonneg hb hc (reflexive b) h))
  ipra_cases (nonzero_or_rationalEq_zero a) as [nz,z] with [ha,hr,hb,le]
  · exact cancel_positive_rationalLE (positive_of_nonzero_nonneg nz ha) le
  · exact transitive (eq_le z) (product_nonneg hr hb)

theorem transpose_bound (v : PTm n) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : Γ ⊢[PRAAx] squaredGain A m k R) :
    Γ ⊢[PRAAx] rationalLE (quadForm (metricGram (identityMat k) (transpose A m k) k m) v m)
      (quadForm (scaleMat R (identityMat m) m m) v m) := by
  let w := matMul (transpose A m k) v k m one
  have cs := metric_cauchy_schwarz (identityMat m) v (matMul A w m k one) m (sym m) (pivots m) (Γ := Γ)
  have hw := quadForm_nonneg (identityMat k) w k (sym k) (pivots k) (Γ := Γ)
  exact rationalLE_of_rationalEq (rationalEq_symm (quadForm_metricGram _ _ _ _ _))
    (rationalEq_symm (quadForm_scaleMat _ _ _ _))
    (dual_bound hr hw cs.andE₁ cs.andE₂.andE₁ (transpose_pair A m k v) cs.andE₂.andE₂ (squaredGain_at w h))

theorem squaredGain_transpose (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : Γ ⊢[PRAAx] squaredGain A m k R) :
    Γ ⊢[PRAAx] squaredGain (transpose A m k) k m R := by
  unfold squaredGain loewnerLe
  ipra_enter with [hr,h] using [subst_squaredGain,subst_transpose]
  exact transpose_bound _ hr h

theorem transpose_gram (A m k : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat k) (transpose A m k) k m)
      (matMul A (transpose A m k) m k m) m m := by
  unfold metricGram
  ipra_mat_mul [transpose_transpose A m k]

theorem row_gram_bound (hr : Γ ⊢[PRAAx] rationalLE scalarZero R) (h : Γ ⊢[PRAAx] squaredGain A m k R) :
    Γ ⊢[PRAAx] loewnerLe (matMul A (transpose A m k) m k m) (scaleMat R (identityMat m) m m) m :=
  loewnerLe_congr_matEq (transpose_gram A m k) (matEq_refl _ _ _) (squaredGain_transpose hr h)

theorem squaredGain_of_row_gram_bound (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (h : Γ ⊢[PRAAx] loewnerLe (matMul A (transpose A m k) m k m) (scaleMat R (identityMat m) m m) m) :
    Γ ⊢[PRAAx] squaredGain A m k R := by
  have ht := loewnerLe_congr_matEq (matEq_symm (transpose_gram A m k)) (matEq_refl _ _ _) h
  exact loewnerLe_congr_matEq (metricGram_congr_matEq (matEq_refl _ _ _) (transpose_transpose A m k))
    (matEq_refl _ _ _) (squaredGain_transpose hr ht)

theorem squaredGain_of_row_gram (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (e : Γ ⊢[PRAAx] matEq (matMul A (transpose A m k) m k m) (matMul B (transpose B m s) m s m) m m)
    (h : Γ ⊢[PRAAx] squaredGain B m s R) : Γ ⊢[PRAAx] squaredGain A m k R :=
  squaredGain_of_row_gram_bound hr (loewnerLe_congr_matEq (matEq_symm e) (matEq_refl _ _ _)
    (row_gram_bound hr h))

theorem squaredGain_of_row_gram_le (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (e : Γ ⊢[PRAAx] loewnerLe (matMul A (transpose A m k) m k m) (matMul B (transpose B m s) m s m) m)
    (h : Γ ⊢[PRAAx] squaredGain B m s R) : Γ ⊢[PRAAx] squaredGain A m k R :=
  squaredGain_of_row_gram_bound hr (loewnerLe_trans e (row_gram_bound hr h))

#print axioms subst_squaredGain
#print axioms squaredGain_at
#print axioms transpose_pair
#print axioms dual_bound
#print axioms transpose_bound
#print axioms squaredGain_transpose
#print axioms transpose_gram
#print axioms row_gram_bound
#print axioms squaredGain_of_row_gram_bound
#print axioms squaredGain_of_row_gram
#print axioms squaredGain_of_row_gram_le

end LeanProofs.IPRA.Analysis.RationalOperator
