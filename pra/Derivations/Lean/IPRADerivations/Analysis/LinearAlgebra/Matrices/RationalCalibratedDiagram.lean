import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledForm

/-! # A common step factor counted once in both kinds of volumes

The commuting triangle uses q S_i at step i. The separate comparison
uses B_i (A_i q S_i). Thus the residual scalar of the volume diagram
is just the strict triangle product, with no extra power of q. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalChainVolume (Diagram normalizedEntries scalar)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_recode rationalEq_symm
  multiply_one_right multiply_recode_left divide_of_product subst_divide)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLiftChainExchange (triangleRegular detBody triProd)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLocalInversion (scaleMat_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (value_one nonzero_of_rationalEq)
open RationalProductValues (regular)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private scalar_one_power from IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramColumnHadamard

variable {n : ℕ} {Γ : List (Fm PTm n)} {S A B : PTm 2} {C : PTm 3}
  {d H : PTm 1} {m x : PTm n}

def calibrated (S : PTm 2) (C : PTm 3) (d H : PTm 1) (A B : PTm 2) (q : PTm 1) : Diagram :=
  let R := steps (common q) S d
  ⟨triangle R C d H,C,d,A,R,comparison A S B d q,B⟩

theorem calibrated_entries (A S B : PTm 2) (d q : PTm 1) (m x : PTm n) :
    Γ ⊢[PRAAx] normalizedEntries A (steps (common q) S d) (comparison A S B d q)
      B d scalarOne m x := by
  unfold normalizedEntries
  ipra_enter [_hi] using [subst_scalarOne,subst_readAt]
  rw [comparison_at,steps_at,common_at]
  refine matMul_congr_right _ _ _ _ (matEq_symm (matEq_trans (scaleMat_scaleMat _ _ _ _ _) ?_))
  exact scaleMat_congr_matEq (rationalEq_of_eq
    ((multiply_congr (multiply_one_right _) (.eqRefl _)).eqTrans (multiply_recode_left _ _)))
      (matEq_refl _ _ _)

theorem calibrated_tests (q : PTm 1) (s : Γ ⊢[PRAAx] commuting S d m x)
    (h : Γ ⊢[PRAAx] nonzero (determinant (readAt H x) (readAt d x)))
    (a : Γ ⊢[PRAAx] regular A m x) (b : Γ ⊢[PRAAx] regular (detBody B d) m x)
    (c : Γ ⊢[PRAAx] triangleRegular C m x) :
    Γ ⊢[PRAAx] (calibrated S C d H A B q).tests (readAt d x)
      (identityMat (readAt d x)) scalarOne m x := by
  have comm := commuting_steps (common q) s
  have nz := nonzero_of_rationalEq h (determinant_congr_matEq _ _ _
    (RationalLiftChainExchange.metricGram_id_basis (readAt H x) (readAt d x)))
  exact .andI (.eqRefl _) (.andI (valid C H comm) (.andI (invariant_full _ _ _ _ _ _)
    (.andI nz (.andI a (.andI b (.andI (calibrated_entries _ _ _ _ _ _ _)
      (.andI (square_prices _ _ _ _ _ _) (.andI c (value_one two prime_two).andE₁))))))))

theorem calibrated_scalar (C : PTm 3) (m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (scalar C scalarOne m x) (triProd C zero m x) := by
  unfold scalar
  ipra_rw [scalar_one_power] using [subst_divide,RationalArgmin.subst_rationalEq]
  exact divide_of_product (value_one two prime_two).andE₁
    (rationalEq_symm (rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)))

#print axioms calibrated_entries
#print axioms calibrated_tests
#print axioms calibrated_scalar

end LeanProofs.IPRA.Analysis.RationalPulledMetric
