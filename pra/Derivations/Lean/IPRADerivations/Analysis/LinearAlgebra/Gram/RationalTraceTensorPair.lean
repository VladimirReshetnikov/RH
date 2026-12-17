import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorBasis

/-! # Factor every coefficient pairing of a tensor order -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integerBasis subst_integerBasis integerBasis_at integer_kron)
open RationalKroneckerProduct (matKron subst_matKron matKron_at kron_quo_lt lt_factor_right kron_lt_mul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F h k i j t u : PTm n}

theorem tensor_cell (E F : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hu : Γ ⊢[PRAAx] lt u k)
    (hi : Γ ⊢[PRAAx] lt i (h*k)) (hj : Γ ⊢[PRAAx] lt j (h*k)) :
    Γ ⊢[PRAAx] cell (coefficientPair (tensorBasis E F h k) (k*t+u) (h*k)) i j ≐
      cell (matKron (coefficientPair E t h) (coefficientPair F u k) h h k k) i j := by
  have qr := div_mod_unique_at (lt_factor_right hi) (.eqRefl (k*t+u)) hu
  refine (coefficientPair_at _ _ _ i j hi hj).eqTrans ?_
  ipra_rw [tensorBasis_at E F hi] using [subst_cell]
  refine (matKron_at _ _ _ _ _ _ _ _ (kron_lt_mul ht hu) hj).eqTrans
    (Prf.eqTrans ?_ (matKron_at _ _ _ _ _ _ i j hi hj).eqSymm)
  apply multiply_congr
  · ipra_rw [qr.andE₁] using [subst_cell]
    exact (coefficientPair_at E t h _ _ (kron_quo_lt hi) (kron_quo_lt hj)).eqSymm
  · ipra_rw [qr.andE₂] using [subst_cell]
    exact (coefficientPair_at F u k _ _
      (div_mod_at (lt_factor_right hi)).andE₂ (div_mod_at (lt_factor_right hj)).andE₂).eqSymm

theorem tensor_pairing (E F : PTm n) (ht : Γ ⊢[PRAAx] lt t h) (hu : Γ ⊢[PRAAx] lt u k) :
    Γ ⊢[PRAAx] matEq (coefficientPair (tensorBasis E F h k) (k*t+u) (h*k))
      (matKron (coefficientPair E t h) (coefficientPair F u k) h h k k) (h*k) (h*k) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [ht,hu] using [subst_rationalEq,subst_cell,subst_coefficientPair,
    subst_tensorBasis,subst_matKron]
  exact rationalEq_of_eq (tensor_cell _ _ ht hu hi hj)

theorem tensor_top (hh : Γ ⊢[PRAAx] le one h) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] unitTop E h) (b : Γ ⊢[PRAAx] unitTop F k) :
    Γ ⊢[PRAAx] unitTop (tensorBasis E F h k) (h*k) := by
  have h₁ := Common.pos_of_one_le hh
  have k₁ := Common.pos_of_one_le hk
  have size : Γ ⊢[PRAAx] pred (h*k) ≐ k*pred h+pred k := by
    have split : Γ ⊢[PRAAx] h*k ≐ succ (k*pred h+pred k) := by
      exact (congrMul h₁ (.eqRefl k)).eqTrans ((succ_mul _ _).eqTrans
        ((congrAdd (mul_comm _ _) k₁).eqTrans (add_succ _ _)))
    exact (congrPred split).eqTrans (pred_succ _)
  apply unitTop_of_tensor a b
  ipra_rw [size] using [subst_matEq,subst_coefficientPair]
  exact tensor_pairing E F (Common.pred_lt h₁) (Common.pred_lt k₁)

#print axioms tensor_pairing
#print axioms tensor_top

end LeanProofs.IPRA.Analysis.RationalMetricGraph
