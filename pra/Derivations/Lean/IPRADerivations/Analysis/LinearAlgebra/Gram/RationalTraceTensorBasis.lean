import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTopUnit

/-! # Compute the integral multiplication table in a tensor basis -/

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

private def productBody : PTm 2 :=
  let E := fstT (fstT (var 1))
  let F := sndT (fstT (var 1))
  let h := fstT (sndT (var 1))
  let k := sndT (sndT (var 1))
  matKron (entry E (quo (var 0) k)) (entry F (rem (var 0) k)) h h k k

def tensorBasis (E F h k : PTm n) :=
  sequence productBody (h*k) (pairT (pairT E F) (pairT h k))

ipra_subst tensorBasis [subst_sequence,subst_pairT]

theorem tensorBasis_at (E F : PTm n) (hi : Γ ⊢[PRAAx] lt i (h*k)) :
    Γ ⊢[PRAAx] entry (tensorBasis E F h k) i ≐
      matKron (entry E (quo i k)) (entry F (rem i k)) h h k k := by
  refine (sequence_decode productBody hi).eqTrans ?_
  simp only [inst2,productBody,subst_matKron,subst_entry,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair (pairT E F) (pairT h k),snd_pair (pairT E F) (pairT h k),
    fst_pair E F,snd_pair E F,fst_pair h k,snd_pair h k] using
    [subst_matKron,subst_entry,subst_ap2,subst_fstT,subst_sndT]

theorem tensor_integral (a : Γ ⊢[PRAAx] integerBasis E h) (b : Γ ⊢[PRAAx] integerBasis F k) :
    Γ ⊢[PRAAx] integerBasis (tensorBasis E F h k) (h*k) := by
  unfold integerBasis
  ipra_enter [hi] with [a,b] using [subst_integerMatrix,subst_entry,subst_tensorBasis,subst_integerBasis]
  ipra_rw [tensorBasis_at _ _ hi] using [subst_integerMatrix]
  exact integer_kron (integerBasis_at a (kron_quo_lt hi))
    (integerBasis_at b (div_mod_at (lt_factor_right hi)).andE₂)

#print axioms tensorBasis_at
#print axioms tensor_integral

end LeanProofs.IPRA.Analysis.RationalMetricGraph
