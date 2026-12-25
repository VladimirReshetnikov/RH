import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasePowers
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.TotientCorollaries

/-! # Reading the last column of multiplication by X

For degree h greater than one, the last input power is X^(h-1).
The resulting column is the reduction of X^h, still within the
first period of the reduction table. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction (reduction)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open LeanProofs.IPRA.AnalyticNumberTheory.TotientCorollaries (phi_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalGaussianEmbedding (embed embed_congr embed_equal)
open RationalMatrixAlgebra (matMul matEq_at)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P t : PTm n}

def lastPower (P : PTm n) :=
  matMul (entry (baseTable P) one) (stdCol (phi P) (pred (phi P))) (phi P) (phi P) one

ipra_subst lastPower [RationalMatrixAlgebra.subst_matMul,Foundations.MasterCertificate.subst_entry,
  subst_baseTable,RationalStarAlgebraTraceForm.subst_stdCol,phi,PTm.subst_pred]

theorem lastPower_at (hd : Γ ⊢[PRAAx] lt one (phi P)) (ht : Γ ⊢[PRAAx] lt t (phi P)) :
    Γ ⊢[PRAAx] embed (cell (lastPower P) t zero) ≐ cell (reduction P) t (phi P) := by
  let h := phi P
  let C := entry (baseTable P) one
  have hP := le_trans (Common.one_le_succ one) (le_trans hd (phi_le_self P))
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ one) hd)
  have hj : Γ ⊢[PRAAx] lt (pred h) h := Order.le_of_eq pos.eqSymm
  have e : Γ ⊢[PRAAx] one + pred h ≐ h := Prf.eqTrans (by ipra_ring) pos.eqSymm
  have hit := lt_congr e.eqSymm (.eqRefl _) (phi_lt (le_trans hd (phi_le_self P)))
  have read := op_basis_reduction hP hd hj ht hit
  ipra_rw [e] at read using [GaussianPolynomialDeterminantTerms.subst_cell]
  exact ipra_chain Prf.eqTrans [
    embed_equal _ _ (matEq_at (matMul_stdCol C h h (pred h) hj) ht (le_refl one)),
    embed_congr (colOfMat_at C (pred h) h t ht),
    embed_equal _ _ (matEq_at (base_operator hP hd) ht hj), read]

#print axioms subst_lastPower
#print axioms lastPower_at

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
