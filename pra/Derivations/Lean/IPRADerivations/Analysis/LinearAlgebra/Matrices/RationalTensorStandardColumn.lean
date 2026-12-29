import IPRADerivations.Core.BlockSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorUnit

/-! # Standard columns in tensor order

The first coordinate selects a block and the second selects a column
within it. A bound on the combined index suffices to recover both
coordinates, including the positivity needed for the division. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalKroneckerProduct (matKron subst_matKron kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMetricGraph (tensor_standard)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b r t i : PTm n}

theorem tensorIndex_parts (hi : Γ ⊢[PRAAx] lt i (a*b)) :
    Γ ⊢[PRAAx] lt (quo i b) a ⋏ lt (rem i b) b ⋏ i ≐ quo i b*b + rem i b := by
  have qr := div_mod_at (x := i) (lt_factor_right hi)
  exact .andI (kron_quo_lt hi) (.andI qr.andE₂ (qr.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))))

theorem matKron_stdCol (hr : Γ ⊢[PRAAx] lt r a) (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] matEq (matKron (stdCol a r) (stdCol b t) a one b one)
      (stdCol (a*b) (r*b+t)) (a*b) one := by
  have hi := Order.mul_add_lt_mul hr ht
  have qr := BlockSum.qr_block (i := r) (lt_factor_right hi) ht
  have e := tensor_standard hi
  ipra_rw [qr.andE₁,qr.andE₂] at e using [subst_matEq,subst_matKron,subst_stdCol]
  exact e

#print axioms tensorIndex_parts
#print axioms matKron_stdCol

end LeanProofs.IPRA.Analysis.RationalTensorPower
