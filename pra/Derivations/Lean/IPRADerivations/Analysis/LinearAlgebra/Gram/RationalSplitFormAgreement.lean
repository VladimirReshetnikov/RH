import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Changing the middle and lower blocks by matrix equality -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B J K d p t : PTm n}

theorem form_congr_columns (G R : PTm n)
    (mid : Γ ⊢[PRAAx] matEq A B d t) (low : Γ ⊢[PRAAx] matEq J K p t) :
    Γ ⊢[PRAAx] matEq (form G R A J p d t) (form G R B K p d t) t t :=
  matAdd_congr_matEq (matAdd_congr_matEq (matMul_congr_right _ t p t low)
    (matMul_congr_left R t p t (transpose_congr_matEq low)))
    (metricGram_congr_matEq (matEq_refl G d d) mid)

#print axioms form_congr_columns

end LeanProofs.IPRA.Analysis.RationalSplitColumn
