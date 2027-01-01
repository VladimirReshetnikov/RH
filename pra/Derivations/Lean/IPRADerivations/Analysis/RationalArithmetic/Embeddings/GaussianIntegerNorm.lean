import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegerMagnitude
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalAbsoluteEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Reading the one-norm of an integer cell -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianIntegerCell

open_ipra
open GaussianRationalL1 (qL1 qL1_represents qL1_guard)
open RationalGaussianEmbedding (norm_native)
open RationalSignedInteger (natCode natCode_congr code_of_value normalize_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n}

theorem qL1_eq_natCode (hq : Γ ⊢[PRAAx] isIntCell q) :
    Γ ⊢[PRAAx] qL1 q ≐ natCode (mag q) := by
  have rep := qL1_represents _ _ _ (le_refl one) (isIntCell_represents_native hq)
  exact (code_of_value (qL1_guard _) rep).eqTrans
    ((normalize_one _).eqSymm.eqTrans (natCode_congr (norm_native _)))

#print axioms qL1_eq_natCode

end LeanProofs.IPRA.Analysis.GaussianIntegerCell
