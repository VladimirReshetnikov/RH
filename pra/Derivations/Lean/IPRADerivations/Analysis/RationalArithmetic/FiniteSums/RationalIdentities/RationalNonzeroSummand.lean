import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNonzeroSummand
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # Locate a rationally nonzero term of a nonzero sum

Search after embedding in the Gaussian rationals. The embedding
normalizes the input, so a noncanonical zero is skipped. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open GaussianRationalNonzeroSummand (firstNonzero subst_firstNonzero first_nonzero_of_sum)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (embed embed_eq_iff scalarZero subst_embed embed_zero)
open RationalGaussianRealPart (embedBody embed_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def witness (F : PTm 2) (N x : PTm n) := firstNonzero (embedBody F) N x

ipra_subst witness [subst_firstNonzero]

theorem witness_nonzero {F : PTm 2} {N x : PTm n}
    (nz : Γ ⊢[PRAAx] neg (rationalEq (sum F N x) scalarZero)) :
    let i := witness F N x
    Γ ⊢[PRAAx] lt i N ⋏ neg (rationalEq (inst2 F i x) scalarZero) := by
  intro i
  have h := first_nonzero_of_sum (Γ := Γ) (embedBody F) N x
    (.impI (nz.wk.impE ((embed_eq_iff _ _).iffMp ((embed_sum F N x).eqTrans
      (Prf.hyp0.eqTrans embed_zero.eqSymm)))))
  refine .andI h.andE₁ (.impI (h.andE₂.wk.impE ?_))
  have inst : inst2 (embedBody F) i x = embed (inst2 F i x) := subst_embed _ _
  rw [show firstNonzero (embedBody F) N x = i from rfl,inst]
  exact ((embed_eq_iff _ _).iffMpr Prf.hyp0).eqTrans embed_zero

#print axioms witness_nonzero

end LeanProofs.IPRA.Analysis.RationalFiniteSum
