import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffTail

/-! The first m coupling summands read only the first m chosen
partner rows. Truncating the source table as well as the sum
therefore preserves the exact code. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open TerminalJetChain (sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem chosen_term (p N X Q c E A F J B m t i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] xiTerm p N (chosenGamma p N X Q c E A F (m+t)) J B i k ≐
      xiTerm p N (chosenGamma p N X Q c E A F m) J B i k := by
  have read := (chosen_gamma_at p N X Q c E A F _ _ (lt_of_lt_of_le hi (le_add_right m t))).eqTrans
    (chosen_gamma_at p N X Q c E A F m i hi).eqSymm
  dsimp only [xiTerm]
  ipra_rw [read] using [Analysis.RationalArithmetic.subst_multiply,
    Analysis.RationalPolynomialBuffersGaussianEmbedding.subst_padded,Analysis.RationalPolynomialPowers.subst_power]

theorem xi_prefix (p N X Q c E A F J B m t : PTm n) :
    Γ ⊢[PRAAx] xiTable p N (chosenGamma p N X Q c E A F (m+t)) J B m ≐
      xiTable p N (chosenGamma p N X Q c E A F m) J B m := by
  refine packed_vectors_eq_of_entries (succ N) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] using [subst_xiTable,subst_chosenGamma]
  refine (xi_at _ _ _ _ _ _ _ hk).eqTrans (Prf.eqTrans ?_ (xi_at _ _ _ _ _ _ _ hk).eqSymm)
  apply sum_eq xiBody xiBody
  ipra_enter [hi] using [subst_xiData,subst_chosenGamma]
  refine (xi_body_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (xi_body_at _ _ _ _ _ _ _).eqSymm)
  exact chosen_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi

#print axioms xi_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
