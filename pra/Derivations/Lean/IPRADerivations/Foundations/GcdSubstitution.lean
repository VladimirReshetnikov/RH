import IPRADerivations.Core.Gcd

/-! # Substitution through the two inputs of the Euclidean algorithm -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GcdSubstitution

open_ipra

theorem subst_gcd {n r : ℕ} (σ : Fin n → PTm r) (a b : PTm n) :
    Syn.subst σ (gcd a b) = gcd (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [gcd, subst_ex2, ConciseIPRA.PTm.subst_succ]

#print axioms subst_gcd

end LeanProofs.IPRA.Foundations.GcdSubstitution
