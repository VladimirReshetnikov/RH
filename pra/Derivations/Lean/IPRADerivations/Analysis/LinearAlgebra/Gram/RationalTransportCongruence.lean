import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFiniteTransport

/-! # Rational equality of transport witnesses

Changing the matrix code changes the cutoff for testing integrality.
Recover integrality at arbitrary primes before checking the new code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (subst_val)
open RationalBlockAlgebraDeterminant (isBlockAlgMat_congr_matEq)
open RationalGramPullback (metricGram_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation (subst_modAt eqAt transAt)
open RationalNonzero (nonzero_of_rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L : PTm 2} {E a H U h p m D K γ δ t u : PTm n}

theorem regular_congr (eq : Γ ⊢[PRAAx] matEq γ δ (U*h) (U*h))
    (f : Γ ⊢[PRAAx] regularGL E a U h γ) : Γ ⊢[PRAAx] regularGL E a U h δ :=
  .andI (isBlockAlgMat_congr_matEq eq f.andE₁)
    (nonzero_of_rationalEq f.andE₂ (determinant_congr_matEq _ _ _ (matEq_symm eq)))

theorem isometry_congr (eq : Γ ⊢[PRAAx] matEq γ δ (U*h) (U*h))
    (f : Γ ⊢[PRAAx] isometry E a H U h γ) : Γ ⊢[PRAAx] isometry E a H U h δ :=
  .andI (regular_congr eq f.andE₁)
    (matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (matEq_symm eq)) f.andE₂)

theorem change_congr (eq : Γ ⊢[PRAAx] matEq γ δ m m) :
    Γ ⊢[PRAAx] matEq (changeAt L p m D γ t u) (changeAt L p m D δ t u) m m :=
  matMul_congr_left _ m m m (matMul_congr_right _ m m m eq)

theorem sends_congr (eq : Γ ⊢[PRAAx] matEq γ δ (U*h) (U*h))
    (f : Γ ⊢[PRAAx] sends L E a H U h D K γ t u) :
    Γ ⊢[PRAAx] sends L E a H U h D K δ t u := by
  refine .andI (isometry_congr eq f.andE₁) (.andI ?_ ?_)
  · unfold integralThrough
    ipra_enter [_le,hp] with [eq,f] using [subst_matEq,subst_sends,subst_prime,
      subst_integralRect,subst_changeAt]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (change_congr (matEq_symm eq)) (change_integral f.andE₂.andE₁ hp)
  unfold principalChange
  ipra_enter [leK,hp] with [eq,f] using [subst_matEq,subst_sends,subst_prime,
    subst_modAt,subst_val,subst_changeAt,subst_identityMat]
  exact transAt hp (eqAt hp (change_congr (matEq_symm eq))) (principal_change_at f.andE₂.andE₂ hp leK)

#print axioms regular_congr
#print axioms isometry_congr
#print axioms change_congr
#print axioms sends_congr

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
