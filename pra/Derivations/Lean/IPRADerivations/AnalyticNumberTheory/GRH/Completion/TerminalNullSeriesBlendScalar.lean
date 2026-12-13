import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendTranspose

/-! The scalar of an output record is exactly the sum of the
matching scalars, including a class with total zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (subst_sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero select_one)
open TerminalJetExponential (add_zero_right multiply_zero_left multiply_zero_right)
open RationalAlgebra (add_congr add_commutative)
open RationalFiniteSum (sum_well_formed)
open RationalDeterminantPrimeIntegral (integral subst_integral)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem collected_scalar_at (A T k : PTm n) (hk : Γ ⊢[PRAAx] lt k (keyCount A T)) :
    Γ ⊢[PRAAx] powerScalar (entry (collectedTable A T) k) ≐ collectedScalar A T k := by
  ipra_rw [collected_at A T k hk] using [subst_powerScalar]
  ipra_cases (eq_or_ne (collectedScalar A T k) scalarZero) as [z,nz]
  · ipra_rw [collected_zero A T k z] using [subst_powerScalar]
    exact (pack_scalar _ _ _ _ _ _).eqTrans z.eqSymm
  exact reweight_scalar _ _ _ (collected_nonzero _ _ _ nz)

theorem scalar_at_key (p A T i k : PTm n) (e : Γ ⊢[PRAAx] recordKey (entry A i) ≐ k)
    (h : Γ ⊢[PRAAx] integral p (collectedScalar A T (recordKey (entry A i)))) :
    Γ ⊢[PRAAx] integral p (collectedScalar A T k) := by
  ipra_rw [e] at h using [subst_collectedScalar,subst_integral]
  exact h

#print axioms collected_scalar_at
#print axioms scalar_at_key

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
