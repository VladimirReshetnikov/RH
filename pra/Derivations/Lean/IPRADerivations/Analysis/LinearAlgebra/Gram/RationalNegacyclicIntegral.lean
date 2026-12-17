import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTail
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicTables
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralBasisTrace

/-! # Integrality of the signed multiplication and conjugation tables -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix integerRow)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_at integer_identity
  integer_neg)
open RationalKernelTail (integer_submatrix)
open RationalStarAlgebraTraceForm (stdCol)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i h : PTm n}

theorem integer_standard (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] integerRect (stdCol h i) h one :=
  integer_submatrix (le_congr (zero_add h).eqSymm (.eqRefl h) (le_refl h))
    (le_congr (succ_eq_add_one i) (.eqRefl h) hi) (integer_identity h)

theorem integer_power (t : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] integerRect (power h t) h one := by
  have valid := integer_standard (div_mod_at (x := t) (Common.pos_of_one_le hh)).andE₂
  unfold power signed
  ipra_rcases par_cases (quo t h) as even | odd with [valid]
  · ipra_rw [sel_zero even] using [subst_integerRect]
    exact valid
  · ipra_rw [sel_one odd] using [subst_integerRect]
    exact integer_neg valid

theorem integer_shift (h t : PTm n) :
    Γ ⊢[PRAAx] integerMatrix (shiftMatrix h t) h := by
  unfold integerMatrix integerRow
  ipra_enter [hi,hj] using [subst_cell,subst_denominatorOf,subst_shiftMatrix]
  ipra_scope [_,_] sh _
  ipra_rw [shift_at (sh t) hi hj] using [subst_denominatorOf]
  exact integer_at (integer_power _ (lt_of_le_of_lt (zero_le _) hi)) hi (le_refl one)

theorem integer_basis (h : PTm n) : Γ ⊢[PRAAx] integerBasis (basis h) h := by
  unfold integerBasis
  ipra_enter [hi] using [subst_integerMatrix,subst_entry,subst_basis]
  ipra_rw [basis_at hi] using [subst_integerMatrix]
  exact integer_shift _ _

theorem integer_conjugation (h : PTm n) :
    Γ ⊢[PRAAx] integerMatrix (conjugation h) h := by
  unfold integerMatrix integerRow
  ipra_enter [hi,hj] using [subst_cell,subst_denominatorOf,subst_conjugation]
  ipra_rw [reflect_at hi hj] using [subst_denominatorOf]
  exact integer_at (integer_power _ (lt_of_le_of_lt (zero_le _) hi)) hi (le_refl one)

#print axioms integer_basis
#print axioms integer_conjugation

end LeanProofs.IPRA.Analysis.RationalNegacyclic
