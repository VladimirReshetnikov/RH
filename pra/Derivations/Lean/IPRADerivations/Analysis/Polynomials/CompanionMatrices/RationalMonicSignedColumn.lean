import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSignedEntry
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnProduct

/-! # A column of a signed multiplication matrix

Multiplying a polynomial by a basis power can be done in either
order. Column k of multiplication by f is the signed matrix of
multiplication by Z^k applied to the input coefficients of f. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsIntegerScalars (denominator_congr integer_one integer_zero)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianSignedAction (row reads subst_code)
open GaussianSignedScalar (signed_balance)
open RationalPowerColumn (product_standard_at)
open RationalSignedPowerBasis (polynomial)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_diag stdCol_off)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_standard (m k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] integerRows (stdCol m k) m zero := by
  unfold integerRows
  ipra_enter [hi] with [hk] using [subst_stdCol]
  ipra_scope i sh Δ
  ipra_rcases eq_or_ne i (sh k) as e | e with [hi,hk]
  · exact integer_singleton ((denominator_congr (stdCol_diag _ _ _ hi hk e)).eqTrans integer_one)
  · exact integer_singleton ((denominator_congr (stdCol_off _ _ _ hi hk e)).eqTrans integer_zero)

theorem signed_column (f : ZB) (F m i k y : PTm n) (hf : Γ ⊢[PRAAx] integerRows F m zero)
    (len : Γ ⊢[PRAAx] length F ≐ m) (shape : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] ZT.eq (signedEntry f F m i k y)
      (ZB.dot row f m (pairT i (action F (stdCol m (slot m k)) m)) y) := by
  let G := stdCol m (slot m k)
  have a := action_integers F G m hf (integer_standard m _ (slot_range m k hk))
  have r := reads_product f F G m y (le_trans (Common.one_le_succ k) hk) len shape a
  have c := product_standard_at (polynomial f m y) len shape hi hk
  refine ZT.eq_trans ?_ (ZB.action_at row f m (action F G m) y i)
  refine signed_balance ((signed_entry f F m i k y hf hi hk).eqSymm.eqTrans (c.eqSymm.eqTrans ?_))
  ipra_specialize r at i as h with [hi] using [reads,subst_cell,subst_code,ZB.subst_val]
  exact h

#print axioms integer_standard
#print axioms signed_column

end LeanProofs.IPRA.Analysis.RationalMonicAction
