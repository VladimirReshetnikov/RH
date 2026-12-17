import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicPairing

/-! # Bounded trace orders for the prime-power cyclotomic algebras -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBorderScale (subst_border)
open RationalDeterminantOrder (primeForm subst_allOnes subst_augmented)
open RationalDivision (rationalEq_of_eq rationalEq_trans subst_subtract)
open RationalKroneckerProduct (subst_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_matSub)
open RationalMetricGraph (boundedOrder)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s m : PTm n}

ipra_subst metric [subst_matKron,primeForm,subst_matSub,subst_border,subst_allOnes]
ipra_subst frame [subst_matKron,subst_augmented,subst_identityMat]

theorem trace_metric (hs : Γ ⊢[PRAAx] le one s) (size : Γ ⊢[PRAAx] p ≐ m+one) :
    Γ ⊢[PRAAx] matEq (metric p m s)
      (basisTraceGram (basis (m*s) s) (conjugation (m*s) s) (m*s)) (m*s) (m*s) := by
  have dim : Γ ⊢[PRAAx] p*s ≐ m*s+s := (congrMul size (.eqRefl _)).eqTrans (by ipra_ring)
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hs,dim] using [subst_rationalEq,subst_cell,subst_metric,subst_basisTraceGram,
    subst_basis,subst_conjugation]
  ipra_scope [_,_] sh _
  refine rationalEq_trans (metric_at (sh p) hi hj) (rationalEq_of_eq ?_)
  ipra_rw [dim] using [subst_subtract,subst_cell,subst_border]
  exact (gram_entry hs (mul_comm (sh m) (sh s)) hi hj).eqSymm

theorem order (hs : Γ ⊢[PRAAx] le one s) (hp : Γ ⊢[PRAAx] le two p)
    (size : Γ ⊢[PRAAx] p ≐ m+one) :
    Γ ⊢[PRAAx] boundedOrder (basis (m*s) s) (stdCol (m*s) zero) (conjugation (m*s) s)
      (m*s) (frame m s) ((m+one)*s) (p*s) :=
  order_of_metric hs hp size (trace_metric hs size)

/-- The factor for conductor p^(e+1). The algebra and trace bound need no primality test. -/
theorem power_order (e : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (size : Γ ⊢[PRAAx] p ≐ m+one) :
    let s := pw p e
    Γ ⊢[PRAAx] boundedOrder (basis (m*s) s) (stdCol (m*s) zero) (conjugation (m*s) s)
      (m*s) (frame m s) ((m+one)*s) (p*s) :=
  order (pw_one_le (by ipra_le! with [hp]) e) hp size

#print axioms trace_metric
#print axioms order
#print axioms power_order

end LeanProofs.IPRA.Analysis.RationalCyclotomic
