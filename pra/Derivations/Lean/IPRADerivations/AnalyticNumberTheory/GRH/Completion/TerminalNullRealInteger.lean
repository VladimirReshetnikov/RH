import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetFillingCoefficients
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianRationalIntegralRows
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding

/-! Real integer values inside the Gaussian coefficient arithmetic.
All signed sums below use the Gaussian program from the determinant,
without a separate integer model of its coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul qadd canonical canonical_congr)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical)
open GaussianRationalIntegralRows (integral subst_integral integral_congr integral_zero
  integral_one integral_add integral_mul integral_from_representation integral_represents)
open RationalGaussianEmbedding (axis subst_axis axis_congr axis_zero axis_one axis_add axis_multiply axis_negative)
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ sum_canonical)
open GaussianRationalMetric (qnegative qnegative_canonical qnegative_represents)
open GaussianPolynomialDeterminantTerms (signPoint)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (parity_cases)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realInteger (q : PTm n) := integral q ⋏ axis q
ipra_subst realInteger

theorem realInteger_QF (q : PTm n) : (realInteger q).QF := by
  simp [realInteger,integral,axis,RationalArgmin.rationalEq,Fm.QF]

theorem realInteger_congr {q r : PTm n} (eq : Γ ⊢[PRAAx] q ≐ r) (h : Γ ⊢[PRAAx] realInteger r) :
    Γ ⊢[PRAAx] realInteger q :=
  .andI (integral_congr eq.eqSymm h.andE₁) (axis_congr eq.eqSymm h.andE₂)

theorem realInteger_zero : Γ ⊢[PRAAx] realInteger (qzero : PTm n) :=
  .andI integral_zero axis_zero

theorem realInteger_one : Γ ⊢[PRAAx] realInteger (qone : PTm n) :=
  .andI integral_one axis_one

theorem realInteger_mul {q r : PTm n} (hq : Γ ⊢[PRAAx] realInteger q) (hr : Γ ⊢[PRAAx] realInteger r) :
    Γ ⊢[PRAAx] realInteger (qmul q r) :=
  .andI (integral_mul hq.andE₁ hr.andE₁) (axis_multiply q r hq.andE₂ hr.andE₂)

theorem realInteger_add {q r : PTm n} (hq : Γ ⊢[PRAAx] realInteger q) (hr : Γ ⊢[PRAAx] realInteger r) :
    Γ ⊢[PRAAx] realInteger (qadd q r) :=
  .andI (integral_add hq.andE₁ hr.andE₁) (axis_add q r hq.andE₂ hr.andE₂)

theorem realInteger_sign (m w : PTm n) : Γ ⊢[PRAAx] realInteger (signPoint m w) := by
  ipra_cases (parity_cases m w) as [even,odd]
  · exact realInteger_congr (sel_zero even) realInteger_one
  · exact realInteger_congr (sel_one odd) (.andI
      (integral_from_representation _ _ (qnegative_canonical qone)
        (qnegative_represents _ _ _ (integral_represents qone integral_one)))
      (axis_negative _ axis_one))

theorem realInteger_sum (b : PTm 2) (m y : PTm n)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      realInteger (inst2 b (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] realInteger (sum b m y) := by
  ipra_induct_upto m (realInteger_QF _) using [subst_realInteger,subst_sum]
  · exact realInteger_congr (GaussianRationalFiniteSum.sum_zero b y) realInteger_zero
  · ipra_step [ih,hi] using [subst_realInteger,subst_sum]
    exact realInteger_congr (GaussianRationalFiniteSum.sum_succ b _ _)
      (realInteger_add ih (terms.allOpen.wk.wk.impE hi))

#print axioms realInteger_QF
#print axioms realInteger_congr
#print axioms realInteger_zero
#print axioms realInteger_one
#print axioms realInteger_mul
#print axioms realInteger_add
#print axioms realInteger_sign
#print axioms realInteger_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
