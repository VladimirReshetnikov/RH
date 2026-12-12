import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossReduced

/-! A strict remainder test pays the whole quotient contribution.
Only the bound for the quotient times the remainder denominator needs
to be maximized over the cells. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossStrictCell

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder subst_reducedQuotient subst_reducedRemainder)
open GaussianRationalPolynomialPowers (power subst_power)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive subst_size subst_denominator)
open RationalMonicExactEmbeddingCap (polynomial subst_polynomial)
open RationalPolynomialGaussianEmbedding (coefficients subst_coefficients)
open TerminalCrossPowerCell (small price)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotient (P d F m s : PTm n) :=
  reducedQuotient (polynomial F m) (power (coefficients P (succ d)) d s) m (s*d)

def remainder (P d F m s : PTm n) :=
  reducedRemainder (polynomial F m) (power (coefficients P (succ d)) d s) m (s*d)

def charge (P d F m R s : PTm n) :=
  let Q := quotient P d F m s
  size Q R (length Q)*denominator (remainder P d F m s)

def strict (P d F m R A B s : PTm n) :=
  let T := remainder P d F m s
  lt (size T R (length T)*pw B s) (pw A s*denominator T)

ipra_subst quotient [subst_reducedQuotient,subst_power,subst_coefficients,subst_polynomial]
ipra_subst remainder [subst_reducedRemainder,subst_power,subst_coefficients,subst_polynomial]
ipra_subst charge [subst_size,subst_length,subst_denominator,subst_quotient,subst_remainder]
ipra_subst strict [subst_size,subst_length,subst_denominator,subst_remainder]

private theorem paid (U V W Z N L Y X : PTm n) (hv : Γ ⊢[PRAAx] le one V)
    (room : Γ ⊢[PRAAx] le (N*(U*Z)*Y) L)
    (test : Γ ⊢[PRAAx] lt (W*Y) (X*Z)) :
    Γ ⊢[PRAAx] le ((N*U*Z+W*(L*V))*Y) (X*((L*V)*Z)) := by
  change Γ ⊢[PRAAx] le (succ (W*Y)) (X*Z) at test
  have paid := le_trans room (le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L hv))
  ipra_le 𝔞 (L*V)*sl test + sl paid

theorem affordable (P d F m R N L A B s : PTm n)
    (room : Γ ⊢[PRAAx] le (N*charge P d F m R s*pw B s) L)
    (test : Γ ⊢[PRAAx] strict P d F m R A B s) :
    Γ ⊢[PRAAx] small P d (polynomial F m) m R N L A B s :=
  paid _ _ _ _ _ _ _ _ (denominator_positive (quotient P d F m s)) room test

#print axioms affordable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossStrictCell
