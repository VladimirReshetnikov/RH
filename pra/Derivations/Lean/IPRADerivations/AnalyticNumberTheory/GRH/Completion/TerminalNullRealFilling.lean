import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealConvolution

/-! Quantifier-free induction on the number of columns. The induction
hypothesis tests the whole previous buffer so each Cauchy sum may
access every previous coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero canonical canonical_congr)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical)
open GaussianRationalFiniteSum (sum_canonical subst_sum)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon
  subst_fillingPolynomial subst_fillingHorizon empty_filling_horizon filling_coefficient_succ)
open private fold_zero from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem realInteger_start (F b i : PTm n)
    (hi : Γ ⊢[PRAAx] le i (fillingHorizon F b zero)) :
    Γ ⊢[PRAAx] entry (fillingPolynomial F b zero) i ≐ qone :=
  (entry_congr (fold_zero F b) (le_antisymm
    (le_congr (.eqRefl _) (empty_filling_horizon F b) hi) (zero_le _))).eqTrans (singleton_lookup _)

private theorem degree_read (P N i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] entry P i ≐ exponentCoefficient P N (monus N i) :=
  (entry_congr (.eqRefl _) (Common.monus_monus_of_le hi).eqSymm).eqTrans
    (exponent_inside P N _ (Common.monus_le_self _ _)).eqSymm

theorem realInteger_append (F b d i : PTm n)
    (h : Γ ⊢[PRAAx] realBuffer (fillingPolynomial F b d) (fillingHorizon F b d))
    (hi : Γ ⊢[PRAAx] le i (fillingHorizon F b (succ d))) :
    Γ ⊢[PRAAx] realInteger (entry (fillingPolynomial F b (succ d)) i) := by
  have eq := (degree_read _ _ _ hi).eqTrans
    (filling_coefficient_succ F b d _ (Common.monus_le_self _ _))
  exact realInteger_congr eq
    (realInteger_convolution _ _ (fstT (entry F d)) b (sndT (entry F d)) _ h)

theorem realInteger_filling (F b d : PTm n) :
    Γ ⊢[PRAAx] realBuffer (fillingPolynomial F b d) (fillingHorizon F b d) := by
  ipra_induct d using [subst_realBuffer,subst_fillingPolynomial,subst_fillingHorizon]
  · apply realBuffer_intro
    ipra_enter [hi] using [subst_fillingPolynomial,subst_fillingHorizon]
    exact realInteger_congr (realInteger_start _ _ _ hi) realInteger_one
  · ipra_step [ih] using [subst_realBuffer,subst_fillingPolynomial,subst_fillingHorizon]
    apply realBuffer_intro
    ipra_enter [hi] with [ih] using [subst_realBuffer,subst_fillingPolynomial,subst_fillingHorizon]
    exact realInteger_append _ _ _ _ ih hi

theorem realInteger_coefficient (F b d e : PTm n) :
    Γ ⊢[PRAAx] realInteger (exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e) := by
  ipra_cases (lt_or_le (fillingHorizon F b d) e) as [large,small]
  · exact realInteger_congr (exponent_outside _ _ _ large) realInteger_zero
  exact realInteger_congr (exponent_inside _ _ _ small)
    (realBuffer_at _ _ _ (realInteger_filling F b d) (Common.monus_le_self _ _))

#print axioms realInteger_start
#print axioms realInteger_append
#print axioms realInteger_filling
#print axioms realInteger_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
