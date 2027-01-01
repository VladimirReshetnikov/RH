import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerMonomial
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelBounds
import IPRADerivations.Foundations.KroneckerLetters

/-! Append one selected determinant entry to a product without a carry. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingKronecker (substitutedExponent totalDegree labelRange labelCounts subst_labelCounts
  label_counts_total_degree label_power_sum_as_substitution)
open TerminalFillingPolynomialMinor (termAddress term_address_as_label_power_sum selectedLabelWord
  subst_selectedLabelWord)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Foundations.KroneckerDegrees (letter subst_letter letter_at letter_range letter_power)

def addresses (E b m u q N : PTm n) :=
  labelCounts (selectedLabelWord E m u q) b q N
ipra_subst addresses

theorem address_info (E b m u q N : PTm n)
    (h : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m u q) q N) :
    Γ ⊢[PRAAx] substitutedExponent (addresses E b m u q N) b N ≐ termAddress E b m u q ⋏
      totalDegree (addresses E b m u q N) N ≐ q :=
  .andI ((label_power_sum_as_substitution _ _ _ _ h).eqSymm.eqTrans
    (term_address_as_label_power_sum _ _ _ _ _).eqSymm) (label_counts_total_degree _ _ _ _ h)

theorem append_power (w T N E m u q a : PTm n)
    (h : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m u q) q N)
    (ha : Γ ⊢[PRAAx] lt a N) (hq : Γ ⊢[PRAAx] lt q T) :
    let b := succ T
    let e := termAddress E b m u q
    Γ ⊢[PRAAx] monomial w b N (e + pw b a) ≐ qmul (monomial w b N e) (entry w a) := by
  intro b e
  have h1 := address_info E b m u q N h
  have range := letter_range a N ha
  have h2 := (label_power_sum_as_substitution _ b _ _ range).eqSymm.eqTrans (letter_power a b)
  have h3 := (congrAdd h1.andE₂ (label_counts_total_degree _ b _ _ range)).eqTrans
    (show Γ ⊢[PRAAx] q + one ≐ succ q by ipra_ring)
  have hb : Γ ⊢[PRAAx] le two b := (succ_monus_succ _ _).eqTrans
    (le_trans (Common.one_le_succ _) hq)
  exact (product_of_addresses w T N _ _ e _ h1.andE₁ h2
    (le_congr h3.eqSymm (.eqRefl _) hq)).eqTrans ((qmul_congr (.eqRefl _)
      (monomial_at w b a N hb ha)).eqTrans (qmul_recode_right _ _))

#print axioms address_info
#print axioms append_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
