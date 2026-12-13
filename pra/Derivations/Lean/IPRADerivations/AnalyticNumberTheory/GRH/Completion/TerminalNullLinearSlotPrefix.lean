import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableDigit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomial
import IPRADerivations.Analysis.Polynomials.Products.Powers.GaussianRationalPolynomialPowers

/-! Build the coefficient list of the product of powered sparse forms.
Each step uses a polynomial power and one exact convolution. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qzero evaluate subst_evaluate)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation subst_zeros subst_added)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical)
open GaussianRationalMonicReduction (subst_singleton singleton_length singleton_evaluation evaluate_congr)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalPolynomialPowers (power_length power_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearPower (M m b H A i : PTm n) :=
  GaussianRationalPolynomialPowers.power (linearPolynomial M m i b H) H (entry A i)
ipra_subst linearPower [GaussianRationalPolynomialPowers.subst_power,subst_linearPolynomial,subst_entry]

def linearAppend (M m b H A i P : PTm n) :=
  product P (linearPower M m b H A i) (totalDegree A i * H) (entry A i * H)
ipra_subst linearAppend [subst_product,subst_entry,totalDegree]

def linearPrefixData (M m b H A : PTm n) := pairT (pairT M m) (pairT (pairT b H) A)
ipra_subst linearPrefixData

def linearPrefixStep : PTm 3 :=
  let t := fstT (var 2)
  let u := sndT (var 2)
  let v := fstT u
  linearAppend (fstT t) (sndT t) (fstT v) (sndT v) (sndT u) (var 0) (var 1)

def linearPrefix (M m b H A i : PTm n) :=
  ap2 (rec2 (GaussianRationalMonicReduction.singleton qone) linearPrefixStep) i
    (linearPrefixData M m b H A)
ipra_subst linearPrefix

def linearRow (M m N b H e : PTm n) := linearPrefix M m b H (degreeCounts b e N) N
ipra_subst linearRow [subst_linearPrefix,subst_degreeCounts]

theorem linear_prefix_zero (M m b H A : PTm n) :
    Γ ⊢[PRAAx] linearPrefix M m b H A zero ≐ GaussianRationalMonicReduction.singleton qone := by
  simpa only [linearPrefix,subst_singleton,subst_qone] using rec2_zero (Γ := Γ)
    (GaussianRationalMonicReduction.singleton qone) linearPrefixStep (linearPrefixData M m b H A)

theorem linear_prefix_step (M m b H A i : PTm n) :
    Γ ⊢[PRAAx] linearPrefix M m b H A (succ i) ≐
      linearAppend M m b H A i (linearPrefix M m b H A i) := by
  refine (rec2_succ (GaussianRationalMonicReduction.singleton qone) linearPrefixStep i
    (linearPrefixData M m b H A)).eqTrans ?_
  ipra_eval [linearPrefixStep,linearPrefixData,linearPrefix,subst_linearAppend]

#print axioms linear_prefix_zero
#print axioms linear_prefix_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
