import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianLabelEvaluation
import IPRADerivations.Foundations.KroneckerSubstitution
import IPRADerivations.Core.BindTactic

/-! The sum of the entries of a weight table selected by a packed column.
The first projection stores the labels and the second gives their number.
Equality of prices is needed only on the allowed labels. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boxCharge (W v : PTm n) := ap2 (sumF MinorSubst.weightBody) (sndT v) (pairT W v)
ipra_subst boxCharge

theorem box_charge_as_sum (f : PTm 2) (W V b x : PTm n)
    (labels : Γ ⊢[PRAAx] labelRange (fstT V) (sndT V) b)
    (prices : Γ ⊢[PRAAx] Fm.all
      (lt (entry (Syn.shift (fstT V)) (var 0)) (Syn.shift b) ⟶
        cell (Syn.shift W) (Syn.shift (sndT V)) (entry (Syn.shift (fstT V)) (var 0)) ≐
          inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] boxCharge W V ≐ ap2 (sumF f) (sndT V) x := by
  unfold boxCharge
  refine sum_congr_bounded _ _ _ _ _ ?_
  unfold labelRange at labels
  simp only [Syn.shift,subst_fstT,subst_sndT] at labels prices
  ipra_bind i hi shifting [W,V]
  exact (MinorSubst.weight_at W' V' i).eqTrans
    (prices.allOpen.wk.impE (labels.allOpen.wk.impE hi))

#print axioms box_charge_as_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
