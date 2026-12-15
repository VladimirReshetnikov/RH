import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialAddress

/-! A paired determinant word uses each numerical label at most once,
even before restricting to permutation words. Every radix above one
therefore suffices, regardless of the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelCounts subst_labelCounts labelRange label_count_at label_count_at_column)
open TerminalFillingPolynomialMinor (selectedLabelWord termAddress)
open TerminalBorderingSelectedLabel (pairedPrefix)
open SourceCoefficientReductionPivotDigits (address_counts)
open private column_layout from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingSelectedLabel
open private count_term_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem missing_column (S b m N a : PTm n) (ha : Γ ⊢[PRAAx] lt a N)
    (large : Γ ⊢[PRAAx] le m (sndT a))
    (layout : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      sndT (entry (Syn.shift S) (var 0)) ≐ var 0)) :
    Γ ⊢[PRAAx] entry (labelCounts S b m N) a ≐ zero := by
  refine (label_count_at S b m N a ha).eqTrans (sum_zero_of_bounded _ _ _ (.allI (.impI ?_)))
  simp [Syn.shift]
  refine (count_term_at (Syn.shift S) (Syn.shift b) (Syn.shift a) (var 0)).eqTrans
    (eqb_of_ne (.impI ?_))
  have read := Prf.impE layout.allOpen.wk Prf.hyp0
  have large' := large.shift
  simp [Fm.shift] at large'
  have back := le_congr (.eqRefl _) ((congrSnd Prf.hyp0).eqSymm.eqTrans read.wk) large'.wk.wk
  exact le_lt_absurd _ back Prf.hyp1

private theorem counts_small (S b m N a : PTm n) (ha : Γ ⊢[PRAAx] lt a N)
    (hb : Γ ⊢[PRAAx] le two b)
    (layout : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      sndT (entry (Syn.shift S) (var 0)) ≐ var 0)) :
    Γ ⊢[PRAAx] lt (entry (labelCounts S b m N) a) b := by
  refine .orE (lt_or_le (sndT a) m) ?_ ?_
  · have e := label_count_at_column S b m N a (sndT a) ha.wk Prf.hyp0 (.eqRefl _) layout.wk
    exact lt_congr e.eqSymm (.eqRefl _) (lt_of_le_of_lt (Common.eqb_le_one _ _) hb.wk)
  · have e := missing_column S b m N a ha.wk Prf.hyp0 layout.wk
    exact lt_congr e.eqSymm (.eqRefl _) (le_trans Common.one_le_two hb.wk)

theorem twist_counts_binary (E R b m W N : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (paired : Γ ⊢[PRAAx] pairedPrefix E R m) :
    Γ ⊢[PRAAx] labelRange (labelCounts (selectedLabelWord E m W m) b m N) N b := by
  unfold labelRange
  ipra_enter [ha] with [hb,paired]
  exact counts_small _ _ _ _ (var 0) ha hb (column_layout _ _ _ _ paired)

theorem twist_address_lt (E R b m W N : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (labels : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m W m) m N) :
    Γ ⊢[PRAAx] lt (termAddress E b m W m) (pw b N) :=
  lt_congr (address_counts E b m W N labels).andE₁ (.eqRefl _)
    (entry_exponent_lt _ b N (twist_counts_binary E R b m W N hb paired))

#print axioms twist_counts_binary
#print axioms twist_address_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
