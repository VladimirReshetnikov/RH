import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerBlock

/-! Pack the supported degrees at all sites using b^L as a new radix.
Division by p^J recovers a code whose digits are exactly those degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange)
open TerminalFillingSupportTrace (coefficientSupported subst_coefficientSupported)
open private weightedCountsBody weighted_counts_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockSupport (F d A T L : PTm n) :=
  coefficientSupported F (succ T) d A ⋏ columnsLabelRange F d L ⋏ le (traceHeightSum F d d) T

ipra_subst blockSupport [subst_coefficientSupported,subst_columnsLabelRange,subst_traceHeightSum]

def placeSupport (Fs ds A T L Q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ blockSupport (entry (Syn.shift Fs) (var 0))
    (entry (Syn.shift ds) (var 0)) (entry (Syn.shift A) (var 0)) (Syn.shift T) (Syn.shift L))

ipra_subst placeSupport [subst_up_shift',Syn.up,subst_blockSupport]

theorem place_degrees (Fs ds A T L Q : PTm n)
    (data : Γ ⊢[PRAAx] placeSupport Fs ds A T L Q) :
    Γ ⊢[PRAAx] labelRange A Q (pw (succ T) L) := by
  unfold labelRange
  ipra_enter [hs]
  have h := data.allOpen.wk.impE hs
  exact supported_degree_lt _ _ _ _ _ h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂

theorem place_degree_read (p J Fs ds A T L Q s : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (data : Γ ⊢[PRAAx] placeSupport Fs ds A T L Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    let B := pw (succ T) L
    Γ ⊢[PRAAx] dg B s (quo (kroneckerExponent p J B A Q) (pw p J)) ≐ entry A s :=
  kronecker_digit p J _ A Q s hp (place_degrees Fs ds A T L Q data) hs

theorem place_degree_lt (p J Fs ds A T L Q : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (data : Γ ⊢[PRAAx] placeSupport Fs ds A T L Q) :
    Γ ⊢[PRAAx] lt (kroneckerExponent p J (pw (succ T) L) A Q) (pw p J * pw (succ T) (Q*L)) :=
  lt_congr (.eqRefl _) (congrMul (.eqRefl _)
    ((pw_pow _ _ _).eqTrans (congrPw (.eqRefl _) (mul_comm _ _))))
    (kronecker_lt p J _ A Q hp (place_degrees Fs ds A T L Q data))

theorem place_weight_at (p J b L A s : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedCountsBody kroneckerBody) s
      (pairT A (pairT (pw p J) (pw b L))) ≐ kroneckerWeight p J b (s*L) * entry A s := by
  ipra_rw [weighted_counts_body_at,kronecker_weight_at]
  unfold kroneckerWeight
  ipra_rw [pw_pow,mul_comm L s]
  exact mul_comm _ _

#print axioms place_degrees
#print axioms place_degree_read
#print axioms place_degree_lt
#print axioms place_weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
