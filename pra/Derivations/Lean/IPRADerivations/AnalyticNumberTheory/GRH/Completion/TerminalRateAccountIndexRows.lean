import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexAssigned

/-! Read the actual index table at every embedding. The prime caps hold whenever the number of charged copies fits the number available. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalIndexLossScan (cap localCaps)
open TerminalIndexLossFee (caps)
open TerminalSourceGain (scale)
open TerminalLocalHeight (Chart)
open TerminalGainCofinalSource (data)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)

variable {Γ : List (Fm PTm 1)}

theorem raise_caps (z : Chart) (o : SourceData) (c T : PTm 1)
    (fit : Γ ⊢[PRAAx] le c T) (h : Γ ⊢[PRAAx] caps z o c) :
    Γ ⊢[PRAAx] caps z o T := by
  have increase := mul_le_mul_left (num 9*z.clearing) fit
  ipra_enter [hi,hp] with [increase]
  have bound := (h.allOpen.wk.wk.impE hi).impE hp
  unfold cap at bound ⊢
  simp only [Syn.shift,PTm.subst_mul,PTm.subst_num] at bound
  exact le_trans bound (add_le_add_left _ (mul_le_mul_right _ increase))

theorem scale_positive (s : Inputs) (x t B p : PTm 1) :
    Γ ⊢[PRAAx] le one (scale (data s x t B p)) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two (factorial_positive _))
    (Common.one_le_mul _ _ (factorial_positive _) (factorial_positive _))

theorem chart_caps (a : Data 1) (L r : PTm 1) (o : SourceData) (P τ h k T : PTm 1) (g w : PTm 2)
    (positive : Γ ⊢[PRAAx] le one (scale o))
    (fit : Γ ⊢[PRAAx] le (τ*k) T) :
    Γ ⊢[PRAAx] caps (chart a L r o P τ h k g w) o T :=
  raise_caps _ o _ _ fit (TerminalIndexTable.assigned o P (τ*k) a.degree _ positive)

#print axioms raise_caps
#print axioms scale_positive
#print axioms chart_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
