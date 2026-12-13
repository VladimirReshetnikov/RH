import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeRadix

/-! At a pair of power vectors, one scalar exponential word is the
corresponding power of the slot indeterminate times the evaluated kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power)
open TerminalFillingTraceLabelCounts (degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exponential_word_kronecker (M m N U T e k z y : PTm n)
    (w : Γ ⊢[PRAAx] degreeWord T N e k) (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    let b := succ T
    let x := powerVector b z U
    let v := powerVector b y N
    let P := dividedPrefix M m b (pw b U) (degreeCounts b e N) N
    Γ ⊢[PRAAx] exponentialWord pairingBody (bilinearData M m x v) b N e ≐
      qmul (power y e) (evaluate P z) :=
  (exponential_word_value _ _ _ _ _ _ _ _ (Common.one_le_succ _) h).eqTrans
    (qmul_congr (power_monomial _ _ _ _ _ w) (.eqRefl _))

#print axioms exponential_word_kronecker

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
