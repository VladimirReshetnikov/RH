import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeRead

/-! Clip a shared table at the source radix horizon. This prevents
aliases without demanding an inequality between the two widths. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceWidth (d U J : PTm n) := monus J (monus J (pw (succ d) U))
ipra_subst sourceWidth

theorem source_width_le (d U J : PTm n) :
    Γ ⊢[PRAAx] le (sourceWidth d U J) J := Common.monus_le_self _ _

theorem source_width_bound (d U J : PTm n) :
    Γ ⊢[PRAAx] le (sourceWidth d U J) (pw (succ d) U) := by
  ipra_cases (lt_or_le J (pw (succ d) U)) as [small,large]
  · exact le_trans (source_width_le _ _ _) (le_of_lt small)
  · exact le_congr (Common.monus_monus_of_le large).eqSymm (.eqRefl _) (le_refl _)

theorem source_width_tail (d U J j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j J) (after : Γ ⊢[PRAAx] le (sourceWidth d U J) j) :
    Γ ⊢[PRAAx] le (pw (succ d) U) j := by
  ipra_cases (lt_or_le J (pw (succ d) U)) as [small,large] with [hj,after]
  · have flat : _ ⊢[PRAAx] sourceWidth d U J ≐ J :=
      (congrMonus (.eqRefl _) (le_of_lt small)).eqTrans (monus_zero _)
    exact .botE _ (lt_irrefl j _ (le_trans hj (le_congr flat (.eqRefl _) after)))
  · exact le_congr (Common.monus_monus_of_le large) (.eqRefl _) after

theorem source_weight_tail (Y G C m Q N d i J j : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i (slotCount Q N)) (slotCount Q N) ≐ d)
    (hj : Γ ⊢[PRAAx] lt j J)
    (after : Γ ⊢[PRAAx] le (sourceWidth d (volume Q N m) J) j) :
    let U := volume Q N m
    let K := directionKernel Y G C m Q N (succ d) i
    Γ ⊢[PRAAx] pullbackEntry d U K (d * pw (succ d) U) j ≐ scalarZero :=
  direction_weight_tail _ _ _ _ _ _ _ _ _ degree (source_width_tail _ _ _ _ hj after)

#print axioms source_width_le
#print axioms source_width_bound
#print axioms source_width_tail
#print axioms source_weight_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
