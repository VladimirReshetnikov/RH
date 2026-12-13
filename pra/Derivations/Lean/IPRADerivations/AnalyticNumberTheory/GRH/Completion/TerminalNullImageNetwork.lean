import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceExact

/-! Project the matched network coefficient onto the rational source column at the same retained word. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSource (weights context family width words horizon matchesGrid fixed weight_at)
open MinorAxis (setup)
open MinorSubst (slotImage slot_image_length slot_image_coefficient volume)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetChain (first first_at)
open RationalFiniteFubini (column)

variable {n : ℕ} {Γ : List (Fm PTm 1)}

def degree (Q b m d : PTm n) := d * pw (succ d) (volume Q b m)
ipra_subst degree [MinorSubst.subst_volume]

def sampled (T D Z Y G C m Q b S V r j : PTm n) :=
  let d := traceHeightSum V r r
  matchesGrid T D Z Q (succ d) (slotImage Y G C m Q b S V r)
    (horizon T D Q (succ d) (degree Q b m d) j)
ipra_subst sampled [TerminalFillingTraceLabelCounts.subst_traceHeightSum,MinorSource.subst_matchesGrid,
  MinorSubst.subst_slotImage,MinorSource.subst_horizon,subst_degree]

theorem network_column (T D Z Y G C m Q b S V r j : PTm 1)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (test : Γ ⊢[PRAAx] sampled T D Z Y G C m Q b S V r j) :
    let d := traceHeightSum V r r
    Γ ⊢[PRAAx] fstT (exponentCoefficient (slotImage Y G C m Q b S V r) (degree Q b m d) j) ≐
      column (first (scales weights (context T D Z Q))
        (fillingMatrix (inputs (family T D Q)) (width D Q) d)) j (words D Q) (var 0) := by
  intro d
  refine column_of_sum _ _ _ _ _ _ _ _ ?_
  exact MinorSource.exact_coefficient T D Z Q (succ d) _ (degree Q b m d) j h ok
    (slot_image_length Y G C m Q b S V r)
    (canonical_congr (slot_image_coefficient Y G C m Q b S V r j) (sum_canonical _ _ _)) test

#print axioms network_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
