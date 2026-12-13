import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralFold

/-! Compute both actual finite Gaussian sums defining the packet projection. No discarded terms or approximation errors remain. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qmul_canonical subst_qmul)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalLatticeSample (selected subst_selected)
open TerminalGeneratorTranslate (at_body)
open TerminalGeneratorCoordinate (projected term_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inner (W m i K G X z o a A c j g t : PTm n)
    (e : Γ ⊢[PRAAx] labels W m i z o a A)
    (hg : Γ ⊢[PRAAx] lt g G) (hx : Γ ⊢[PRAAx] le one X) (ht : Γ ⊢[PRAAx] lt t K) :
    let Y := selected W (program K G X z o a c j) K G X
    Γ ⊢[PRAAx] TerminalGeneratorTranslate.sum Y m i g t X ≐
      qmul (naturalPoint A) (delta (K*c+t) j) := by
  intro Y
  refine fold _ X _ _ zero hx (qmul_canonical _ _) ?_
  unfold spike Y
  ipra_enter [hr] with [e,hg,ht] using [subst_labels,subst_program,subst_selected,
    subst_delta,subst_naturalPoint,subst_qmul,TerminalGeneratorTranslate.subst_data]
  exact (at_body _ _ _ _ _ _).eqTrans (qmul_congr
    (response_value _ _ _ _ _ _ _ _ _ _ _ _ e _ _ _ hg hr ht)
    (support_at _ _ _ _ _ _ _ _ _ _ _ _ e _ hr))

theorem evaluate (W m i K G X z o a A c j t : PTm n)
    (e : Γ ⊢[PRAAx] labels W m i z o a A)
    (hg : Γ ⊢[PRAAx] le one G) (hx : Γ ⊢[PRAAx] le one X) (ht : Γ ⊢[PRAAx] lt t K) :
    Γ ⊢[PRAAx] projected (selected W (program K G X z o a c j) K G X) m i t G X ≐
      qmul (naturalPoint A) (delta (K*c+t) j) := by
  refine fold _ G _ _ zero hg (qmul_canonical _ _) ?_
  unfold spike
  ipra_enter [hu] with [e,hx,ht] using [subst_labels,subst_program,subst_selected,
    subst_delta,subst_naturalPoint,subst_qmul,TerminalGeneratorCoordinate.subst_data]
  exact (term_at _ _ _ _ _ _).eqTrans (qmul_congr
    (inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ e hu hx ht)
    (group_at _ _ _ _ _ _ _ _ _ _ _ _ e _ hu))

#print axioms inner
#print axioms evaluate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
