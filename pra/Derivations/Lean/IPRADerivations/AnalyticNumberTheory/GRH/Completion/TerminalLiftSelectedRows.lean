import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMassLabels

/-! A different packet, branching matrix and error bound may be
used at each class of each selected column. The coefficient and
support-mass requirements precede the translates, as in the
restricted mass criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalLE)
open TerminalLiftSigned
open TerminalRateCeiling (top bottom)
open TerminalRateMargin (cap)
open TerminalRestrictedMass (size)
open TerminalRestrictedMetric (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Family)

def atPacket (F U m l j h b N G X M y v k W J D I H P Q : PTm n) :=
  coefficients U m l G ⋏ rationalLE (size U m l X) M ⋏
    s.observed F U m l j h b N G X y v k W J D I H P Q

def classes (F A m l c b N G X j M y v k W J D I H P Q : PTm n) :=
  let sh (x : PTm n) := Syn.shift x
  Fm.all (lt (var 0) (sh c) ⟶
    s.atPacket (sh F) (cell (sh A) (var 0) (sh j)) (sh m) (sh l) (sh j) (var 0)
      (sh b) (sh N) (sh G) (sh X) (sh M) (sh y) (sh v) (sh k) (sh W) (sh J) (sh D)
      (sh I) (sh H) (sh P) (sh Q))

def rows (F A m l c b N G X r M y v k W J D I H P Q : PTm n) :=
  let sh (x : PTm n) := Syn.shift x
  Fm.all (lt (var 0) (sh r) ⟶
    s.classes (sh F) (sh A) (sh m) (sh l) (sh c) (sh b) (sh N) (sh G) (sh X) (var 0)
      (sh M) (sh y) (sh v) (sh k) (sh W) (sh J) (sh D) (sh I) (sh H) (sh P) (sh Q))

ipra_subst atPacket
ipra_subst classes [Syn.shift_subst,Syn.subst_shift]
ipra_subst rows [Syn.shift_subst,Syn.subst_shift]

theorem column (F A m l c b N G X j M y v k W J D : PTm n) (i a z : ZT n)
    (hf : Γ ⊢[PRAAx] funds k W J D y i a z)
    (ho : Γ ⊢[PRAAx] s.classes F A m l c b N G X j M y v k W J D
      (top J i) (bottom J i) (top J a) (bottom J a)) :
    Γ ⊢[PRAAx] TerminalRestrictedMassLabels.classes F A m l c b N G X j M (cap J z) := by
  unfold TerminalRestrictedMassLabels.classes
  ipra_enter [hh] with [hf,ho]
  ipra_specialize ho at (var 0) as p with [hh] using [classes]
  exact .andI p.andE₁ (.andI p.andE₂.andE₁
    (s.response _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf p.andE₂.andE₂))

theorem per_label (F A m l c b N G X r M y v k W J D : PTm n) (i a z : ZT n)
    (hf : Γ ⊢[PRAAx] funds k W J D y i a z)
    (ho : Γ ⊢[PRAAx] s.rows F A m l c b N G X r M y v k W J D
      (top J i) (bottom J i) (top J a) (bottom J a)) :
    Γ ⊢[PRAAx] TerminalRestrictedMassLabels.rows F A m l c b N G X r M (cap J z) := by
  unfold TerminalRestrictedMassLabels.rows
  ipra_enter [hj] with [hf,ho]
  ipra_specialize ho at (var 0) as h with [hj] using [rows]
  exact s.column _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf h

#print axioms column
#print axioms per_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
