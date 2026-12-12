import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSelectedRows

/-! Supply the selected-row bounds at all generator labels. The
matrix programs receive the current sample precision, generator,
filling matrix, complete packet table and external parameters in
addition to the three indices and the chosen packet. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra exports
open TerminalGeneratorReference (sources)
open TerminalGeneratorSide (reference)
open TerminalLiftSigned
open TerminalRateCeiling (top bottom)
open TerminalRateMargin (cap)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Family)
local notation "w" => (one : PTm 2)

def labels (F A m c b N K G X r M L y v k W J D I H P Q : PTm n) :=
  let sh (x : PTm n) := Syn.shift x
  Fm.all (lt (var 0) (sh m) ⟶
    s.rows (sh F) (sh A) (sh m) (var 0) (sh c) (sh b) (sh N) (sh G) (sh X) (sh r)
      (sh M) (sh y) (sh v) (sh k) (sh W) (sh J) (sh D) (sh I) (sh H) (sh P) (sh Q) ⋏
    auxiliaryColumns w (reference (sh F) (sh A) (sh m) (var 0)
      (sh c) (sh b) (sh N) (sh K) (sh G) (sh X) (sh r)) (sh b*sh c) (sh K) (sh r) zero (sh L))

def info (d : Data n) (A T v : PTm n) :=
  pairT (pairT T (pairT d.generator d.filling)) (pairT A v)

def reads (d : Data n) (A r T E M L y v k W J D I H P Q : PTm n) :=
  sources d.generator A d.degree T E d.classes d.coordinates d.columns d.group d.support r ⋏
  s.labels d.filling A d.degree d.classes d.rows d.coordinates d.columns d.group d.support r
    M L y (info d A T v) k W J D I H P Q

ipra_subst labels [Syn.shift_subst,Syn.subst_shift]

theorem observations (d : Data n) (A r T E M L y v k W J D : PTm n) (i a z : ZT n)
    (hf : Γ ⊢[PRAAx] funds k W J D y i a z)
    (ho : Γ ⊢[PRAAx] s.reads d A r T E M L y v k W J D
      (top J i) (bottom J i) (top J a) (bottom J a)) :
    Γ ⊢[PRAAx] TerminalRestrictedMassLabels.reads d A r T E M (cap J z) L := by
  refine .andI ho.andE₁ ?_
  have label := ho.andE₂
  unfold TerminalRestrictedMassLabels.labels
  ipra_enter [hl] with [hf,label]
  ipra_specialize label at (var 0) as t with [hl] using [labels]
  exact .andI (s.per_label _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf t.andE₁) t.andE₂

#print axioms observations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
