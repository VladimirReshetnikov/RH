import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPathLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedResponseLimit

/-! Use the first live coordinate of each selected packet for
the support coefficients. Only the unweighted translated
responses require a separate Weyl bound. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedResponseLabels

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open TerminalGeneratorReference (sources)
open TerminalGeneratorSide (reference)
open TerminalRestrictedResponse (tests)
open TerminalRestrictedMetric (coefficients)
open TerminalRestrictedResponseLimit (ready from_trace)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def classes (F P m i c b N G X j L : PTm n) := Fm.all (lt (var 0) (Syn.shift c) ⟶
  coefficients (cell (Syn.shift P) (var 0) (Syn.shift j)) (Syn.shift m) (Syn.shift i) (Syn.shift G) ⋏
  tests (Syn.shift F) (cell (Syn.shift P) (var 0) (Syn.shift j)) (Syn.shift m) (Syn.shift i)
    (Syn.shift b) (Syn.shift N) (Syn.shift G) (Syn.shift X) (Syn.shift L))

def rows (F P m i c b N G X r L : PTm n) := Fm.all (lt (var 0) (Syn.shift r) ⟶
  classes (Syn.shift F) (Syn.shift P) (Syn.shift m) (Syn.shift i) (Syn.shift c) (Syn.shift b)
    (Syn.shift N) (Syn.shift G) (Syn.shift X) (var 0) (Syn.shift L))

def labels (F P m c b N k G X r L M : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  rows (Syn.shift F) (Syn.shift P) (Syn.shift m) (var 0) (Syn.shift c) (Syn.shift b)
    (Syn.shift N) (Syn.shift G) (Syn.shift X) (Syn.shift r) (Syn.shift L) ⋏
  auxiliaryColumns w (reference (Syn.shift F) (Syn.shift P) (Syn.shift m) (var 0)
    (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (Syn.shift G) (Syn.shift X) (Syn.shift r))
    (Syn.shift b*Syn.shift c) (Syn.shift k) (Syn.shift r) zero (Syn.shift M))

def reads (a : Data n) (P r D B L M : PTm n) :=
  sources a.generator P a.degree D B a.classes a.coordinates a.columns a.group a.support r ⋏
  labels a.filling P a.degree a.classes a.rows a.coordinates a.columns a.group a.support r L M

ipra_subst classes [Syn.subst_shift,Syn.shift_subst]
ipra_subst rows [Syn.subst_shift,Syn.shift_subst]
ipra_subst labels [Syn.subst_shift,Syn.shift_subst]

theorem column (A F P m D B i c b N k G X r j R H : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hG : Γ ⊢[PRAAx] le one G)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r)
    (s : Γ ⊢[PRAAx] sources A P m D B c N k G X r)
    (pay : Γ ⊢[PRAAx] ready B R H)
    (h : Γ ⊢[PRAAx] classes F P m i c b N G X j R) :
    Γ ⊢[PRAAx] TerminalRestrictedPathLabels.classes F P m i c b N G X j H := by
  unfold TerminalRestrictedPathLabels.classes
  ipra_enter [hp] with [hi,hG,hN,hr,hj,s,pay,h]
  ipra_specialize h at (var 0) as a with [hp] using [classes]
  have src := TerminalGeneratorReference.test (y := zero) s hp hN (le_trans hj hr)
  exact .andI a.andE₁ (from_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hG (.impE src.andE₁ hj) pay a.andE₂)

theorem per_label (A F P m D B i c b N k G X r R H : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hG : Γ ⊢[PRAAx] le one G)
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] le r k)
    (s : Γ ⊢[PRAAx] sources A P m D B c N k G X r)
    (pay : Γ ⊢[PRAAx] ready B R H)
    (h : Γ ⊢[PRAAx] rows F P m i c b N G X r R) :
    Γ ⊢[PRAAx] TerminalRestrictedPathLabels.rows F P m i c b N G X r H := by
  unfold TerminalRestrictedPathLabels.rows
  ipra_enter [hj] with [hi,hG,hN,hr,s,pay,h]
  ipra_specialize h at (var 0) as a with [hj] using [rows]
  exact column _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hG hN hr hj s pay a

theorem paths (a : Data n) (P r D B R H M : PTm n)
    (hG : Γ ⊢[PRAAx] le one a.group)
    (hN : Γ ⊢[PRAAx] le one a.coordinates) (hr : Γ ⊢[PRAAx] le r a.columns)
    (pay : Γ ⊢[PRAAx] ready B R H)
    (h : Γ ⊢[PRAAx] reads a P r D B R M) :
    Γ ⊢[PRAAx] TerminalRestrictedPathLabels.reads a P r D B H M := by
  refine .andI h.andE₁ ?_
  have s := h.andE₁
  have hs := h.andE₂
  unfold TerminalRestrictedPathLabels.labels
  ipra_enter [hi] with [hG,hN,hr,s,pay,hs]
  ipra_specialize hs at (var 0) as obs with [hi] using [labels]
  exact .andI (per_label _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hG hN hr s pay obs.andE₁) obs.andE₂

#print axioms paths

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedResponseLabels
