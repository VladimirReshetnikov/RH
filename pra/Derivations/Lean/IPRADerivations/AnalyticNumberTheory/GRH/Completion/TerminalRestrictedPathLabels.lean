import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedPathLimit

/-! Combine the per-support tests with their actual class,
column and generator binders, retaining the auxiliary observations. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedPathLabels

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open TerminalGeneratorReference (sources)
open TerminalGeneratorSide (reference)
open TerminalRestrictedEnergy (allCaps)
open TerminalRestrictedMetric (coefficients)
open TerminalRestrictedPathLimit (ready of_paths)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def classes (F P m i c b N G X j L : PTm n) := Fm.all (lt (var 0) (Syn.shift c) ⟶
  coefficients (cell (Syn.shift P) (var 0) (Syn.shift j)) (Syn.shift m) (Syn.shift i) (Syn.shift G) ⋏
  allCaps (Syn.shift F) (cell (Syn.shift P) (var 0) (Syn.shift j)) (Syn.shift m) (Syn.shift i)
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

theorem column (F P m i c b N G X j H L : PTm n)
    (pay : Γ ⊢[PRAAx] ready X H L)
    (h : Γ ⊢[PRAAx] classes F P m i c b N G X j H) :
    Γ ⊢[PRAAx] TerminalRestrictedMetric.classes F P m i c b N G X j L := by
  unfold TerminalRestrictedMetric.classes
  ipra_enter [hp] with [pay,h]
  ipra_specialize h at (var 0) as a with [hp] using [classes]
  exact .andI a.andE₁ (of_paths _ _ _ _ _ _ _ _ _ _ pay a.andE₂)

theorem per_label (F P m i c b N G X r H L : PTm n)
    (pay : Γ ⊢[PRAAx] ready X H L)
    (h : Γ ⊢[PRAAx] rows F P m i c b N G X r H) :
    Γ ⊢[PRAAx] TerminalRestrictedGram.rows F P m i c b N G X r L := by
  unfold TerminalRestrictedGram.rows
  ipra_enter [hj] with [pay,h]
  ipra_specialize h at (var 0) as a with [hj] using [rows]
  exact column _ _ _ _ _ _ _ _ _ _ _ _ pay a

theorem chains (a : Data n) (P r D B H L M : PTm n)
    (pay : Γ ⊢[PRAAx] ready a.support H L)
    (h : Γ ⊢[PRAAx] reads a P r D B H M) :
    Γ ⊢[PRAAx] TerminalRestrictedGram.reads a P r D B L M := by
  refine .andI h.andE₁ ?_
  have hs := h.andE₂
  unfold TerminalRestrictedGram.labels
  ipra_enter [hi] with [pay,hs]
  ipra_specialize hs at (var 0) as obs with [hi] using [labels]
  exact .andI (per_label _ _ _ _ _ _ _ _ _ _ _ _ pay obs.andE₁) obs.andE₂

#print axioms chains

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedPathLabels
