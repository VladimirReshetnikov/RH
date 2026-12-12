import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMetric

/-! Pass from the original translated chain energies to the selected
Gram volume on every generator label. The auxiliary columns are paid
individually and do not enter the selected rank power. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedGram

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalLE transitive)
open RationalConvexSecants (scale)
open RationalScalarPowerGaussianEmbedding (power)
open TerminalGeneratorReference (sources)
open TerminalGeneratorSide (reference bounds)
open TerminalGramCompletion (side)
open TerminalRestrictedMetric (classes selected)
open TerminalRowGramHadamard (weighted_gram_hadamard)
open TerminalRowGramHadamardSchedule (columnCaps)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalSourceProjectedCoordinates (projectionFactor)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def rows (F P m i c b N G X r L : PTm n) := Fm.all (lt (var 0) (Syn.shift r) ⟶
  classes (Syn.shift F) (Syn.shift P) (Syn.shift m) (Syn.shift i) (Syn.shift c) (Syn.shift b)
    (Syn.shift N) (Syn.shift G) (Syn.shift X) (var 0) (Syn.shift L))

def labels (F P m c b N k G X r L M : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  rows (Syn.shift F) (Syn.shift P) (Syn.shift m) (var 0) (Syn.shift c) (Syn.shift b)
    (Syn.shift N) (Syn.shift G) (Syn.shift X) (Syn.shift r) (Syn.shift L) ⋏
  auxiliaryColumns w (reference (Syn.shift F) (Syn.shift P) (Syn.shift m) (var 0)
    (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (Syn.shift G) (Syn.shift X) (Syn.shift r))
    (Syn.shift b*Syn.shift c) (Syn.shift k) (Syn.shift r) zero (Syn.shift M))

def price (c G r L V : PTm n) :=
  rationalLE (power (scale (projectionFactor c G) L) r) V

ipra_subst rows [Syn.subst_shift,Syn.shift_subst]
ipra_subst labels [Syn.subst_shift,Syn.shift_subst]
ipra_subst price [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]

theorem per_label (F P m i c b N k G X r L M V : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r k)
    (pay : Γ ⊢[PRAAx] price c G r L V)
    (h : Γ ⊢[PRAAx] rows F P m i c b N G X r L)
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (reference F P m i c b N k G X r) (b*c) k r zero M) :
    Γ ⊢[PRAAx] side w (reference F P m i c b N k G X r) (b*c) k r zero V M := by
  refine .andI (transitive (weighted_gram_hadamard w _ _ _ _ _ ?_) pay) aux
  unfold columnCaps
  ipra_enter [hj] with [hb,hr,h] using [scale,RationalArithmetic.subst_multiply,GaussianRationalSyntheticBounds.subst_natCode]
  ipra_specialize h at (var 0) as obs with [hj] using [rows]
  exact selected _ _ _ _ _ _ _ _ _ _ _ _ _ hb hr hj obs

theorem all_labels (F P m c b N k G X r L M V : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r k)
    (pay : Γ ⊢[PRAAx] price c G r L V) (h : Γ ⊢[PRAAx] labels F P m c b N k G X r L M) :
    Γ ⊢[PRAAx] bounds F P m c b N k G X r V M := by
  unfold bounds
  ipra_enter [hi] with [hb,hr,pay,h]
  ipra_specialize h at (var 0) as tests with [hi] using [labels]
  exact per_label _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hr pay tests.andE₁ tests.andE₂

def reads (a : Data n) (P r D B L M : PTm n) :=
  sources a.generator P a.degree D B a.classes a.coordinates a.columns a.group a.support r ⋏
  labels a.filling P a.degree a.classes a.rows a.coordinates a.columns a.group a.support r L M

theorem supplied (a : Data n) (P r D B L M V : PTm n)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hr : Γ ⊢[PRAAx] le r a.columns)
    (pay : Γ ⊢[PRAAx] price a.classes a.group r L V)
    (h : Γ ⊢[PRAAx] reads a P r D B L M) :
    Γ ⊢[PRAAx] a.supplied P r D B V M :=
  .andI h.andE₁ (all_labels _ _ _ _ _ _ _ _ _ _ _ _ _ hb hr pay h.andE₂)

#print axioms per_label
#print axioms supplied

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedGram
