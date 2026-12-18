import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFixedPackets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexQuoteSides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearFrame

/-! # The only label of a degree-one table

A single bound on the reference matrix at index zero suffices when the
compiled packet tables agree. A second criterion verifies this bound
using only the class templates and the original auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores)
open GaussianPositiveRealArithmetic (sign)
open RationalConstantMatrix (segment)
open TerminalGeneratorSide (reference subst_reference bounds subst_bounds)
open TerminalGramCompletion (subst_side)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E P c b N k G X r L M : PTm n}

def originBound (E P c b N k G X r L M : PTm n) :=
  TerminalGramCompletion.side one (reference E P one zero c b N k G X r) (b*c) k r zero L M

ipra_subst originBound

theorem bounds_one (h : Γ ⊢[PRAAx] originBound E P c b N k G X r L M) :
    Γ ⊢[PRAAx] bounds E P one c b N k G X r L M := by
  unfold bounds
  ipra_enter [hi] with [h] using [subst_reference,subst_side,subst_originBound]
  have e := le_antisymm (Common.le_of_lt_succ hi) (zero_le _)
  ipra_rw [e] using [subst_side,subst_reference]
  exact h

section

variable {Δ : List (Fm PTm 1)} (a : Data 1) (cut j o Y u R W : PTm 1) (m : Margins)

def origin (a : Data 1) (j : PTm 1) (m : Margins) :=
  originBound a.filling a.original a.classes a.rows a.coordinates a.columns a.group a.support j
    m.selected m.short

theorem sides_of_origin (degree : a.degree = one) (e : Δ ⊢[PRAAx] a.conjugate ≐ a.original)
    (h : Δ ⊢[PRAAx] origin a j m) :
    Δ ⊢[PRAAx] side j m a a.conjugate ⋏ side j m a a.original := by
  unfold side
  rw [degree]
  have b := bounds_one h
  refine .andI ?_ b
  ipra_rw [e] using [subst_bounds]
  exact b

def originTests :=
  let A := pool a.generator one cut u
  let P := family A a.original a.classes a.coordinates a.columns a.group a.support j
  sign R ⋏ basisPrice Y a.support a.classes a.group j R W m.selected ⋏
    templateEnergy a.filling A a.original one zero a.classes a.rows a.coordinates a.group a.support R ⋏
    auxiliaryColumns one (reference a.filling P one zero a.classes a.rows a.coordinates
      a.columns a.group a.support j) (a.rows*a.classes) a.columns j zero m.short

theorem origin_of_basis (degree : a.degree = one)
    (hb : Δ ⊢[PRAAx] le one a.rows) (hr : Δ ⊢[PRAAx] le j a.columns)
    (stored : Δ ⊢[PRAAx] stores cut o (segment Y a.support j (pred a.degree)))
    (h : Δ ⊢[PRAAx] originTests a cut j Y u R W m) :
    Δ ⊢[PRAAx] origin (compile (a.withBasis j o) cut j u) j m := by
  dsimp only [originTests] at h
  ipra_rcases h as ⟨pos,pay,energy,aux⟩
  dsimp only [origin,compile,Data.withBasis]
  rw [degree] at stored ⊢
  exact basis_label (le_refl one) hb hr stored pos pay energy aux

#print axioms bounds_one
#print axioms sides_of_origin
#print axioms origin_of_basis

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
