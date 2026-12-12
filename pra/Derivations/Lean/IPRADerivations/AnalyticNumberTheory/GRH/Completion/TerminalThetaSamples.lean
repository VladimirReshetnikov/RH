import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramSide
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramObservations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossGrid

/-! Supply the Gram comparison directly from the projected source
estimates at each sample. Both packets use one rational filling matrix.
The packet on the left represents the conjugate algebraic coordinates,
so both hypotheses concern ordinary squared norms. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 4500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaSamples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalCrossGrid (table)
open TerminalCrossStack (stack)
open TerminalGramCompletion (side)
open TerminalGramConjugation (agrees row)
open TerminalGramObservations (tests)
open TerminalThetaRows (polynomials width observed at_stack)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

def bound (F P d c b N k G X z r L M : PTm n) :=
  side unitWeight (observed F P d c b N k G X z) (b*c) k r zero L M

def samples (F P d c b N k G X Z m r L M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ bound (Syn.shift F) (Syn.shift P) (Syn.shift d)
    (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (Syn.shift G) (Syn.shift X)
    (entry (Syn.shift Z) (var 0)) (Syn.shift r) (Syn.shift L) (Syn.shift M))

ipra_subst bound
ipra_subst samples [Syn.subst_shift,Syn.shift_subst]

theorem at_side (left : Bool) (F P d c b N k G X z r L M : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le r k) (h : Γ ⊢[PRAAx] bound F P d c b N k G X z r L M) :
    Γ ⊢[PRAAx] side unitWeight (stack left (polynomials F P d c b N k G X) (width d) (b*c) k z)
      (b*c) k r zero L M := by
  refine TerminalGramSide.transfer left _ _ _ _ _ _ _ ?_ (Common.one_le_mul b c hb hc) hr h
  unfold agrees row
  ipra_enter [hi,hj] with [hb] using [TerminalCrossStack.subst_adjust]
  exact at_stack left _ _ _ _ _ _ _ _ _ _ _ _ hb hi hj

theorem pair_of_sides (A B d h k Z m r L M i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (a : Γ ⊢[PRAAx] side unitWeight (stack true A d h k (entry Z i)) h k r zero L M)
    (b : Γ ⊢[PRAAx] side unitWeight (stack false B d h k (entry Z i)) h k r zero L M) :
    Γ ⊢[PRAAx] TerminalGramObservations.pair (table A B d h k Z m) h one one k r L M i := by
  have e := TerminalCrossGrid.read A B d h k Z m i hi
  unfold TerminalCrossGrid.row at e
  dsimp only [TerminalGramObservations.pair]
  ipra_rw [e.sndE.fstE,e.sndE.sndE,e.fstE,one_mul h]
  exact .andI a b

theorem gram_tests (F P Q d c b N k G X Z m r L M : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le r k)
    (a : Γ ⊢[PRAAx] samples F P d c b N k G X Z m r L M)
    (q : Γ ⊢[PRAAx] samples F Q d c b N k G X Z m r L M) :
    Γ ⊢[PRAAx] tests (table (polynomials F P d c b N k G X) (polynomials F Q d c b N k G X)
      (width d) (b*c) k Z m) (b*c) one one k m r L M := by
  unfold tests
  ipra_enter [hi] with [hb,hc,hr]
  have ha := a.allOpen.wk.impE hi
  have hq := q.allOpen.wk.impE hi
  exact pair_of_sides _ _ _ _ _ _ _ _ _ _ _ hi
    (at_side true _ _ _ _ _ _ _ _ _ _ _ _ _ hb hc hr ha)
    (at_side false _ _ _ _ _ _ _ _ _ _ _ _ _ hb hc hr hq)

#print axioms gram_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaSamples
