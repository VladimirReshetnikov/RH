import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitGrid

/-! Pack the projection and the ambient translate data in the
greedy request. The ambient request in turn carries the sample
key and the independent payload used to generate addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadGreedyStack (datum)
open SpreadInducedAction (layout)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frontReader : PTm 1 := fstT (sndT (sndT (sndT (sndT (var 0)))))
def backReader : PTm 1 := sndT (sndT (sndT (sndT (sndT (var 0)))))

theorem front_at (j d v m p x : PTm n) :
    Γ ⊢[PRAAx] inst1 frontReader (datum j d v m (pairT p x)) ≐ p := by
  ipra_eval [frontReader,datum,inst1]

theorem back_at (j d v m p x : PTm n) :
    Γ ⊢[PRAAx] inst1 backReader (datum j d v m (pairT p x)) ≐ x := by
  ipra_eval [backReader,datum,inst1]

def contents (j d R m Q key x : PTm n) := pairT Q (datum j d R m (pairT key x))

theorem packed_layout (j d v R m Q key x : PTm n) :
    let y := datum j d v m (contents j d R m Q key x)
    let z := datum j d R m (pairT key x)
    Γ ⊢[PRAAx] layout backReader frontReader Q v R d y z := by
  intro y z
  have outer := (SpreadGreedyStack.fields (Γ := Γ) j d v m (pairT Q z)).andE₂
  have inner := (SpreadGreedyStack.fields (Γ := Γ) j d R m (pairT key x)).andE₂
  exact .andI (back_at _ _ _ _ _ _) (.andI (front_at _ _ _ _ _ _)
    (.andI outer.andE₂.andE₁ (.andI inner.andE₂.andE₁ outer.andE₁)))

def fromPayload (P : PTm 3) : PTm 3 :=
  inst3 P (var 0) (var 1) (pairT (fstT (var 2)) (inst1 backReader (sndT (var 2))))

theorem payload_at (P : PTm 3) (j d R m key x g i t : PTm n) :
    let z := datum j d R m (pairT key x)
    Γ ⊢[PRAAx] inst3 (fromPayload P) i t (pairT g z) ≐ inst3 P i t (pairT g x) := by
  intro z
  ipra_eval [fromPayload,subst_inst3,subst_inst1]
  change Γ ⊢[PRAAx] inst3 P i t (pairT (fstT (pairT g z)) (inst1 backReader (sndT (pairT g z)))) ≐ _
  ipra_rw [fst_pair g z,snd_pair g z,back_at j d R m key x] using [subst_inst3,subst_inst1]

#print axioms front_at
#print axioms back_at
#print axioms packed_layout
#print axioms payload_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
