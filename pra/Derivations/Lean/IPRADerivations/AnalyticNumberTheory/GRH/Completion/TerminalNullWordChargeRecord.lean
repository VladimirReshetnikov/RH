import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordChargeSelected

/-! Bundle the block exponents, occurrence table, length, and two remaining
word parameters into a single code and recover each field exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wordRecord (J T m R w : PTm n) := pairT (pairT J T) (pairT m (pairT R w))

def recJ (z : PTm n) := fstT (fstT z)
def recT (z : PTm n) := sndT (fstT z)
def recLen (z : PTm n) := fstT (sndT z)
def recR (z : PTm n) := fstT (sndT (sndT z))
def recWeight (z : PTm n) := sndT (sndT (sndT z))

ipra_subst wordRecord
ipra_subst recJ
ipra_subst recT
ipra_subst recLen
ipra_subst recR
ipra_subst recWeight

theorem recJ_wordRecord (J T m R w : PTm n) :
    Γ ⊢[PRAAx] recJ (wordRecord J T m R w) ≐ J :=
  (fst_pair (pairT J T) (pairT m (pairT R w))).fstE

theorem recT_wordRecord (J T m R w : PTm n) :
    Γ ⊢[PRAAx] recT (wordRecord J T m R w) ≐ T :=
  (fst_pair (pairT J T) (pairT m (pairT R w))).sndE

theorem recLen_wordRecord (J T m R w : PTm n) :
    Γ ⊢[PRAAx] recLen (wordRecord J T m R w) ≐ m :=
  (snd_pair (pairT J T) (pairT m (pairT R w))).fstE

theorem recR_wordRecord (J T m R w : PTm n) :
    Γ ⊢[PRAAx] recR (wordRecord J T m R w) ≐ R :=
  (snd_pair (pairT J T) (pairT m (pairT R w))).sndE.fstE

theorem recWeight_wordRecord (J T m R w : PTm n) :
    Γ ⊢[PRAAx] recWeight (wordRecord J T m R w) ≐ w :=
  (snd_pair (pairT J T) (pairT m (pairT R w))).sndE.sndE

#print axioms recJ_wordRecord
#print axioms recT_wordRecord
#print axioms recLen_wordRecord
#print axioms recR_wordRecord
#print axioms recWeight_wordRecord

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
