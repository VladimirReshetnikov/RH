import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleAtom

/-! Read a factor as the specified basis coordinate of the paired coefficient at its encoded label. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valueData (p F S H M d Q b m E U : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H))
    (pairT (pairT (pairT M d) (pairT Q b)) (pairT m (pairT E U)))
ipra_subst valueData

def atomValue : PTm 2 :=
  let x : PTm 2 := fstT (var 1)
  let y : PTm 2 := fstT (sndT (var 1))
  let w : PTm 2 := sndT (sndT (var 1))
  let z : PTm 2 := var 0
  let p := fstT (fstT x)
  let b := sndT (sndT y)
  let e := atomE z
  let s := atomS z
  let U := sndT (sndT w)
  let E := fstT (sndT w)
  pairedCoefficient p (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))
    (fstT (fstT y)) (sndT (fstT y)) (slotCount (fstT (sndT y)) b) b (fstT w)
    s (entry (entry U e) s) (atomR z) (pw p (entry E e)) (atomJ z) (atomL z)

theorem atom_value_at (p F S H M d Q b m E U z : PTm n) :
    Γ ⊢[PRAAx] inst2 atomValue z (valueData p F S H M d Q b m E U) ≐
      pairedCoefficient p F S H M d (slotCount Q b) b m (atomS z)
        (entry (entry U (atomE z)) (atomS z)) (atomR z) (pw p (entry E (atomE z))) (atomJ z) (atomL z) := by
  ipra_eval [atomValue,valueData,subst_pairedCoefficient,subst_slotCount,subst_entry,
    subst_atomE,subst_atomS,subst_atomR,subst_atomJ,subst_atomL]

#print axioms atom_value_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
