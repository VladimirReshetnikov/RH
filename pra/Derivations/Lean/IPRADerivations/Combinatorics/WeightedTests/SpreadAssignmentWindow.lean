import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentTags

/-! # The parameters of the tests at the selected place

All blocks read their modulus and number of widths from one payload. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def window (q ρ t : PTm n) := pairT q (pairT (succ ρ) t)
def readField : PTm 2 := fstT (sndT (sndT (sndT (var 1))))
def readCount : PTm 2 := fstT (sndT (sndT (sndT (sndT (var 1)))))

ipra_subst window

theorem readField_at (j M z q ρ t : PTm n) :
    Γ ⊢[PRAAx] inst2 readField zero (atPlace j M z (window q ρ t)) ≐ q := by
  change Γ ⊢[PRAAx] Syn.subst ![zero,atPlace j M z (window q ρ t)] readField ≐ _
  simp only [readField,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  exact (snd_pair j (pairT M (pairT z (window q ρ t)))).sndE.sndE.fstE

theorem readCount_at (j M z q ρ t : PTm n) :
    Γ ⊢[PRAAx] inst2 readCount zero (atPlace j M z (window q ρ t)) ≐ succ ρ := by
  change Γ ⊢[PRAAx] Syn.subst ![zero,atPlace j M z (window q ρ t)] readCount ≐ _
  simp only [readCount,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_one]
  exact (snd_pair j (pairT M (pairT z (window q ρ t)))).sndE.sndE.sndE.fstE

#print axioms readField_at
#print axioms readCount_at

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
