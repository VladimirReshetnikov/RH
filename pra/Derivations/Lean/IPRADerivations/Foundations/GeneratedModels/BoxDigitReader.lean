import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Probability.ProductPower

/-! # Reading two rectangular words and their common seed parameter -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open LeanProofs.IPRA.Probability.ProductPower (dg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boxData (q b w z : PTm n) := pairT z (pairT (pairT q b) w)

ipra_subst boxData [subst_pairT]

def leftDigits : PTm 3 :=
  let shape : PTm 3 := fstT (sndT (var 2))
  dg (sndT shape) (var 0 * fstT shape + var 1) (fstT (sndT (sndT (var 2))))

def rightDigits : PTm 3 :=
  let shape : PTm 3 := fstT (sndT (var 2))
  dg (sndT shape) (var 0 * fstT shape + var 1) (sndT (sndT (sndT (var 2))))

def boxSeed (V : PTm 2) : PTm 2 := inst2 V (var 0) (fstT (var 1))

theorem leftDigits_at (q b w z i j : PTm n) :
    Γ ⊢[PRAAx] inst3 leftDigits i j (boxData q b w z) ≐ dg b (i*q+j) (fstT w) := by
  ipra_eval! [leftDigits,boxData,dg,rem,quo,pw]

theorem rightDigits_at (q b w z i j : PTm n) :
    Γ ⊢[PRAAx] inst3 rightDigits i j (boxData q b w z) ≐ dg b (i*q+j) (sndT w) := by
  ipra_eval! [rightDigits,boxData,dg,rem,quo,pw]

theorem boxSeed_at (V : PTm 2) (q b w z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (boxSeed V) j (boxData q b w z) ≐ inst2 V j z := by
  ipra_eval! [boxSeed,boxData,subst_inst2]

#print axioms subst_boxData
#print axioms leftDigits_at
#print axioms rightDigits_at
#print axioms boxSeed_at

end LeanProofs.IPRA.Foundations.GeneratedModels
