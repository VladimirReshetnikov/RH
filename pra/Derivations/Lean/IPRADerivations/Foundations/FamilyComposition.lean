import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics

/-! Apply a binary term to every value of an indexed family.
The two parameters are supplied independently, so neither program
needs to know the representation used by the other. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.FamilyComposition

open_ipra exports


variable {n : ℕ} {Γ : List (Fm PTm n)}

def mapFamily (g f : PTm 2) : PTm 2 :=
  inst2 g (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

theorem map_family_at (g f : PTm 2) (i y x : PTm n) :
    Γ ⊢[PRAAx] inst2 (mapFamily g f) i (pairT y x) ≐ inst2 g (inst2 f i x) y := by
  ipra_eval [mapFamily,subst_inst2]
  exact congrInst2 g (congrInst2 f (.eqRefl _) (snd_pair y x)) (fst_pair y x)

#print axioms map_family_at

end LeanProofs.IPRA.Foundations.FamilyComposition
