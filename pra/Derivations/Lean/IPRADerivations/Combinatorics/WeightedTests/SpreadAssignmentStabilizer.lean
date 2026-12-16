import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentAction
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentTags

/-! # Stabilizer test for a nonzero slot label

The relative translate fixes the requested label exactly when the two
translates agree on it. This uses the action law only at that label. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit (stabilizes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A V p : PTm 2} {G q f L u z g h j x y k M t : PTm n}

theorem stabilizes_of_laws (a : Γ ⊢[PRAAx] laws p V G q f L u z)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j f)
    (hd : Γ ⊢[PRAAx] lt (inst2 A zero (request x y k j M z t)) q)
    (pos : Γ ⊢[PRAAx] le one (inst2 A zero (request x y k j M z t))) :
    let r := request x y k j M z t
    Γ ⊢[PRAAx] stabilizes (orbit V A) (inst2 p h (pairT g u)) r ≐
      eqb (inst2 (orbit V A) h r) (inst2 (orbit V A) g r) := by
  intro r
  have live (s : PTm n) : Γ ⊢[PRAAx] inst2 (orbit V A) s r ≐
      inst2 V s (pairT j (pairT (inst2 A zero r) z)) :=
    (orbit_at V A s x y k j M z t).eqTrans (action_live V s j z pos)
  exact (Common.congrEqb (live _) (live zero)).eqTrans
    ((laws_at a hg hh hj hd pos).andE₂.eqSymm.eqTrans (Common.congrEqb (live h) (live g)).eqSymm)

#print axioms stabilizes_of_laws

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
