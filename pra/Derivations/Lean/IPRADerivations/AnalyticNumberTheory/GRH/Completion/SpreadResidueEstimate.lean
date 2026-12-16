import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueWeight

/-! Integer analogue of the additive-character estimate for two
orbits. If both stabilizer masses are at most H and R² bounds the
size of the ambient space, q times the mass of the zero pairings
is at most the total mass plus (q−1)RH. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit

open_ipra
open SpreadResidueGram (gain loss)
open SpreadResidueReindex (translations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem zero_mass (V : ZB3) (p inv w D X Y : PTm 2) (G N q R L x u y H : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hR : Γ ⊢[PRAAx] le one R) (hN : Γ ⊢[PRAAx] le N (R*R))
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (a : Γ ⊢[PRAAx] certified V p w D X Y G N q L x u y)
    (sx : Γ ⊢[PRAAx] le (mass w X G u y) H) (sy : Γ ⊢[PRAAx] le (mass w Y G u y) H) :
    Γ ⊢[PRAAx] le (q*hits w D X Y G u y) (ap2 (sumF w) G u+pred q*R*H) := by
  have e := positive V p inv w D X Y G N q R L x u y hG hq hL perm a
  exact hits_of_credits _ _ _ _ _ _ _ _ _ _ _ hq hR hN sx sy e

#print axioms zero_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit
