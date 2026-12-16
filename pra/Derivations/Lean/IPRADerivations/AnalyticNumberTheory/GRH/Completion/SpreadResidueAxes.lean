import IPRADerivations.Combinatorics.WeightedTests.SpreadAxisBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueEstimate

/-! For a pair of test vectors, charge the total mass on either
axis. Only the complement of the axes requires stabilizer bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueAxes

open_ipra
open SpreadResidueOrbit (certified mass hits vanishes_at zero_mass)
open SpreadResidueReindex (translations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def off (V : ZB3) (p w D X Y : PTm 2) (G N q L x u z H y v : PTm n) :=
  neg (zero ≐ y) ⟶ neg (zero ≐ v) ⟶
    certified V p w D X Y G N q L x u (query y v z) ⋏
    le (mass w X G u (query y v z)) H ⋏ le (mass w Y G u (query y v z)) H

ipra_subst off

theorem pointwise (V : ZB3) (p inv w D X Y : PTm 2) (G N q R L x u z H y v : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hR : Γ ⊢[PRAAx] le one R) (hN : Γ ⊢[PRAAx] le N (R*R))
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (a : Γ ⊢[PRAAx] off V p w D X Y G N q L x u z H y v) :
    Γ ⊢[PRAAx] le (q*hits w D X Y G u (query y v z))
      (limit q (ap2 (sumF w) G u) (R*H) y v) := by
  refine axes _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hy,hv] with [a,hG,hq,hL,hR,hN,perm]
  have r := (a.impE hy).impE hv
  refine le_congr (.eqRefl _) (congrAdd (.eqRefl _) (mul_assoc _ _ _)) ?_
  exact zero_mass V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG hq hL hR hN perm r.andE₁ r.andE₂.andE₁ r.andE₂.andE₂

#print axioms pointwise

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueAxes
