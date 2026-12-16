import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerAbsorption
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkPanel

/-! Separate the scalar cosets inside the full fixer. Their cost is
bounded by the actual number selected times the identity weight. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkScalar

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (recorded action subst_recorded subst_action)
open SpreadPositiveWeight (coefficient)
open SpreadResidueCount (total restrict restrict_at)
open SpreadFixerAbsorption (remainder split)
open SpreadLinkEnergy (panel energy panel_energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def amount (C : Coordinates) (f scalar : PTm 2) (G y z u : PTm n) :=
  total f scalar G z u * inst2 (coefficient C) zero y

ipra_subst amount

variable (C : Coordinates) (T : PTm 3) (p inv U f scalar : PTm 2)
  (G L d y R z u : PTm n)
  (rows : Γ ⊢[PRAAx] recorded C T G L d y R)
  (act : Γ ⊢[PRAAx] action T p inv U G L d y)
  (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le one d)

include rows act hL hd

theorem scalar_cost :
    Γ ⊢[PRAAx] le (total (restrict (coefficient C) f) scalar G (pairT y z) u)
      (amount C f scalar G y z u) := by
  unfold amount total
  ipra_sum_lin on G [hs] with [rows,act,hL,hd] using [subst_recorded,subst_action]
  ipra_rw [restrict_at _ scalar _ _ _,restrict_at _ scalar _ _ _,restrict_at _ f _ _ _]
  exact le_congr (mul_assoc _ _ _) (.eqRefl _)
    (mul_le_mul_left _ (SpreadPositiveInteger.dominated C T _ _ _ _ _ rows hL hd p inv U _ act hs))

theorem full :
    Γ ⊢[PRAAx] le (total (coefficient C) f G y z)
      (energy (panel C) f (remainder scalar) G y z u + amount C f scalar G y z u) := by
  have hw := le_congr (.eqRefl _) rows.andE₂.andE₂.andE₁.eqSymm hd
  refine le_trans (split (restrict (coefficient C) f) scalar G (pairT y z) u) ?_
  exact le_congr (.eqRefl _) (congrAdd (panel_energy C f (remainder scalar) G y z u hw).eqSymm (.eqRefl _))
    (add_le_add_left _ (scalar_cost C T p inv U f scalar G L d y R z u rows act hL hd))

#print axioms full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkScalar
