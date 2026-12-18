import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnMass
import IPRADerivations.Analysis.Optimization.RationalIntervalMaximum

/-! # The least common mass bound for a nonempty family of columns -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalIntervalMaximum (peak point upper attained in_range subst_peak)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B X r W : PTm n}

def massAt : PTm 2 := mass (fstT (var 1)) (sndT (var 1)) (var 0)

def maximum (B X r : PTm n) := peak massAt zero r (pairT B X)
ipra_subst maximum

theorem massAt_eval (B X j : PTm n) :
    Γ ⊢[PRAAx] inst2 massAt j (pairT B X) ≐ mass B X j := by
  ipra_eval [massAt]

theorem bounded_maximum (B X r : PTm n) :
    Γ ⊢[PRAAx] bounded B X r (maximum B X r) := by
  unfold bounded
  ipra_enter [hj] using [subst_mass,subst_rationalLE,subst_maximum]
  exact rationalLE_congr (massAt_eval _ _ _) (.eqRefl _) (upper _ _ (zero_le _) hj)

theorem maximum_le (hr : Γ ⊢[PRAAx] le one r) (h : Γ ⊢[PRAAx] bounded B X r W) :
    Γ ⊢[PRAAx] rationalLE (maximum B X r) W := by
  have hj := (in_range (r := zero) massAt (pairT B X) hr).andE₂
  have e := (attained (r := zero) massAt (pairT B X) hr).eqTrans (massAt_eval _ _ _)
  refine rationalLE_congr e.eqSymm (.eqRefl _) ?_
  ipra_elim h at (point massAt zero r (pairT B X)) with [hj] using [bounded]

#print axioms bounded_maximum
#print axioms maximum_le

end LeanProofs.IPRA.Analysis.RationalColumnMass
