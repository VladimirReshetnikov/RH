import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOrderSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitRestriction

/-! # A floor difference evaluated on the units of the full modulus

The coefficient array x is indexed by the representatives u below L.
Restricting x to units implements the sum over the invertible classes.
The action on the argument of the floor difference is multiplication by t. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open SignedUnitPermutation (params subst_params unitPart unmask unit_part_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L u : PTm n}

def gapRows : ZB := ZB.bundle (k := 2)
  (floorGap (var 1) (var 2) (rem (var 3 * var 0) (var 1)))

theorem gap_at (L c t u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (gapRows.val u (params L c t)) (floorGap L c (rem (t*u) L)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 2)
    (floorGap (var 1) (var 2) (rem (var 3 * var 0) (var 1))) u ![L,c,t]
  simp only [subst_floorGap,rem,subst_ap2,PTm.subst_mul,Syn.subst_var,Matrix.cons_val] at h
  exact h

def translatedUnitSum (x : ZB) (t L c w : PTm n) :=
  ZB.dot gapRows (unitPart x) L (params L c t) (pairT L w)
ipra_subst translatedUnitSum [ZB.subst_dot,subst_pairT,subst_params]

def unitRow (x : ZB) := ZB.dotBody gapRows (unitPart x)
def unitArgs (t L c w : PTm n) := pairT (params L c t) (pairT L w)
ipra_subst unitArgs [subst_params,subst_pairT]

theorem unit_row_at (x : ZB) (t c w : PTm n) (good : Γ ⊢[PRAAx] gcd u L ≐ one) :
    Γ ⊢[PRAAx] ZT.eq ((unitRow x).val u (unitArgs t L c w))
      (floorGap L c (rem (t*u) L) * x.val u w) := by
  apply ZT.derive
  unfold unitRow unitArgs
  rw [ZT.toZ_eq (ZB.dot_at _ _ _ _ _),ZT.toZ_mul,ZT.toZ_eq (gap_at _ _ _ _),
    ZT.toZ_eq (unmask x w good),ZT.toZ_mul]

theorem unit_row_off (x : ZB) (t c w : PTm n) (off : Γ ⊢[PRAAx] neg (gcd u L ≐ one)) :
    Γ ⊢[PRAAx] ZT.eq ((unitRow x).val u (unitArgs t L c w)) (ZT.ofNat zero) := by
  ipra_zlc [unitRow,unitArgs] ZB.dot_at (Γ := Γ) gapRows (unitPart x) (params L c t) (pairT L w) u +
    ZT.toZ Γ (gapRows.val u (params L c t)) * unit_part_off x w off

#print axioms gap_at
#print axioms subst_translatedUnitSum
#print axioms subst_unitArgs
#print axioms unit_row_at
#print axioms unit_row_off

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
