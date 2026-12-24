import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorDifference

/-! # The translated difference of floors

The coefficient row acts on the actual floor difference and on the
paired sum with the same weights. The explicit multiple of m between
them works for every translating residue, including nonunits. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open NewtonUnitMatrix (action_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m a p : PTm n}

def diffRows : ZB := ZB.bundle (k := 4)
  (floorDifference (var 1) (var 2) (var 3) (var 4) (var 0) (var 5))
def errorRows : ZB := ZB.bundle (k := 4)
  (floorRemainder (var 1) (var 2) (var 3) (var 4) (var 0) (var 5))

theorem diff_row (N m c e p a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (diffRows.val a (unitData N m c e p)) (floorDifference N m c e a p) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (floorDifference (var 1) (var 2) (var 3) (var 4) (var 0) (var 5)) a ![N,m,c,e,p]
  rw [subst_floorDifference] at h
  exact h

theorem error_row (N m c e p a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (errorRows.val a (unitData N m c e p)) (floorRemainder N m c e a p) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (floorRemainder (var 1) (var 2) (var 3) (var 4) (var 0) (var 5)) a ![N,m,c,e,p]
  rw [subst_floorRemainder] at h
  exact h

private theorem row_eq (c e : PTm n) (ha : Γ ⊢[PRAAx] le a N) (div : Γ ⊢[PRAAx] dvd p m) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * diffRows.val a (unitData N m c e p))
      (ZT.ofNat one * pairedFloors.val a (unitData N m c e p) +
        ZT.ofNat m * errorRows.val a (unitData N m c e p)) := by
  ipra_zlc diff_row (Γ := Γ) N m c e p a + floor_difference c e ha div -
    paired_at (Γ := Γ) N m c e p a - 𝔞 m * error_row (Γ := Γ) N m c e p a

theorem translate_difference (c e v : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (div : Γ ⊢[PRAAx] dvd p m) :
    Γ ⊢[PRAAx] ZT.eq (translate diffRows N e v (unitData N m c e p))
      (translate pairedFloors N e v (unitData N m c e p) +
        ZT.ofNat m * translate errorRows N e v (unitData N m c e p)) := by
  have h := action_linear (Γ := Γ) diffRows pairedFloors errorRows N e v v v
    (unitData N m c e p) (unitData N m c e p) (unitData N m c e p)
    (ZT.ofNat one) (ZT.ofNat one) (ZT.ofNat m) (by
      ipra_enter [_hs,_us] with [hn,div] using [subst_unitData,dvd,rem,subst_ap2,ZT.subst_ofNat]
      exact row_eq _ _ (le_of_lt (div_mod_at (Common.pos_of_one_le hn)).andE₂) div)
  ipra_zlc [translate] 𝔞 (cofactor N e) * h

#print axioms diff_row
#print axioms error_row
#print axioms translate_difference

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
