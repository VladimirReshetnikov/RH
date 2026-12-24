import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOppositeLift
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPairedRows
import IPRADerivations.Foundations.SignedReverseSum

/-! # The floor difference on a residue class

Sum over the lifts of a. For the second quotient the lift index runs
backwards in the class N−a. This gives the paired row up to a signed
multiple of m, with the witness obtained by summing the power errors. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m a p : PTm n}

def diffBody : ZB := ZB.bundle (k := 5)
  (floorDiffTerm (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0))

def diffErrorBody : ZB := ZB.bundle (k := 5)
  (floorDiffError (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0))

def floorDifference (N m c e a p : PTm n) :=
  diffBody.sum m (filterData N m c e a p)
ipra_subst floorDifference [ZB.subst_sum,subst_filterData]

def floorRemainder (N m c e a p : PTm n) :=
  diffErrorBody.sum m (filterData N m c e a p)
ipra_subst floorRemainder [ZB.subst_sum,subst_filterData]

theorem diff_at (N m c e a p j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (diffBody.val j (filterData N m c e a p)) (floorDiffTerm N m c e a p j) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 5)
    (floorDiffTerm (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0)) j ![N,m,c,e,a,p]
  rw [subst_floorDiffTerm] at h
  exact h

theorem diff_error_at (N m c e a p j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (diffErrorBody.val j (filterData N m c e a p)) (floorDiffError N m c e a p j) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 5)
    (floorDiffError (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 0)) j ![N,m,c,e,a,p]
  rw [subst_floorDiffError] at h
  exact h

private theorem filtered_at (N m c e a p j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((ZB.ofNat filterBody).val j (filterData N m c e a p))
      (ZT.ofNat (filtered N m c e a p j)) :=
  ZT.eq_of_parts (filter_at N m c e a p j) (by simp [ZT.ofNat,ZB.ofNat,ZB.val,inst2]; exact .eqRefl _)

private theorem entry_relation (c e : PTm n) {j : PTm n} (ha : Γ ⊢[PRAAx] le a N)
    (hj : Γ ⊢[PRAAx] lt j m) (div : Γ ⊢[PRAAx] dvd p m) :
    Γ ⊢[PRAAx] ZT.eq (diffBody.val j (filterData N m c e a p))
      ((ZB.ofNat filterBody).val j (filterData N m c e a p) -
        sign e * (ZB.ofNat filterBody).val (monus m (succ j)) (filterData N m c e (monus N a) p) +
        ZT.ofNat m * diffErrorBody.val j (filterData N m c e a p)) := by
  ipra_zlc diff_at (Γ := Γ) N m c e a p j + floor_diff_term c e ha hj div -
    filtered_at (Γ := Γ) N m c e a p j + ZT.toZ Γ (sign e) *
      filtered_at (Γ := Γ) N m c e (monus N a) p (monus m (succ j)) -
    𝔞 m * diff_error_at (Γ := Γ) N m c e a p j

theorem floor_difference (c e : PTm n) (ha : Γ ⊢[PRAAx] le a N) (div : Γ ⊢[PRAAx] dvd p m) :
    Γ ⊢[PRAAx] ZT.eq (floorDifference N m c e a p)
      (paired N m c e a p + ZT.ofNat m * floorRemainder N m c e a p) := by
  have h := ZB.sum_reverse_linear (Γ := Γ) diffBody (ZB.ofNat filterBody)
    (ZB.ofNat filterBody) diffErrorBody m (filterData N m c e a p) (filterData N m c e a p)
    (filterData N m c e (monus N a) p) (filterData N m c e a p) (sign e) (ZT.ofNat m) (by
      ipra_enter [hj] with [ha,div] using [subst_filterData,subst_sign,ZT.subst_ofNat,dvd,rem,subst_ap2]
      exact entry_relation _ _ ha hj div)
  apply ZT.derive
  simp only [floorDifference,floorRemainder,paired,unitSum,ZT.toZ_eq h,ZT.toZ_add,ZT.toZ_sub,
    ZT.toZ_mul,ZB.toZ_sum_ofNat,ZT.toZ_ofNat]

#print axioms subst_floorDifference
#print axioms subst_floorRemainder
#print axioms diff_at
#print axioms diff_error_at
#print axioms floor_difference

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
