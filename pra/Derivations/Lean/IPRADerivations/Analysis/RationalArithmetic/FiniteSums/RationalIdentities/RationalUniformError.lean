import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumError
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteErrors

/-! # Uniform error bounds for rational finite sums

An error at most 1/D in each of N terms costs at most 1/T when
N T ≤ D. Taking D = (N+1) T also covers the empty sum. Taking
N = 2 gives the corresponding rule for joining two approximations. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open GaussianEuclideanDistanceName (fraction subst_fraction fraction_order)
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open RationalAbsoluteProduct (two_errors)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive)
open RationalArithmetic (add)
open RationalDivision (subtract subst_subtract)
open RationalNonnegativePowers (fraction_multiply fraction_congr)
open RationalNormalForm (normalize_well_formed)
open RationalSumConstants (constantBody term_constant sum_constant multiply_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {N x y z i T D : PTm n}

def near (x y T : PTm n) :=
  rationalLE (scalarAbs (subtract x y)) (fraction one T)

ipra_subst near [subst_rationalLE,subst_scalarAbs,subst_subtract,subst_fraction]

theorem near.congr {a b : PTm n} (ha : Γ ⊢[PRAAx] x ≐ a) (hb : Γ ⊢[PRAAx] y ≐ b)
    (h : Γ ⊢[PRAAx] near x y T) : Γ ⊢[PRAAx] near a b T := by
  ipra_rw [← ha,← hb] using [subst_near]
  exact h

def uniformError (F G : PTm 2) (N x y T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    near (inst2 F (var 0) (Syn.shift x)) (inst2 G (var 0) (Syn.shift y)) (Syn.shift T))

ipra_subst uniformError [Syn.subst_shift,Syn.shift_subst,subst_near,subst_inst2]

theorem uniformError.atIndex (h : Γ ⊢[PRAAx] uniformError F G N x y T)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] near (inst2 F i x) (inst2 G i y) T := by
  ipra_elim h at i with [hi] using [uniformError,subst_near,subst_inst2]

theorem constant_error_bound (ht : Γ ⊢[PRAAx] le one T) (hd : Γ ⊢[PRAAx] le one D)
    (cost : Γ ⊢[PRAAx] le (N*T) D) :
    Γ ⊢[PRAAx] rationalLE (sum constantBody N (fraction one D)) (fraction one T) := by
  have e := (sum_constant N (fraction one D) (normalize_well_formed _ _ hd)).eqTrans
    ((fraction_multiply one D N one hd (le_refl one)).eqTrans
      (fraction_congr (one_mul N) (Common.mul_one_right D)))
  exact rationalLE_congr e.eqSymm (.eqRefl _) (fraction_order N D one T hd ht
    (le_congr (mul_comm N T) (one_mul D).eqSymm cost))

theorem uniformError.bound_of_le (ht : Γ ⊢[PRAAx] le one T) (hd : Γ ⊢[PRAAx] le one D)
    (cost : Γ ⊢[PRAAx] le (N*T) D) (h : Γ ⊢[PRAAx] uniformError F G N x y D) :
    Γ ⊢[PRAAx] near (sum F N x) (sum G N y) T := by
  have row : Γ ⊢[PRAAx] errorRow F G constantBody N x y (fraction one D) := by
    unfold errorRow
    ipra_enter [hi] with [h] using [subst_uniformError,subst_rationalLE,subst_scalarAbs,
      subst_subtract,subst_inst2,subst_fraction]
    exact uniformError.atIndex h hi
  exact transitive (errorRow.bound row) (constant_error_bound ht hd cost)

theorem uniformError.bound (ht : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] uniformError F G N x y (succ N * T)) :
    Γ ⊢[PRAAx] near (sum F N x) (sum G N y) T :=
  uniformError.bound_of_le ht (Common.one_le_mul _ _ (Common.one_le_succ N) ht)
    (mul_le_mul_right T (le_succ_self N)) h

theorem near.join (ht : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] near x y (two*T)) (k : Γ ⊢[PRAAx] near y z (two*T)) :
    Γ ⊢[PRAAx] near x z T := by
  let c := fraction one (two*T)
  have hd := Common.one_le_mul two T Common.one_le_two ht
  have wf := normalize_well_formed (ZT.ofNat one) (two*T) hd
  have e : Γ ⊢[PRAAx] sum constantBody two c ≐ add c c := by
    refine (sum_succ constantBody one c).eqTrans ?_
    rw [term_constant]
    exact add_congr ((sum_constant one c wf).eqTrans (multiply_one_right c wf)) (.eqRefl _)
  exact transitive (two_errors h k)
    (rationalLE_congr e (.eqRefl _) (constant_error_bound ht hd (le_refl (two*T))))

#print axioms near.congr
#print axioms uniformError.atIndex
#print axioms constant_error_bound
#print axioms uniformError.bound_of_le
#print axioms uniformError.bound
#print axioms near.join

end LeanProofs.IPRA.Analysis.RationalFiniteSum
