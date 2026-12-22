import IPRADerivations.Core.ProductFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowFactorial
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowPowers
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector

/-! # Projecting a factorial onto weighted primes in a reciprocal window

For `p = i+1` and `i < Y` use a weight `w(i,z)` fixed across all powers
of `p`. In the weighted product the factorial exponent splits into the
window exponent and two corrections. The prime indicator masks every
other index. All the products are positive, even for an empty range.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace AnalyticNumberTheory.ReciprocalWindow

open LeanProofs.IPRA.Analysis.Products (fact)
open FactorialLcm (layers excess subst_layers subst_excess)
open FactorVector (f_zero subst_isP)
open Valuation (val subst_val isP isP_01 prime_of_isP)

/-- The two input programs are indexed differently. The weight is
read at the slot `i` and the exponent profile at its base `p = i+1`. -/
def projectedRow (w e : PTm 2) : PTm 2 :=
  let p : PTm 2 := succ (var 0)
  pw p (isP p * (inst2 w (var 0) (fstT (var 1)) * inst2 e p (sndT (var 1))))

def projectedProduct (w e : PTm 2) (X Y z : PTm n) :=
  ap2 (prodF (projectedRow w e)) Y (pairT z (pairT X Y))

ipra_subst projectedProduct

theorem projected_row_at (w e : PTm 2) (i z t : PTm n) :
    Γ ⊢[PRAAx] inst2 (projectedRow w e) i (pairT z t) ≐
      pw (succ i) (isP (succ i) * (inst2 w i z * inst2 e (succ i) t)) := by
  ipra_eval! [projectedRow,pw,subst_isP,subst_inst2]

theorem projected_positive (w e : PTm 2) (X Y z : PTm n) :
    Γ ⊢[PRAAx] le one (projectedProduct w e X Y z) := by
  unfold projectedProduct
  refine prod_one_le_bounded _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,one]
  exact le_congr (.eqRefl _) (projected_row_at w e _ _ _).eqSymm
    (pw_one_le (Common.one_le_succ _) _)

def factorialProfile : PTm 2 :=
  val (var 0) (fact (fstT (var 1)*sndT (var 1)))

def windowProfile : PTm 2 :=
  let X : PTm 2 := fstT (var 1)
  let Y : PTm 2 := sndT (var 1)
  width X Y (var 0) + higher X Y (var 0) Y

def correctionProfile : PTm 2 :=
  let X : PTm 2 := fstT (var 1)
  let Y : PTm 2 := sndT (var 1)
  layers (var 0) (X*Y) X + excess (var 0) (X*Y) Y X

theorem factorial_profile_at (X Y p : PTm n) :
    Γ ⊢[PRAAx] inst2 factorialProfile p (pairT X Y) ≐ val p (fact (X*Y)) := by
  ipra_eval [factorialProfile,subst_val,fact]

theorem window_profile_at (X Y p : PTm n) :
    Γ ⊢[PRAAx] inst2 windowProfile p (pairT X Y) ≐ width X Y p + higher X Y p Y := by
  ipra_eval [windowProfile,subst_width,subst_higher]

theorem correction_profile_at (X Y p : PTm n) :
    Γ ⊢[PRAAx] inst2 correctionProfile p (pairT X Y) ≐
      layers p (X*Y) X + excess p (X*Y) Y X := by
  ipra_eval [correctionProfile,subst_layers,subst_excess]

private theorem profiles_add (X Y p : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hxy : Γ ⊢[PRAAx] le X Y) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] inst2 factorialProfile p (pairT X Y) ≐
      inst2 windowProfile p (pairT X Y) + inst2 correctionProfile p (pairT X Y) := by
  refine (factorial_profile_at X Y p).eqTrans ((factorial_higher X Y p hx hxy hp).eqTrans
    (.eqTrans ?_ (congrAdd (window_profile_at X Y p).eqSymm (correction_profile_at X Y p).eqSymm)))
  ipra_ring

/-- Factor the prime projection of `(XY)!` into the weighted product of
all window powers and the weighted product of the two omitted parts. -/
theorem projected_factorial (w : PTm 2) (X Y z : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] projectedProduct w factorialProfile X Y z ≐
      projectedProduct w windowProfile X Y z * projectedProduct w correctionProfile X Y z := by
  unfold projectedProduct
  refine prod_mul_of ?_
  ipra_enter [_hi] with [hx,hxy] using [subst_pairT]
  ipra_scope i _ _ shifting [X,Y,z]
  let p := succ i
  let t := pairT X' Y'
  refine (projected_row_at w factorialProfile i z' t).eqTrans (.eqTrans ?_
    (congrMul (projected_row_at w windowProfile i z' t).eqSymm
      (projected_row_at w correctionProfile i z' t).eqSymm))
  ipra_cases (isP_01 p) as [off,on] with [hx,hxy]
  · exact (f_zero off).eqTrans ((congrMul (f_zero off) (f_zero off)).eqTrans (one_mul _)).eqSymm
  · have split := profiles_add X' Y' p hx hxy (prime_of_isP on)
    refine .eqTrans ?_ (pw_add _ _ _)
    refine congrAp2 powF ((congrMul (.eqRefl _) (congrMul (.eqRefl _) split)).eqTrans ?_) (.eqRefl _)
    ipra_ring

#print axioms projected_positive
#print axioms projected_factorial

end AnalyticNumberTheory.ReciprocalWindow
end LeanProofs.IPRA
