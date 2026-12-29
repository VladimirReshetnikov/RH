import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnUnitValue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMassSum

/-! # Scalar sums directly on packed matrices

An arbitrary weight can be applied to the original values on
units. Passing through the normalized tuple density gives the same
sum, with no remaining factor of the group order. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 20200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open PackedRectangle (size subst_size)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq rationalEq_refl)
open RationalFiniteSum (sum subst_sum termwiseEq subst_term sum_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k : PTm n}

def unitTerms (W D : PTm 2) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  multiply (inst2 W (var 0) (sndT v)) (unitValue D (fstT u) (sndT u) (fstT v) (var 0))

def unitSum (W D : PTm 2) (p m x w : PTm n) :=
  sum (unitTerms W D) (size p m m) (massData p m x w)

ipra_subst unitSum [subst_sum,subst_size,subst_massData]

theorem unitTerms_at (W D : PTm 2) (p m x w k : PTm n) :
    Γ ⊢[PRAAx] inst2 (unitTerms W D) k (massData p m x w) ≐
      multiply (inst2 W k w) (unitValue D p m x k) := by
  ipra_eval! [unitTerms,massData,subst_multiply,subst_inst2,subst_unitValue]

theorem massTerms_density (W D : PTm 2) (x w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] lt k (size p m m)) :
    Γ ⊢[PRAAx] inst2 (massTerms W (unitDensity D)) k (massData p m (densityArgs p m x) w) ≐
      inst2 (unitTerms W D) k (massData p m x w) :=
  ipra_chain [massTerms_at _ _ _ _ _ _ _,multiply_rationalEq_congr (rationalEq_refl _)
    (tupleMass_density D x hp hm hk),← unitTerms_at _ _ _ _ _ _ _]

theorem massSum_density (W D : PTm 2) (x w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] massSum W (unitDensity D) p m (densityArgs p m x) w ≐ unitSum W D p m x w := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hk] with [hp,hm] using [subst_term,subst_rationalEq,subst_massData,subst_densityArgs,subst_size]
  exact rationalEq_of_eq (massTerms_density W D _ _ hp hm hk)

#print axioms unitTerms_at
#print axioms massTerms_density
#print axioms massSum_density

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
