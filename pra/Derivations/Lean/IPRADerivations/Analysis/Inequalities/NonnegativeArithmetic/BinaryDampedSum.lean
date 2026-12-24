import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedGap
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumScaledGap
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteGap

/-! # Comparing finite sums after truncating a product

At a row of norm u, compare the retained weight of qu with the product
of the two weights. The majorants h and w are the original reciprocal
and damped weight of u. Rows excluded from both sums can carry any
nonnegative majorants, so one table suffices for many different subsets. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_sub_le)
open RationalArgmin (rationalEq rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (subtract rationalEq_multiply_congr rationalEq_refl)
open RationalFiniteSum (sum scaled_gap)
open RationalGaussianEmbedding (scalarZero)
open RationalTwoSidedGap (gap transport)

variable {M : PRAModel} {x : M.V} {m V q a b h w : PTm 1}

def row (M : PRAModel) (x : M.V) (m V q a b h w : PTm 1) : Prop :=
  let D := pw two V
  (rationalEq a scalarZero ∈ theory M x ∧ rationalEq b scalarZero ∈ theory M x ∧
    rationalLE scalarZero h ∈ theory M x ∧ rationalLE scalarZero w ∈ theory M x) ∨
  ∃ u, le one u ∈ theory M x ∧ rationalEq h (fraction one u) ∈ theory M x ∧
    rationalEq w (damped m D u) ∈ theory M x ∧
    rationalEq b (multiply (damped m D q) (damped m D u)) ∈ theory M x ∧
    (rationalEq a (damped m D (q*u)) ∈ theory M x ∨
      le (pw two (m*V)) (q*u) ∈ theory M x ∧ rationalEq a scalarZero ∈ theory M x)

theorem row.estimate (r : row M x m V q a b h w)
    (hm : le two m ∈ theory M x) (hq : le one q ∈ theory M x) :
    gap a b (multiply (fraction one (pw two V*q)) h) ∈ theory M x := by
  rcases r with ⟨ha,hb,hh,_⟩ | ⟨u,hu,hh,_,hb,ha|⟨cut,ha⟩⟩
  · ipra_derive [hq,ha,hb,hh]
    exact transport ha.eqSymm hb.eqSymm (rationalEq_refl _)
      (omitted (Common.one_le_mul _ _ (pw_one_le Common.one_le_two V) hq) hh)
  · ipra_derive [hm,hq,hu,ha,hb,hh]
    exact transport ha.eqSymm hb.eqSymm (rationalEq_multiply_congr (rationalEq_refl _) hh.eqSymm)
      (retained hm (pw_one_le Common.one_le_two V) hq hu)
  · ipra_derive [hm,hq,hu,ha,hb,hh,cut]
    exact transport ha.eqSymm hb.eqSymm (rationalEq_multiply_congr (rationalEq_refl _) hh.eqSymm)
      (discarded (le_trans Common.one_le_two hm) hq hu cut)

def rows (M : PRAModel) (x : M.V) (m V q N : PTm 1) (A B H W : PTm 2) : Prop :=
  ∀ i, lt i N ∈ theory M x → row M x m V q (inst2 A i (var 0)) (inst2 B i (var 0))
    (inst2 H i (var 0)) (inst2 W i (var 0))

theorem rows.error {A B H W : PTm 2} {N U : PTm 1} (r : rows M x m V q N A B H W)
    (hm : le two m ∈ theory M x) (hq : le one q ∈ theory M x)
    (mass : rationalLE (sum H N (var 0)) (fraction U one) ∈ theory M x) :
    rationalLE (scalarAbs (subtract (sum B N (var 0)) (sum A N (var 0))))
      (fraction U (pw two V*q)) ∈ theory M x := by
  let Q := pw two V*q
  have hd : le one (inst1 Q (var 0)) ∈ theory M x := by
    rw [inst1_var]
    ipra_derive [hq]
    exact Common.one_le_mul _ _ (pw_one_le Common.one_le_two V) hq
  have close := scaled_gap (f := A) (g := B) hd mass fun i hi => by
    rw [inst1_var]
    exact (r i hi).estimate hm hq
  rw [inst1_var] at close
  ipra_derive [close]
  exact abs_sub_le close.andE₂ close.andE₁

#print axioms row.estimate
#print axioms rows.error

end LeanProofs.IPRA.Analysis.BinaryDamping
