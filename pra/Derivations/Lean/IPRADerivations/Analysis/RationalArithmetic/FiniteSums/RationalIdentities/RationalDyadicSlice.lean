import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegmentBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalFractionIncrement

/-! # The cost of doubling a prefix

The next C·2^t entries contribute at most C/D in total if each
is at most 1/(D·2^t). No sign assumption is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add)
open RationalOrderLaws (rationalLE_add_nonneg)
open RationalSumSegments (sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def window (f : PTm 2) (C t y : PTm n) := sum f (C * pw two t) y

ipra_subst window [subst_sum,pw]

theorem window_congr (f : PTm 2) (C y : PTm n) {t k : PTm n}
    (h : Γ ⊢[PRAAx] t ≐ k) :
    Γ ⊢[PRAAx] window f C t y ≐ window f C k y :=
  sum_congr f (congrMul (.eqRefl _) (congrAp2 powF h (.eqRefl _))) (.eqRefl _)

theorem window_zero (f : PTm 2) (C y : PTm n) :
    Γ ⊢[PRAAx] window f C zero y ≐ sum f C y :=
  sum_congr f ((congrMul (.eqRefl _) (pw_zero two)).eqTrans (Common.mul_one_right C)) (.eqRefl _)

private theorem twice (C t : PTm n) : Γ ⊢[PRAAx] C*pw two (succ t) ≐ C*pw two t + C*pw two t :=
    (congrMul (.eqRefl C) (pw_succ two t)).eqTrans (by ipra_ring)

variable {M : PRAModel} {x : M.V} {f : PTm 2} {t C y D : PTm 1}

theorem window_step (hd : le one D ∈ theory M x)
    (rows : ∀ i, lt i (C*pw two t) ∈ theory M x →
      rationalLE (inst2 f (C*pw two t+i) y) (fraction one (D*pw two t)) ∈ theory M x) :
    rationalLE (window f C (succ t) y) (add (window f C t y) (fraction C D)) ∈ theory M x := by
  have den := ipra_fact [hd] => Common.one_le_mul _ _ hd (pw_one_le Common.one_le_two t)
  have block := segment_fraction_bound den rows
  ipra_derive [block,hd,den]
  refine rationalLE_congr (sum_congr f (twice C t).eqSymm (.eqRefl _)) (.eqRefl _) (transitive block ?_)
  refine rationalLE_add_nonneg (reflexive _) (fraction_order _ _ _ _ den hd ?_)
  ipra_le!

#print axioms window_congr
#print axioms window_zero
#print axioms window_step

end LeanProofs.IPRA.Analysis.RationalFiniteSum
