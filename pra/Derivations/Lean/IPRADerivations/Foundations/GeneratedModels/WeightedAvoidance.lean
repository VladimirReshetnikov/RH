import IPRADerivations.Foundations.GeneratedModels.WeightedSelection
import IPRADerivations.Foundations.RatioExponentBound

/-! # Extracting a selected row outside two tests

Let T be contained in C and suppose every row in F and T is in G.
To find a row of F outside G and C, it suffices that the weight
of F relative to G exceed the weight of C relative to T. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory mem_neg_iff)
open ModelCompleteness (PRAModel)

variable {D : PRAModel} {x : D.V} {N z : PTm 1} {U F G C T : PTm 2}

theorem avoid
    (incl : ∀ i, lt i N ∈ theory D x → selected D x T i z → selected D x C i z)
    (both : ∀ i, lt i N ∈ theory D x → selected D x F i z → selected D x T i z → selected D x G i z)
    (gap : lt (weight U G N z * weight U C N z) (weight U F N z * weight U T N z) ∈ theory D x) :
    ∃ i, lt i N ∈ theory D x ∧ selected D x F i z ∧ ¬selected D x G i z ∧ ¬selected D x C i z := by
  by_contra miss
  have bound : le (weight U F N z * weight U T N z) (weight U G N z * weight U C N z)
      ∈ theory D x := by
    apply product_pair_le
    intro i hi
    by_cases fg : selected D x F i z → selected D x G i z
    · ipra_derive [a := factor_le U fg,b := factor_le U (incl i hi)]
      exact Common.mul_le_mul a b
    obtain ⟨f,g⟩ := Classical.not_imp.mp fg
    have c : selected D x C i z := Classical.byContradiction fun no => miss ⟨i,hi,f,g,no⟩
    have fc : selected D x F i z → selected D x C i z := fun _ => c
    ipra_derive [a := factor_le U fc,b := factor_le U (both i hi f)]
    exact le_congr (.eqRefl _) (mul_comm _ _) (Common.mul_le_mul a b)
  have bad : neg (lt (weight U G N z * weight U C N z) (weight U F N z * weight U T N z))
      ∈ theory D x := by
    ipra_derive [bound]
    exact .impI (le_lt_absurd _ bound.wk Prf.hyp0)
  exact mem_neg_iff.mp bad gap

/-- A smaller exponent forces the first gap. Equal positive exponents
bound the second ratio by P Q, so a single cutoff suffices. -/
theorem avoid_of_estimates {n r m A B P Q L : PTm 1} (U : PTm 2)
    (incl : ∀ i, lt i N ∈ theory D x → selected D x T i z → selected D x C i z)
    (both : ∀ i, lt i N ∈ theory D x → selected D x F i z → selected D x T i z → selected D x G i z)
    (strict : lt n r ∈ theory D x) (pos : le one m ∈ theory D x)
    (cut : lt (A * pw (P*Q) n * pw (A * pw (P*Q) n * B) n) L ∈ theory D x)
    (lo : le (L * pw (denominator U N z) n) (A * pw (weight U F N z) n) ∈ theory D x)
    (hi : le (pw (weight U G N z) r) (B * L * pw (denominator U N z) r) ∈ theory D x)
    (base : le (L * pw (denominator U N z) m) (P * pw (weight U T N z) m) ∈ theory D x)
    (extra : le (pw (weight U C N z) m) (Q * L * pw (denominator U N z) m) ∈ theory D x) :
    ∃ i, lt i N ∈ theory D x ∧ selected D x F i z ∧ ¬selected D x G i z ∧ ¬selected D x C i z := by
  refine avoid (U := U) incl both ?_
  have hd := positive (D := D) (x := x) U N z
  have hg := denominator_le (D := D) (x := x) U G N z
  have ht := denominator_le (D := D) (x := x) U T N z
  ipra_derive [hd,hg,ht,strict,pos,cut,lo,hi,base,extra]
  have big := Order.lt_of_mul_lt_mul_right (RatioExponentBound.gap hd hd hg strict cut lo hi)
  have small := RatioExponentBound.excess pos base extra
  have bound : _ ⊢[PRAAx] le (weight U C N z) (P*Q * weight U T N z) :=
    Common.mul_cancel_le hd (le_congr (mul_comm _ _) (by ipra_ring) small)
  refine lt_of_le_of_lt ?_ (Order.mul_lt_mul_right (le_trans hd ht) big)
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left _ bound)

#print axioms avoid
#print axioms avoid_of_estimates

end LeanProofs.IPRA.Foundations.WeightedSelection
