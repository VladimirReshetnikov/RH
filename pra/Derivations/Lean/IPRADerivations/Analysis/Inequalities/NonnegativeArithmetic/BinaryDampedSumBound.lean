import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedMonotone
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumInterval

/-! # Bounding both sums by the original damped mass

Replacing u by qu or multiplying the weight of u by the weight of q
can only decrease a nonnegative contribution. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalArgmin (rationalEq rationalLE eq_le)
open RationalFiniteSum (sum sum_interval)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (product_nonneg rationalLE_of_rationalEq rationalLE_of_rationalEq_left
  rationalLE_of_rationalEq_right)

variable {M : PRAModel} {x : M.V} {m V q a b h w : PTm 1}

private theorem zero_interval (ha : rationalEq a scalarZero ∈ theory M x)
    (hw : rationalLE scalarZero w ∈ theory M x) :
    (rationalLE scalarZero a ⋏ rationalLE a w) ∈ theory M x :=
  ipra_fact [ha,hw] => Prf.andI (eq_le ha.eqSymm) (rationalLE_of_rationalEq_left ha.eqSymm hw)

theorem row.bounds (r : row M x m V q a b h w) (hq : le one q ∈ theory M x) :
    (rationalLE scalarZero a ⋏ rationalLE a w) ∈ theory M x ∧
    (rationalLE scalarZero b ⋏ rationalLE b w) ∈ theory M x := by
  rcases r with ⟨ha,hb,_,hw⟩ | ⟨u,hu,_,hw,hb,ha⟩
  · exact ⟨zero_interval ha hw,zero_interval hb hw⟩
  let D := pw two V
  constructor
  · rcases ha with ha | ⟨_,ha⟩
    · ipra_derive [hq,hu,hw,ha]
      have lo := (damped_bounds m D (Common.one_le_mul _ _ hq hu)).andE₁
      have hi := damped_antitone m D hu (le_congr (one_mul u) (.eqRefl _) (mul_le_mul_right u hq))
      exact .andI (rationalLE_of_rationalEq_right ha.eqSymm lo)
        (rationalLE_of_rationalEq ha.eqSymm hw.eqSymm hi)
    · apply zero_interval ha
      ipra_derive [hu,hw]
      exact rationalLE_of_rationalEq_right hw.eqSymm (damped_bounds m D hu).andE₁
  · ipra_derive [hq,hu,hw,hb]
    have lo := product_nonneg (damped_bounds m D hq).andE₁ (damped_bounds m D hu).andE₁
    exact .andI (rationalLE_of_rationalEq_right hb.eqSymm lo)
      (rationalLE_of_rationalEq hb.eqSymm hw.eqSymm (product_below m D hq hu))

theorem rows.bounds {A B H W : PTm 2} {N e : PTm 1} (r : rows M x m V q N A B H W)
    (hq : le one q ∈ theory M x) (mass : rationalLE (sum W N (var 0)) e ∈ theory M x) :
    (rationalLE scalarZero (sum A N (var 0)) ⋏ rationalLE (sum A N (var 0)) e) ∈ theory M x ∧
    (rationalLE scalarZero (sum B N (var 0)) ⋏ rationalLE (sum B N (var 0)) e) ∈ theory M x :=
  ⟨sum_interval mass fun i hi => ((r i hi).bounds hq).1,
    sum_interval mass fun i hi => ((r i hi).bounds hq).2⟩

#print axioms row.bounds
#print axioms rows.bounds

end LeanProofs.IPRA.Analysis.BinaryDamping
