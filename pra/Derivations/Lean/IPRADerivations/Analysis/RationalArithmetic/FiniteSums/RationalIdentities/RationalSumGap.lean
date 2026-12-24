import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Core.BindTactic

/-! # Summing a pointwise rational upper bound with an additive error -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (add subst_add)
open RationalSumAdditivity (addedBody added_term sum_additive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def upperGap (f g e : PTm 2) (N x : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalLE (inst2 f (var 0) (Syn.shift x))
      (add (inst2 g (var 0) (Syn.shift x)) (inst2 e (var 0) (Syn.shift x))))

ipra_subst upperGap [subst_rationalLE,subst_add,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem sum_gap {f g e : PTm 2} {N x : PTm n} (h : Γ ⊢[PRAAx] upperGap f g e N x) :
    Γ ⊢[PRAAx] rationalLE (sum f N x) (add (sum g N x) (sum e N x)) := by
  refine rationalLE_congr (.eqRefl _) (sum_additive g e N x x)
    (sum_monotone f (addedBody g e) N x (pairT x x) ?_)
  unfold termwiseLE
  ipra_bind i hi shifting [x] using [subst_rationalLE,subst_term,subst_pairT]
  exact rationalLE_congr (.eqRefl _) (added_term g e i x' x').eqSymm (h.allOpen.wk.impE hi)

#print axioms subst_upperGap
#print axioms sum_gap

end LeanProofs.IPRA.Analysis.RationalFiniteSum
