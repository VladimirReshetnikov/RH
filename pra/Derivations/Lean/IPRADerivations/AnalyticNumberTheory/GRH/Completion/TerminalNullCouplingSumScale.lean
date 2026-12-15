import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaledNaturalSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCatalogueSum

/-! A mask shared by a whole row can be put on the scalar before summing. The inner sum can then be computed in the naturals. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
  (sum_scaled_natural scaled_natural_sum)

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_add add_congr)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_congr)
open RationalFiniteSum (subst_sum)
open RationalDivision (multiply_zero_left)

theorem onTarget_product (d k j i c a : PTm n) :
    Γ ⊢[PRAAx] onTarget d k j i (multiply c a) ≐ multiply (onTarget d k j i c) a := by
  ipra_by_cases h : le k d with *
  · ipra_by_cases e : i ≐ j with *
    · exact (onTarget_hit _ _ _ _ _ h e).eqTrans
        (multiply_congr (onTarget_hit _ _ _ _ _ h e).eqSymm (.eqRefl _))
    exact (onTarget_index_miss _ _ _ _ _ e).eqTrans ((multiply_zero_left a).eqSymm.eqTrans
      (multiply_congr (onTarget_index_miss _ _ _ _ _ e).eqSymm (.eqRefl _)))
  exact (onTarget_degree_miss _ _ _ _ _ h).eqTrans ((multiply_zero_left a).eqSymm.eqTrans
    (multiply_congr (onTarget_degree_miss _ _ _ _ _ h).eqSymm (.eqRefl _)))

theorem sum_scaled_target (f g : PTm 2) (x y m d k j i c : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ onTarget (Syn.shift d) (Syn.shift k) (Syn.shift j)
        (Syn.shift i) (multiply (Syn.shift c) (natCode (inst2 g (var 0) (Syn.shift y)))))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f m x ≐
      onTarget d k j i (multiply c (natCode (ap2 (sumF g) m y))) := by
  refine Prf.eqTrans ?_ (onTarget_product _ _ _ _ _ _).eqSymm
  refine sum_scaled_natural _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_onTarget,subst_multiply,subst_natCode]
  exact (h.allOpen.wk.impE hi).eqTrans (onTarget_product _ _ _ _ _ _)

#print axioms onTarget_product
#print axioms sum_scaled_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
