import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCatalogueSum

/-! A mask shared by a whole row can be put on the scalar before summing. The inner sum can then be computed in the naturals. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_add add_congr)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_add natCode_congr)
open RationalFiniteSum (subst_sum)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)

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
  ipra_induct_upto m using [subst_sum,subst_multiply,subst_onTarget,subst_natCode]
  · refine (RationalGaussianRealPart.rational_sum_zero f x).eqTrans ?_
    exact (multiply_zero_right _).eqSymm.eqTrans
      (multiply_congr (.eqRefl _) (natCode_congr (sum_zero g y).eqSymm))
  · ipra_step [ih,hr] using [subst_sum,subst_multiply,subst_onTarget,subst_natCode]
    have last := (h.allOpen.wk.wk.impE hr).eqTrans (onTarget_product _ _ _ _ _ _)
    refine (RationalFiniteSum.sum_succ _ _ _).eqTrans ((add_congr ih last).eqTrans ?_)
    refine (multiply_add _ _ _).eqSymm.eqTrans (multiply_congr (.eqRefl _) ?_)
    exact (natCode_add _ _).eqTrans (natCode_congr (sum_succ' g _ _).eqSymm)

#print axioms onTarget_product
#print axioms sum_scaled_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
