import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathSums

/-! At each choice word split out the sample-independent coefficient
product before reassembling the monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Totatives (sg_lt sg_le)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def atomTerms (C P : PTm 3) : PTm 3 :=
  multiply (inst3 C (var 0) (var 1) (sndT (var 2))) P

theorem atom_terms_at (C P : PTm 3) (q j d x : PTm n) :
    Γ ⊢[PRAAx] inst3 (atomTerms C P) q j (pairT d x) ≐
      multiply (inst3 C q j x) (inst3 P q j (pairT d x)) := by
  ipra_eval [atomTerms,subst_inst3,subst_multiply]
  exact multiply_congr (congrInst3 C (.eqRefl _) (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

theorem atom_terms_product (C P : PTm 3) (L h w d x : PTm n) :
    Γ ⊢[PRAAx] pickProduct (atomTerms C P) L h w (pairT d x) ≐
      multiply (pickProduct C L h w x) (pickProduct P L h w (pairT d x)) := by
  ipra_induct_upto h using [subst_pickProduct,subst_multiply,subst_pairT]
  · refine (product_zero _ _).eqTrans (Prf.eqTrans ?_
      (multiply_congr (product_zero _ _).eqSymm (product_zero _ _).eqSymm))
    exact (RationalSumConstants.multiply_one_right scalarOne
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))).eqSymm
  · ipra_step [ih,_hj] using [subst_pickProduct,subst_multiply,subst_pairT]
    refine (pick_product_next _ _ _ _ _).eqTrans
      ((multiply_congr ih (atom_terms_at _ _ _ _ _ _)).eqTrans ?_)
    exact (multiply_pair_swap _ _ _ _).eqTrans
      (multiply_congr (pick_product_next _ _ _ _ _).eqSymm (pick_product_next _ _ _ _ _).eqSymm)

#print axioms atom_terms_at
#print axioms atom_terms_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
