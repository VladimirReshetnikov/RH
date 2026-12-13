import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathPick

/-! Replace every selected jump in a live outer path by its
unconditional product row. Both product lengths are internal. -/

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

def matchingPicks (f g : PTm 3) (M i u x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    inst3 f (var 0) (digit (Syn.shift M) (Syn.shift u) (var 0)) (Syn.shift x) ≐
    inst3 g (var 0) (digit (Syn.shift M) (Syn.shift u) (var 0)) (Syn.shift x))
ipra_subst matchingPicks [Syn.subst_shift,Syn.shift_subst]

theorem matching_products (f g : PTm 3) (M i u x : PTm n)
    (h : Γ ⊢[PRAAx] matchingPicks f g M i u x) :
    Γ ⊢[PRAAx] pickProduct f M i u x ≐ pickProduct g M i u x := by
  ipra_induct_upto i using [subst_pickProduct]
  · exact (product_zero _ _).eqTrans (product_zero _ _).eqSymm
  · ipra_step [ih,hj] with [h] using [subst_pickProduct,subst_matchingPicks]
    refine (pick_product_next _ _ _ _ _).eqTrans
      ((multiply_congr ih ?_).eqTrans (pick_product_next _ _ _ _ _).eqSymm)
    ipra_elim h at (var 0) with [hj] using [matchingPicks,subst_digit,subst_inst3]

theorem path_pick_product (p N A J B m R v i u X Y : PTm n)
    (nz : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero)) :
    Γ ⊢[PRAAx] xiPick p N X J Y m R v i u ≐
      pickProduct pathRows (xiChoices p N J m) i u (xiWalk p N X J Y m R v) := by
  apply matching_products
  unfold matchingPicks
  ipra_enter [hj] with [nz] using [subst_digit,subst_inst3,subst_xiChoices,subst_xiWalk,subst_xiPick,subst_scalarZero]
  exact path_pick_at _ _ _ _ _ _ _ _ _ _ _ _ _ nz hj

#print axioms matching_products
#print axioms path_pick_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
