import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathBlocks

/-! A single product over the i by (L+1) rectangle equals the
nested product over i outer slots and their respective inner powers. -/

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
open RationalScalarDeterminantGaussianEmbedding (product subst_product)
open RationalNormalForm (wellFormed subst_wellFormed)
open RationalArithmetic (multiply_guard)
open RationalSumConstants (multiply_one_right)
open RationalAlgebra (multiply_associative multiply_commutative)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)
open GaussianRationalFubini (rowBody row_entry)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grid_product (p N A J B m R v u i : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (pw (xiChoices p N J m) i)) :
    Γ ⊢[PRAAx] pathRectangle pathGrid (succ (repeatedCount p J m)) (gridInputs p N A J B m R v u)
      (i * succ (repeatedCount p J m)) ≐
      pickProduct pathRows (xiChoices p N J m) i u (xiWalk p N A J B m R v) := by
  ipra_induct_upto i using [subst_pathRectangle,subst_gridInputs,subst_repeatedCount,
    subst_pickProduct,subst_xiChoices,subst_xiWalk]
  · ipra_rw [zero_mul] using [subst_pathRectangle]
    exact (product_zero _ _).eqTrans (product_zero _ _).eqSymm
  · ipra_step [ih,hj] with [hu] using [subst_pathRectangle,subst_gridInputs,subst_repeatedCount,
      subst_pickProduct,subst_xiChoices,subst_xiWalk]
    ipra_scope j sh Δ shifting [p,N,A,J,B,m,R,v,u]
    have block := grid_block p' N' A' J' B' m' R' v' u' j (pick_digit_bound _ _ _ _ hu hj)
    ipra_rw [succ_mul] using [subst_pathRectangle]
    exact (path_rectangle_prefix _ _ _ _ _ (le_refl _)).eqTrans
      ((multiply_congr ih block).eqTrans (pick_product_next _ _ _ _ _).eqSymm)

theorem outer_as_rectangle (p N A J B m R i k t : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (mixWidth (xiChoices p N J m) R i)) :
    let M := xiChoices p N J m
    let v := routeWord M R i k t
    let u := picksWord M i t
    let x := gridInputs p N A J B m R v u
    let L := repeatedCount p J m
    Γ ⊢[PRAAx] rawOuterProduct p N A J B m R i k t ≐
      pathRectangle pathGrid (succ L) x (i * succ L) := by
  intro M v u x L
  have h : Γ ⊢[PRAAx] le one (pw M i) :=
    OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) ht)
  exact (grid_product p N A J B m R v u i (rem_lt _ _ h)).eqSymm

#print axioms grid_product
#print axioms outer_as_rectangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
