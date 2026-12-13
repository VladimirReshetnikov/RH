import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathTail

/-! Every choice in range has an inner exponent bounded by the common
sum of exponents. This identifies each concrete factor row with exactly
one entry in the outer product. -/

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

theorem grid_row (p N A J B m R v u j : PTm n) :
    let M := xiChoices p N J m
    let L := repeatedCount p J m
    let t := digit M u j
    let a := chosenSlot N L t
    Γ ⊢[PRAAx] jumpRow pathGrid (gridInputs p N A J B m R v u) j (entry A a)
      (pathRadix N L) (chosenPath N L t) (pw p (entry J a)) (jumpSize R v j) (entry B a) L := by
  dsimp only
  unfold jumpRow
  ipra_enter [] using [subst_gridInputs,subst_jumpSize,subst_entry,subst_pathRadix,subst_chosenSlot,
    subst_chosenPath,subst_repeatedCount,subst_digit,subst_xiChoices]
  exact path_grid_at _ _ _ _ _ _ _ _ _ _ _

theorem slot_power_bound (p N J m t : PTm n) (ht : Γ ⊢[PRAAx] lt t (xiChoices p N J m)) :
    let L := repeatedCount p J m
    Γ ⊢[PRAAx] le (pw p (entry J (chosenSlot N L t))) L := by
  intro L
  have a := (xi_flat_choice N L m t ht).andE₁
  exact le_congr (repeated_body_at _ _ _) (.eqRefl _) (term_le_sum repeatedBody a)

theorem grid_block (p N A J B m R v u j : PTm n)
    (ht : Γ ⊢[PRAAx] lt (digit (xiChoices p N J m) u j) (xiChoices p N J m)) :
    let L := repeatedCount p J m
    let x := xiWalk p N A J B m R v
    Γ ⊢[PRAAx] pathBlock pathGrid (gridInputs p N A J B m R v u) j (succ L) ≐
      inst3 pathRows j (digit (xiChoices p N J m) u j) x :=
  (jump_row_full _ _ _ _ _ _ _ _ _ _ (grid_row _ _ _ _ _ _ _ _ _ _)
    (slot_power_bound _ _ _ _ _ ht)).eqTrans (path_row_at _ _ _ _ _ _ _ _ _ _).eqSymm

#print axioms grid_row
#print axioms slot_power_bound
#print axioms grid_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
