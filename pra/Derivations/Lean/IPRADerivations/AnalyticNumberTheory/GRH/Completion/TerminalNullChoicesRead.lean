import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesDecode

/-! Every live summand determines a legal degree jump and one live
summand of the flattened inner expansion at that degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jumpSize (R v j : PTm n) := monus (digit R v (succ j)) (digit R v j)
ipra_subst jumpSize

theorem pick_jump (f : PTm 3) (M x N R v i u j : PTm n)
    (h : Γ ⊢[PRAAx] neg (pickProduct (walkMatrix f) M i u (walkData N R v x) ≐ scalarZero))
    (hj : Γ ⊢[PRAAx] lt j i) :
    let t := digit M u j
    let y := inst3 f (jumpSize R v j) t x
    Γ ⊢[PRAAx] jumpAllowed N j (digit R v j) (digit R v (succ j)) ⋏
      (inst3 (walkMatrix f) j t (walkData N R v x) ≐ y) ⋏ neg (y ≐ scalarZero) := by
  intro t y
  have nz := pick_product_live _ _ _ _ _ _ h hj
  have ev := walk_matrix_at (Γ := Γ) f N R v j t x
  ipra_cases (jump_test N j (digit R v j) (digit R v (succ j))) as [ok,bad] with [nz,ev]
  · have e := ev.eqTrans (keep_jump _ _ _ _ y ok)
    exact .andI ok (.andI e (.impI (nz.wk.impE (e.wk.eqTrans Prf.hyp0))))
  exact .botE _ (nz.impE (ev.eqTrans (drop_jump _ _ _ _ _ bad)))

def xiWalk (p N A J B m R v : PTm n) := walkData N R v (xiRowsData p N A J B m)
ipra_subst xiWalk

def xiPick (p N A J B m R v i u : PTm n) :=
  pickProduct (walkMatrix xiRows) (xiChoices p N J m) i u (xiWalk p N A J B m R v)
ipra_subst xiPick

theorem xi_pick_jump (p N A J B m R v i u j : PTm n)
    (h : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero))
    (hj : Γ ⊢[PRAAx] lt j i) :
    let t := digit (xiChoices p N J m) u j
    let y := inst2 xiFlatBody t (xiFlatData p N A J B (repeatedCount p J m) (jumpSize R v j))
    Γ ⊢[PRAAx] jumpAllowed N j (digit R v j) (digit R v (succ j)) ⋏
      (inst3 (walkMatrix xiRows) j t (xiWalk p N A J B m R v) ≐ y) ⋏ neg (y ≐ scalarZero) := by
  intro t y
  have a := pick_jump xiRows _ (xiRowsData p N A J B m) _ _ _ _ _ _ h hj
  have e := xi_rows_at (Γ := Γ) p N A J B m (jumpSize R v j) t
  exact .andI a.andE₁ (.andI (a.andE₂.andE₁.eqTrans e)
    (.impI (a.andE₂.andE₂.wk.impE (e.wk.eqTrans Prf.hyp0))))

#print axioms pick_jump
#print axioms xi_pick_jump

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
