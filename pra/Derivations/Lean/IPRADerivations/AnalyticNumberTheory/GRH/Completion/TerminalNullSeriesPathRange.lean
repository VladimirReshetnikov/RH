import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathBound

/-! The witness sample bounds every raw index of every chosen slot,
including the degrees of inner factors preceding the terminal jump. -/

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

theorem atom_range (p D I W N A J B m R k r i t j h : PTm n)
    (nz : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero))
    (hj : Γ ⊢[PRAAx] lt j i) :
    let a := spotSlot p N J m R i t j
    let K := pw p (entry J a)
    let z := atomDegree p N J m R k i t j h
    Γ ⊢[PRAAx] lt a m ⋏ le K (repeatedCount p J m) ⋏
      (lt h K ⟶ (lt z (succ N) ⋏ neg (entry (entry A a) z ≐ scalarZero))) := by
  intro a K z
  let L := repeatedCount p J m
  let M := xiChoices p N J m
  let w := mixWidth M R i
  let d := quo t w
  let b := rem t w
  let v := routeWord M R i (monus k d) b
  let u := picksWord M i b
  let y := spotChoice p N J m R i t j
  have cell := series_cell_live _ _ _ _ _ _ _ _ _ _ _ _ nz
  have mix := mixed_live p N A J B m W R i k d b cell.andE₂.andE₂.andE₂.andE₂
  have outer := (xi_outer_live _ _ _ _ _ _ _ _ _ _ mix.andE₂.andE₂).andE₂.andE₂
  have bound : Γ ⊢[PRAAx] le one (pw M i) :=
    OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) cell.andE₂.andE₁)
  have hy := pick_digit_bound M i u j (rem_lt _ _ bound) hj
  have hs := (xi_flat_choice N L m y hy).andE₁
  have flat := (xi_pick_jump p N A J B m R v i u j outer hj).andE₂.andE₂
  have e := xi_flat_body_at (Γ := Γ) p N A J B L (jumpSize R v j) y
  have live := (live_piece (entry A a) N (pathRadix N L) (chosenPath N L y) K (jumpSize R v j) (entry B a)
    (.impI (flat.wk.impE (e.wk.eqTrans Prf.hyp0)))).andE₂
  exact .andI hs (.andI (slot_power_bound p N J m y hy)
    (.impI (route_degree_live _ _ _ _ _ _ h live.wk Prf.hyp0)))

#print axioms atom_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
