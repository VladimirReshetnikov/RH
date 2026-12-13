import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathFormula

/-! A live flat xi term fixes its inner path and slot. Changing the
coefficient tables only changes the coupling weight and gamma entries
in this product, even if the new term is zero. -/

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

def pathWeight (p N A J B L k t : PTm n) :=
  let a := chosenSlot N L t
  let K := pw p (entry J a)
  multiply (entry B a)
    (routeProduct (entry A a) (pathRadix N L) (chosenPath N L t) K k K)
ipra_subst pathWeight

theorem path_weight_at (p N A J B L k t X Y : PTm n)
    (nz : Γ ⊢[PRAAx] neg (inst2 xiFlatBody t (xiFlatData p N A J B L k) ≐ scalarZero)) :
    Γ ⊢[PRAAx] inst2 xiFlatBody t (xiFlatData p N X J Y L k) ≐ pathWeight p N X J Y L k t := by
  let d := chosenSlot N L t
  let w := chosenPath N L t
  let K := pw p (entry J d)
  let R := pathRadix N L
  have e := xi_flat_body_at (Γ := Γ) p N A J B L k t
  have live := live_piece (entry A d) N R w K k (entry B d)
    (.impI (nz.wk.impE (e.wk.eqTrans Prf.hyp0)))
  refine (xi_flat_body_at p N X J Y L k t).eqTrans (multiply_congr (.eqRefl _) ?_)
  exact (select_one _ _ _ (sg_lt live.andE₁)).eqTrans
    (path_as_product (entry A d) (entry X d) N R w K k live.andE₂)

#print axioms path_weight_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
