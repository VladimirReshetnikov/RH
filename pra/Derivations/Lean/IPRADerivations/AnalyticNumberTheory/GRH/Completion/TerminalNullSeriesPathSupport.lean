import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathSteps

/-! A nonzero path establishes the legal range of the last jump
and nonvanishing of the previous prefix. Its multiplication rule then
holds on any replacement coefficient table. -/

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

theorem path_supported_bound (A N R w i k : PTm n)
    (nz : Γ ⊢[PRAAx] neg (pathValue A N R w i k ≐ scalarZero)) :
    Γ ⊢[PRAAx] le k (i*N) := by
  ipra_cases (lt_or_le (i*N) k) as [bad,good] with [nz]
  · exact .botE _ (nz.impE (path_value_outside _ _ _ _ _ _ bad))
  exact good

theorem path_supported_zero (A X N R w k : PTm n)
    (nz : Γ ⊢[PRAAx] neg (pathValue A N R w zero k ≐ scalarZero)) :
    Γ ⊢[PRAAx] pathValue X N R w zero k ≐ scalarOne := by
  have low := path_supported_bound _ _ _ _ _ _ nz
  have eq := le_antisymm (le_congr (.eqRefl _) (zero_mul _) low) (zero_le _)
  ipra_rw [eq] using [subst_pathValue]
  exact empty_path _ _ _ _

theorem path_supported_next (A X N R w i k : PTm n)
    (nz : Γ ⊢[PRAAx] neg (pathValue A N R w (succ i) k ≐ scalarZero)) :
    let d := digit R w i
    Γ ⊢[PRAAx] neg (pathValue A N R w i d ≐ scalarZero) ⋏
      lt (monus k d) (succ N) ⋏
      pathValue X N R w (succ i) k ≐ multiply (pathValue X N R w i d) (entry X (monus k d)) := by
  intro d
  have live := path_last A N R w i k nz
  refine .andI (.impI (nz.wk.impE (live.andE₂.andE₂.wk.eqTrans
    ((multiply_congr Prf.hyp0 (.eqRefl _)).eqTrans (multiply_zero_left _))))) (.andI live.andE₂.andE₁ ?_)
  exact (path_value_next X N R w i k (path_supported_bound _ _ _ _ _ _ nz)).eqTrans
    (multiply_congr (.eqRefl _) ((jump_live _ _ _ _ live.andE₁).eqTrans
      (RationalPolynomialBuffersGaussianEmbedding.padded_inside _ _ _ live.andE₂.andE₁)))

def routeValue (A N R w K k i : PTm n) :=
  pathValue A N R w i (routeEnd R w K k i)
ipra_subst routeValue

theorem route_supported_step (A X N R w K k i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K)
    (nz : Γ ⊢[PRAAx] neg (routeValue A N R w K k (succ i) ≐ scalarZero)) :
    Γ ⊢[PRAAx] neg (routeValue A N R w K k i ≐ scalarZero) ⋏
      lt (routeDegree R w K k i) (succ N) ⋏
      routeValue X N R w K k (succ i) ≐ multiply (routeValue X N R w K k i) (entry X (routeDegree R w K k i)) := by
  unfold routeValue
  ipra_rw [route_end_before R w K k i hi] using [subst_pathValue,subst_multiply]
  exact path_supported_next A X N R w i _ nz

#print axioms path_supported_bound
#print axioms path_supported_zero
#print axioms path_supported_next
#print axioms route_supported_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
