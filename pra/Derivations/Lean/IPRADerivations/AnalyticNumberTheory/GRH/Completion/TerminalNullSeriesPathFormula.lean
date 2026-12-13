import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathSupport

/-! Once an inner path is nonzero, the entire path program on a
replacement table is just a product of entries at fixed jump indices. -/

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

def routeFormula (A X N R w K k i : PTm n) :=
  neg (routeValue A N R w K k i ≐ scalarZero) ⟶
    routeValue X N R w K k i ≐ routeProduct X R w K k i
ipra_subst routeFormula

theorem route_formula (A X N R w K k i : PTm n) (hi : Γ ⊢[PRAAx] le i K) :
    Γ ⊢[PRAAx] routeFormula A X N R w K k i := by
  ipra_induct_upto i using [subst_routeFormula]
  · exact .impI ((path_supported_zero A X N R w (routeEnd R w K k zero) Prf.hyp0).eqTrans
      (product_zero _ _).eqSymm)
  · ipra_step [ih,hj] with [hi] using [subst_routeFormula]
    unfold routeFormula
    ipra_enter [nz] with [hi,hj,ih]
    ipra_scope j sh Δ shifting [A,X,N,R,w,K,k]
    have step := route_supported_step A' X' N' R' w' K' k' j (le_trans hj hi) nz
    exact step.andE₂.andE₂.eqTrans ((multiply_congr (ih.impE step.andE₁) (.eqRefl _)).eqTrans
      (route_product_next _ _ _ _ _ _).eqSymm)

theorem path_as_product (A X N R w K k : PTm n)
    (nz : Γ ⊢[PRAAx] neg (pathValue A N R w K k ≐ scalarZero)) :
    Γ ⊢[PRAAx] pathValue X N R w K k ≐ routeProduct X R w K k K := by
  have h := route_formula (Γ := Γ) A X N R w K k K (le_refl _)
  unfold routeFormula routeValue at h
  ipra_rw [route_end_last] at h using [subst_pathValue]
  exact h.impE nz

#print axioms route_formula
#print axioms path_as_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
