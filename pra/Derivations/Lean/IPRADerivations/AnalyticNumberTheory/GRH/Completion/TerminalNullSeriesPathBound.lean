import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathSupport

/-! Every inner occurrence of a live path, including earlier
coefficients of a repeated power, has an in-range degree and a
nonzero value at the witnessing sample. -/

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

def prefixTransfer (A N R w K k j t : PTm n) :=
  neg (routeValue A N R w K k (j+t) ≐ scalarZero) ⟶ neg (routeValue A N R w K k j ≐ scalarZero)
ipra_subst prefixTransfer

theorem route_earlier (A N R w K k j t : PTm n) (ht : Γ ⊢[PRAAx] le (j+t) K) :
    Γ ⊢[PRAAx] prefixTransfer A N R w K k j t := by
  ipra_induct_upto t using [subst_prefixTransfer]
  · unfold prefixTransfer
    ipra_rw [add_zero] using [subst_routeValue]
    exact .impI Prf.hyp0
  · ipra_step [ih,hi] with [ht] using [subst_prefixTransfer]
    unfold prefixTransfer
    ipra_rw [add_succ] using [subst_routeValue]
    ipra_scope i sh Δ shifting [A,N,R,w,K,k,j]
    have low : Δ ⊢[PRAAx] lt (j'+i) K' :=
      le_trans (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hi)) ht
    exact .impI (ih.wk.impE (route_supported_step A' A' N' R' w' K' k' (j'+i) low.wk Prf.hyp0).andE₁)

theorem route_degree_live (A N R w K k j : PTm n)
    (nz : Γ ⊢[PRAAx] neg (pathValue A N R w K k ≐ scalarZero)) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] lt (routeDegree R w K k j) (succ N) ⋏
      neg (entry A (routeDegree R w K k j) ≐ scalarZero) := by
  have e := eq_add_of_le hj
  have h := route_earlier A N R w K k (succ j) _ (le_congr e (.eqRefl _) (le_refl _))
  unfold prefixTransfer at h
  ipra_rw [e.eqSymm] at h using [subst_routeValue]
  have live : Γ ⊢[PRAAx] neg (routeValue A N R w K k K ≐ scalarZero) := by
    unfold routeValue
    ipra_rw [route_end_last] using [subst_pathValue]
    exact nz
  have l := h.impE live
  have a := route_supported_step A A N R w K k j hj l
  exact .andI a.andE₂.andE₁ (.impI (l.wk.impE (a.andE₂.andE₂.wk.eqTrans
    ((multiply_congr (.eqRefl _) Prf.hyp0).eqTrans (multiply_zero_right _)))))

#print axioms route_earlier
#print axioms route_degree_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
