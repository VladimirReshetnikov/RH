import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousContraction

/-! Padded columns outside the current height have zero coefficient in every site contraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inactive_weight (Y G C m N i a : PTm n) (ha : Γ ⊢[PRAAx] lt a m)
    (pad : Γ ⊢[PRAAx] le (slotHeight N i) (slotOrdinal N i)) :
    Γ ⊢[PRAAx] linearWeight Y G C m N i a ≐ qzero :=
  (qmul_congr (.eqRefl _) (new_direction_outside _ _ _ _ _ _ ha pad)).eqTrans (qmul_zero_right _)

theorem inactive_term (Y G C m N a c y i : PTm n) (ha : Γ ⊢[PRAAx] lt a m)
    (pad : Γ ⊢[PRAAx] le (slotHeight N i) (slotOrdinal N i)) :
    Γ ⊢[PRAAx] inst2 siteBody i (siteData Y G C m N a c y) ≐ qzero := by
  refine (site_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  have w := inactive_weight Y G C m N i a ha pad
  exact (qmul_congr ((qmul_congr (.eqRefl _) w).eqTrans (qmul_zero_right _))
    (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem site_term_padded (Y G C m N s h k b a c y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hk : Γ ⊢[PRAAx] lt k N) (hb : Γ ⊢[PRAAx] lt b N)
    (ha : Γ ⊢[PRAAx] lt a m) (pad : Γ ⊢[PRAAx] le h k) :
    Γ ⊢[PRAAx] inst2 siteBody (columnSlot N s h k b) (siteData Y G C m N a c y) ≐ qzero := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ b) hb)
  have q := pair_fst (i := (s*N+h)*N+k) pos hb
  have t := (congrAp2 quoF q (.eqRefl _)).eqTrans (pair_fst pos hk)
  exact inactive_term _ _ _ _ _ _ _ _ _ ha (le_congr
    ((congrAp2 remF t (.eqRefl _)).eqTrans (pair_snd pos hh)).eqSymm
    ((congrAp2 remF q (.eqRefl _)).eqTrans (pair_snd pos hk)).eqSymm pad)

#print axioms inactive_weight
#print axioms inactive_term
#print axioms site_term_padded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
