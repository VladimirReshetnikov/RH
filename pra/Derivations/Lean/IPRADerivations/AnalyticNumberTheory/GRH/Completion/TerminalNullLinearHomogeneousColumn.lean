import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousContraction

/-! Only terms with the prescribed site and row survive. At a column
slot the coefficient is exactly the row scale times the transformed direction. -/

set_option autoImplicit false
set_option maxHeartbeats 1010000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (qzero qmul_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalSyntheticDivision (qmul_zero_left)
open GaussianRationalMatrixFiniteSums (scalarDot)
open GaussianRationalRowIndependence (transpose)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem site_weight_hit (Y G C m N i a c : PTm n)
    (hc : Γ ⊢[PRAAx] slotSite N i*N+slotRow N i ≐ c) :
    Γ ⊢[PRAAx] siteWeight Y G C m N i a c ≐ linearWeight Y G C m N i a :=
  (qmul_congr (delta_equal _ _ hc) (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (qmul_canonical _ _)))

theorem site_term_miss (Y G C m N a c y i : PTm n)
    (hc : Γ ⊢[PRAAx] neg (slotSite N i*N+slotRow N i ≐ c)) :
    Γ ⊢[PRAAx] inst2 siteBody i (siteData Y G C m N a c y) ≐ qzero := by
  refine (site_body_at _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact (qmul_congr ((qmul_congr (delta_unequal _ _ hc) (.eqRefl _)).eqTrans
    (qmul_zero_left _)) (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem site_term_column (Y G C m N s h k b a y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N)
    (hk : Γ ⊢[PRAAx] lt k h) (hb : Γ ⊢[PRAAx] lt b N) (ha : Γ ⊢[PRAAx] lt a m) :
    let i := columnSlot N s h k b
    Γ ⊢[PRAAx] inst2 siteBody i (siteData Y G C m N a (s*N+b) y) ≐
      qmul (qmul (cell (entry C s) h b)
        (scalarDot (entry Y s) (transpose (cell G s h) h h) h a k)) (entry y i) := by
  intro i
  have idx := slot_indices N s h k b hh hk hb
  have hit := congrAdd (congrMul idx.andE₁ (.eqRefl N)) idx.andE₂.andE₂.andE₂
  refine (site_body_at _ _ _ _ _ _ _ _ _).eqTrans (qmul_congr ?_ (.eqRefl _))
  refine (site_weight_hit _ _ _ _ _ _ _ _ hit).eqTrans ?_
  dsimp only [linearWeight]
  ipra_rw [idx.andE₁,idx.andE₂.andE₁,idx.andE₂.andE₂.andE₁,idx.andE₂.andE₂.andE₂] using
    [GaussianPolynomialDeterminantTerms.subst_cell,subst_entry,subst_newDirections,subst_qmul]
  exact qmul_congr (.eqRefl _) (new_direction_at _ _ _ _ _ _ ha hk)

#print axioms site_weight_hit
#print axioms site_term_miss
#print axioms site_term_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
