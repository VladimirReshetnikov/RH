import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingHeight

/-! The entire contribution from one site is its triangular sum times a
Kronecker delta. There is no assumption on the input assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul qzero qmul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr sum_multiply multiply_body_at subst_sum)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
local notation "chunk" => GaussianRationalBlockSums.blockBody

variable {n : ℕ} {Γ : List (Fm PTm n)}

def triangle (Y G C N r b a y : PTm n) :=
  sum heightBody N (triangleData Y G C N r b a y)
ipra_subst triangle [subst_sum,subst_triangleData]

def groupedData (Y G C m N a c y : PTm n) :=
  pairT N (pairT N (pairT N (siteData Y G C m N a c y)))
ipra_subst groupedData [subst_siteData]

def siteGroup := chunk (chunk (chunk siteBody))

theorem site_group_at (Y G C m N r s b a y : PTm n)
    (hb : Γ ⊢[PRAAx] lt b N) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] inst2 siteGroup r (groupedData Y G C m N a (s*N+b) y) ≐
      qmul (delta r s) (triangle Y G C N r b a y) := by
  unfold triangle siteGroup groupedData
  refine scaled_prefix _ _ _ _ _ _ _ _ (le_refl N) ?_ ?_
  · ipra_enter [hh] with [hb,ha] using [subst_pairT,subst_siteData,subst_triangleData,subst_delta]
    exact site_height_at _ _ _ _ _ _ _ _ _ _ _ hh hb ha
  · ipra_enter [hh,late]
    exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le hh late))

theorem selected_site (Y G C m N r s b a y : PTm n)
    (hb : Γ ⊢[PRAAx] lt b N) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] inst2 siteGroup r (groupedData Y G C m N a (s*N+b) y) ≐
      qmul (delta s r) (triangle Y G C N s b a y) := by
  refine (site_group_at _ _ _ _ _ _ _ _ _ _ hb ha).eqTrans ?_
  ipra_cases (eq_or_ne r s) as [same,diff]
  · ipra_rw [same] using [subst_qmul,subst_delta,subst_triangle]
  · have reverse := Prf.impI (diff.wk.impE (Prf.hyp0 : (s ≐ r) :: _ ⊢[PRAAx] s ≐ r).eqSymm)
    exact (qmul_congr (delta_unequal _ _ diff) (.eqRefl _)).eqTrans ((qmul_zero_left _).eqTrans
      ((qmul_congr (delta_unequal _ _ reverse) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm)

#print axioms site_group_at
#print axioms selected_site

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
