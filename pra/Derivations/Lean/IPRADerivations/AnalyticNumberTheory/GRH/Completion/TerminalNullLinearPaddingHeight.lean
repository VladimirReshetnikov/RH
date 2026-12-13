import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingRow

/-! For a fixed height only ordinals strictly below that height contribute.
This includes the empty first height. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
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

theorem site_height_at (Y G C m N r s h b a y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hb : Γ ⊢[PRAAx] lt b N) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] inst2 (chunk (chunk siteBody)) (r*N+h)
      (pairT N (pairT N (siteData Y G C m N a (s*N+b) y))) ≐
        qmul (delta r s) (inst2 heightBody h (triangleData Y G C N r b a y)) := by
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (height_body_at _ _).eqSymm)
  refine scaled_prefix _ _ _ _ _ _ _ _ (le_of_lt hh) ?_ ?_
  · ipra_enter [hk] with [hh,hb,ha] using [subst_pairT,subst_siteData,subst_triangleData,subst_delta]
    ipra_scope k sh Δ shifting [Y,G,C,m,N,r,s,h,b,a,y]
    exact (site_row_at Y' G' C' m' N' r' s' h' k b' a' y' hh hk hb ha).eqTrans
      (qmul_congr (.eqRefl _) (active_body_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  · ipra_enter [hk,late] with [hh,ha] using [subst_pairT,subst_siteData]
    exact site_row_outside _ _ _ _ _ _ _ _ _ _ _ hh hk ha late

#print axioms site_height_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
