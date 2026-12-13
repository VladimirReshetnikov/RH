import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingSite

/-! Compute an actual entry of the transposed linear substitution. At
address (s,b,a) the entire rectangular sum is the triangular contraction
over h < N and k < h, with precisely the entries of site s and row b. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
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
open GaussianRationalMatrixFiniteSums (sum_delta_canonical delta_body_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_right (f : PTm 2) (Q N x : PTm n) :
    Γ ⊢[PRAAx] sum f (Q*N) x ≐ sum (chunk f) Q (pairT N x) :=
  (sum_index_congr _ (mul_comm _ _) (.eqRefl _)).eqTrans
    (GaussianRationalBlockSums.sum_blocks _ _ _ _)

theorem contraction_grouped (Y G C m Q N a c y : PTm n) :
    Γ ⊢[PRAAx] siteContraction Y G C m Q N a c y ≐
      sum siteGroup Q (groupedData Y G C m N a c y) :=
  (block_right siteBody (Q*N*N) N _).eqTrans ((block_right _ (Q*N) N _).eqTrans
    (block_right _ Q N _))

theorem contraction_triangle (Y G C m Q N s b a y : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hb : Γ ⊢[PRAAx] lt b N) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] siteContraction Y G C m Q N a (s*N+b) y ≐ triangle Y G C N s b a y := by
  refine (contraction_grouped _ _ _ _ _ _ _ _ _).eqTrans ?_
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (triangle Y G C N s b a y) :=
    sum_canonical _ _ _
  refine Prf.eqTrans ?_ (sum_delta_canonical (var 1) Q s (triangle Y G C N s b a y) hs can)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hr] with [hb,ha] using [subst_pairT,subst_groupedData,subst_triangle]
  refine (selected_site _ _ _ _ _ _ _ _ _ _ hb ha).eqTrans ?_
  refine Prf.eqTrans ?_ (delta_body_at (var 1) _ _ _).eqSymm
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  exact .eqRefl _

theorem transpose_triangle (Y G C m Q N s b a y : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hb : Γ ⊢[PRAAx] lt b N) (ha : Γ ⊢[PRAAx] lt a m) :
    let w := linearApply (directionTranspose Y G C m Q N) y (slotCount Q N) (volume Q N m)
    Γ ⊢[PRAAx] entry w ((s*N+b)*m+a) ≐ triangle Y G C N s b a y :=
  (transpose_contraction _ _ _ _ _ _ _ _ _ ha (Order.mul_add_lt_mul hs hb)).eqTrans
    (contraction_triangle _ _ _ _ _ _ _ _ _ _ hs hb ha)

#print axioms block_right
#print axioms contraction_grouped
#print axioms contraction_triangle
#print axioms transpose_triangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
