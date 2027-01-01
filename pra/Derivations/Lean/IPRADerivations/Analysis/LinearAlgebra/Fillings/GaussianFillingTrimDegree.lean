import IPRADerivations.Combinatorics.OccupancyTrim
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadix
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrim

/-! # A degree bound for trimmed block diagrams

Each group has a row program. If the groups agree on the rows
below the cut, the sum of that common profile bounds the number
of remaining boxes in each group. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy
  (transpose suffixRows subst_suffixRows trimmed_transpose_le transpose_total_le)
open LeanProofs.IPRA.Foundations.BlockedSum (blockBody block_body_at flat_sum_eq_blocks)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingBlocks (diagram subst_diagram block_height)
open TerminalDiagramRadix (diagramDegree)
open TerminalFillingProductAction (height subst_height)
open private originalHeightBody from IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadix

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {N p H M j z y : PTm n}

private theorem original_at (D i : PTm n) :
    inst2 originalHeightBody i D = height (entry D i) := by
  simp [originalHeightBody,inst2,subst_height,subst_entry]

private theorem trim_block_le (W R : PTm n) (hj : Γ ⊢[PRAAx] lt j M)
    (hN : Γ ⊢[PRAAx] le N (p+H))
    (rows : Γ ⊢[PRAAx] suffixRows f g p H (pairT j z) y) :
    let D := trim (diagram f M W N R z) (M*W) p
    Γ ⊢[PRAAx] le (inst2 (blockBody originalHeightBody) j (pairT W D)) (ap2 (sumF g) H y) := by
  intro D
  refine le_trans ?_ (transpose_total_le g W H y)
  unfold D
  ipra_rw [block_body_at,mul_comm W j] using [subst_ap2]
  apply sum_le_params
  ipra_enter [hc] with [hj,hN,rows] using [subst_trim,subst_diagram,subst_suffixRows]
  ipra_scope c sh Δ shifting [N,R,z]
  ipra_rw [inst2_offB_pair]
  rw [original_at]
  ipra_rw [trim_height _ _ (Order.mul_add_lt_mul hj hc),block_height f N' R' z' hj hc]
  exact trimmed_transpose_le c hN rows

theorem trim_degree_le (W R : PTm n) (hN : Γ ⊢[PRAAx] le N (p+H))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      suffixRows f g (Syn.shift p) (Syn.shift H) (pairT (var 0) (Syn.shift z)) (Syn.shift y))) :
    Γ ⊢[PRAAx] le (diagramDegree (trim (diagram f M W N R z) (M*W) p) (M*W))
      (M * ap2 (sumF g) H y) := by
  let D := trim (diagram f M W N R z) (M*W) p
  have split := (congrAp2 (Γ := Γ) (sumF originalHeightBody) (mul_comm M W) (.eqRefl D)).eqTrans
    (flat_sum_eq_blocks _ W M D)
  refine le_congr split.eqSymm (.eqRefl _) (sum_le_uniform_bound _ ?_)
  unfold D
  ipra_enter [hj] with [hN] using [subst_trim,subst_diagram,subst_ap2]
  exact trim_block_le _ _ hj hN (rows.allOpen.wk.impE hj)

#print axioms trim_degree_le

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
