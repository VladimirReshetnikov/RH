import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrimRoom

/-! # Trimming block diagrams with a fixed ambient dimension -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (transpose_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingBlocks (diagram subst_diagram height_at dimension_at)
open TerminalFillingProductAction (subst_height subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N R p : PTm n}

theorem dimensionsAtLeast_diagram (f : PTm 2) (M W N z : PTm n) (h : Γ ⊢[PRAAx] le p R) :
    Γ ⊢[PRAAx] dimensionsAtLeast (diagram f M W N R z) (M*W) p := by
  unfold dimensionsAtLeast
  ipra_enter [hi] with [h] using [subst_diagram,subst_dimension,subst_entry]
  ipra_scope i sh Δ shifting [N,R,z]
  exact le_congr (.eqRefl _) (dimension_at f N' R' z' hi).eqSymm h

theorem spareRow_diagram (f : PTm 2) (M W z : PTm n) (h : Γ ⊢[PRAAx] lt N R) :
    Γ ⊢[PRAAx] spareRow (diagram f M W N R z) (M*W) := by
  unfold spareRow
  ipra_enter [hi] with [h] using [subst_diagram,subst_height,subst_dimension,subst_entry]
  ipra_scope i sh Δ shifting [N,R,z]
  exact lt_congr (height_at f N' R' z' hi).eqSymm (dimension_at f N' R' z' hi).eqSymm
    (lt_of_le_of_lt (transpose_le _ _ _ _) h)

#print axioms dimensionsAtLeast_diagram
#print axioms spareRow_diagram

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
