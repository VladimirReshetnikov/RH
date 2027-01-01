import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontSpan
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTailSpan

/-! # The flag projection commutes with common-row insertion

For each positive column of D, delete its first box to obtain A.
The embedding J appends the new last basis vector in that column.
The forward and adjoint span inclusions give P_D J = J P_A. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRowElimination (subst_shape)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same right_map_code)
open SpreadProjectorSize (subst_onto)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d E F M y : PTm n} {g : PTm 2}

theorem row_insertion (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g D F d M y) d
    let Q := flagProjection (labelled g A E d M y) d
    let J := embedding A D d
    Γ ⊢[PRAAx] rightMap P J m m k ≐ rightMap J Q m k k := by
  have lower := flag_shape (Γ := Γ) (labelled g A E d M y) d
  have upper := flag_shape (Γ := Γ) (labelled g D F d M y) d
  have push := front_span ha hd b r drop ia id c h u
  have pull := tail_pullback_span ha hd b r drop ia id c h u
  have a := labelled_count (Γ := Γ) g A E d M y
  have e := labelled_count (Γ := Γ) g D F d M y
  ipra_rw [a] at lower using [subst_shape]
  ipra_rw [e] at upper using [subst_shape]
  dsimp only [flagProjection] at push pull ⊢
  ipra_rw [e] at push using [subst_same,subst_rightMap,subst_onto]
  ipra_rw [a] at pull using [subst_same,subst_rightMap,subst_onto]
  ipra_rw [e,a] using [subst_rightMap,subst_onto]
  exact right_map_code (GaussianProjectionCommute.intertwine lower upper push pull)

#print axioms row_insertion

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
