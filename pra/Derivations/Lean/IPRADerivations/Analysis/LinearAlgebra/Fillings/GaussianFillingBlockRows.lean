import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingProfileBlocks

/-! # Recovering the prescribed row lengths of a blocked diagram

The rows of each block count its columns by height. This transposes
the list of heights again, so each nonincreasing bounded profile can
be read back directly, even with empty columns or extra ambient rows. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBlocks

open_ipra
open LeanProofs.IPRA.Combinatorics.Occupancy
  (transpose transpose_twice transpose_congr decreasing subst_decreasing initial_lt_bit)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (mass_block)
open LeanProofs.IPRA.Foundations.BoundedSyntax (subst_ltBit)
open GaussianFillingAction (rowBit rowBit_at groupRow subst_groupRow rowProfile)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M W N R z j x : PTm n} {f g : PTm 2}

theorem group_row (f : PTm 2) (W N R z i : PTm n) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] groupRow tag (diagram f M W N R z) (M*W) W j i ≐
      inst2 (transpose (transpose f)) i (pairT W (pairT N (pairT j z))) := by
  refine (mass_block rowBit W (pairT i (diagram f M W N R z)) hj).eqTrans
    (Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  apply sum_congr_bounded
  ipra_enter [hc] with [hj] using [subst_diagram]
  ipra_scope c sh Δ shifting [N,R,z]
  ipra_rw [inst2_offB_pair,rowBit_at,block_height f N' R' z' hj hc,Fubini.row_pt,initial_lt_bit]
    using [subst_ltBit]

private def sameRows (f g : PTm 2) (N y x : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  inst2 f (var 0) (Syn.shift y) ≐ inst2 g (var 0) (Syn.shift x))

ipra_subst sameRows

theorem profile_of_eq (hj : Γ ⊢[PRAAx] lt j M) (dec : Γ ⊢[PRAAx] decreasing g N x)
    (width : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 g (var 0) (Syn.shift x)) (Syn.shift W)))
    (eq : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift (pairT j z)) ≐ inst2 g (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] rowProfile tag (diagram f M W N R z) (M*W) N W j g x := by
  change Γ ⊢[PRAAx] sameRows f g N (pairT j z) x at eq
  unfold rowProfile
  ipra_enter [hi] with [hj,dec,eq] using [subst_decreasing,subst_diagram,subst_groupRow,subst_sameRows]
  refine (group_row _ _ _ _ _ _ hj).eqTrans
    (Prf.eqTrans ?_ (transpose_twice dec hi (width.allOpen.wk.impE hi)))
  apply transpose_congr
  ipra_enter [_hc] with [eq] using [subst_sameRows]
  exact transpose_congr _ eq

theorem profile (hj : Γ ⊢[PRAAx] lt j M) (dec : Γ ⊢[PRAAx] decreasing f N (pairT j z))
    (width : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift (pairT j z))) (Syn.shift W))) :
    Γ ⊢[PRAAx] rowProfile tag (diagram f M W N R z) (M*W) N W j f (pairT j z) := by
  apply profile_of_eq hj dec width
  ipra_enter [_hi]
  exact .eqRefl _

#print axioms group_row
#print axioms subst_sameRows
#print axioms profile_of_eq
#print axioms profile

end LeanProofs.IPRA.Analysis.GaussianFillingBlocks
