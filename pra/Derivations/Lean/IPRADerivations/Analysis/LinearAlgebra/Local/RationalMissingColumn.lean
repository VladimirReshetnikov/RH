import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactor
import IPRADerivations.Core.SearchParameters

/-! # A column witnessing failure of lattice inclusion

Search for the first column whose lattice code differs from the
code of zero. The search returns the column count if all pass. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G d r j : PTm n}

private def columnCheck : PTm 4 :=
  eqb (code (var 1) (var 3) (colOfMat (var 2) (var 0) (var 3)))
    (code (var 1) (var 3) (zeroMat (var 3) one))

def missingColumn (A G d r : PTm n) := Search.Finite.mu columnCheck r ![A,G,d]

ipra_subst missingColumn [Search.Finite.subst_mu]

private theorem columnCheck_at (A G d j : PTm n) :
    Search.Finite.applyBody columnCheck j ![A,G,d] =
      eqb (code A d (colOfMat G j d)) (code A d (zeroMat d one)) := by
  simp only [Search.Finite.applyBody,columnCheck,subst_eqb,subst_code,subst_colOfMat,
    subst_zeroMat,InductTactics.subst_one,Syn.subst_var]
  rfl

theorem missingColumn_before (hj : Γ ⊢[PRAAx] lt j (missingColumn A G d r)) :
    Γ ⊢[PRAAx] latticeMem A d (colOfMat G j d) := by
  have h := (Search.Finite.search_spec columnCheck r j ![A,G,d]).andE₂.andE₂.impE hj
  rw [columnCheck_at] at h
  exact Common.eq_of_eqb_ne h

theorem columnsIn_of_no_missing (h : Γ ⊢[PRAAx] le r (missingColumn A G d r)) :
    Γ ⊢[PRAAx] columnsIn A G d r := by
  unfold columnsIn
  ipra_enter [hj] with [h] using [subst_missingColumn,subst_le]
  exact missingColumn_before (le_trans hj h)

theorem missingColumn_spec (h : Γ ⊢[PRAAx] neg (columnsIn A G d r)) :
    let j := missingColumn A G d r
    Γ ⊢[PRAAx] lt j r ⋏ neg (latticeMem A d (colOfMat G j d)) := by
  intro j
  have sp := Search.Finite.search_spec (Γ := Γ) columnCheck r zero ![A,G,d]
  refine .orE (lt_or_le j r) (.andI Prf.hyp0 ?_)
    (.botE _ (h.wk.impE (columnsIn_of_no_missing Prf.hyp0)))
  have miss := sp.andE₂.andE₁.wk.impE (Prf.hyp0 (φ := lt j r))
  rw [columnCheck_at] at miss
  exact Common.ne_of_eqb_zero miss

#print axioms subst_missingColumn
#print axioms missingColumn_before
#print axioms columnsIn_of_no_missing
#print axioms missingColumn_spec

end LeanProofs.IPRA.Analysis.RationalCosetCode
