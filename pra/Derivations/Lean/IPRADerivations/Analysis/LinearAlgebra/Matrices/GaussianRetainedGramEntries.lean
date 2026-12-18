import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFilteredGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryBounds

/-! # Entrywise covariance after compression

A tolerance 1/(1 + Ls) per entry suffices for a squared error budget
of s/L. The test compares square matrices on the source only. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorRank subst_factorRank)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalEnergyComparison (rescale_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U T K : PTm 2}
  {W m s u t b q p d f x y X L : PTm n}

theorem total_of_small_entries (h : Γ ⊢[PRAAx] radius X s s one (succ (L*s))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (total X s s)) (natCode s) := by
  have pos := Common.one_le_succ (Γ := Γ) (L*s)
  have h₁ := Common.mul_le_mul (le_succ_self (L*s)) pos
  exact rescale_upper (Common.one_le_mul _ _ pos pos)
    (le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul h₁ (le_refl s))) (total_of_radius pos h)

def retainedGramEntries (U T K : PTm 2) (W m s q p d f b u t x y : PTm n) :=
  let N := Simultaneous.total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  let E := compressedDifference U T (Syn.shift W) (Syn.shift m) (Syn.shift s) (Syn.shift u)
    (Syn.shift t) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift x) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift y) ≐ zero) ⟶
    radius E (Syn.shift s) (Syn.shift s) one (succ (pw (Syn.shift b) (num 31)*Syn.shift s)))

ipra_subst retainedGramEntries [Syn.shift_subst,Syn.subst_shift,Simultaneous.subst_total,
  subst_factorRank,subst_inst2,subst_radius,subst_compressedDifference]

theorem retained_of_entries (h : Γ ⊢[PRAAx] retainedGramEntries U T K W m s q p d f b u t x y) :
    Γ ⊢[PRAAx] retainedGram U T K W m s q p d f b u t x y := by
  unfold retainedGram
  ipra_enter [hi,hx,hy] using [Simultaneous.subst_total,subst_factorRank,subst_inst2,
    subst_compressedDifference,subst_rationalLE,subst_natCode,subst_multiply,subst_total]
  exact total_of_small_entries (((h.allOpen.wk.wk.wk.impE hi).impE hx).impE hy)

#print axioms total_of_small_entries
#print axioms retained_of_entries

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
