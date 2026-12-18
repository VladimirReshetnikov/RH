import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceScans
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentRetainedRows

/-! # Common discriminant parameters for the four retained pair scans

The two coordinate families share the same reference data. For
each pairing we use its two cuts to construct the row program. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianMatrixEnergy (KeyedTerms)

structure RetainedTables (n : ℕ) where
  realDiagonal : RetainedRows n
  imagDiagonal : RetainedRows n
  realMixed : RetainedRows n
  imagMixed : RetainedRows n

namespace RetainedTables

variable {n : ℕ} {Γ : List (Fm PTm n)} (u : RetainedTables n) (S : ScanReference n)
  (a : MomentParameters n) (ℓ M : PTm n) (p : KeyedTerms n)

def tables : CoordinateTables n :=
  ⟨u.realDiagonal.program, u.imagDiagonal.program, u.realMixed.program, u.imagMixed.program⟩

def tests :=
  let test := fun (t : RetainedRows n) mix Y y => t.tests S a ℓ mix p.labels Y
    p.length M p.labelArg y
  test u.realDiagonal false p.real p.realArg ⋏ test u.imagDiagonal false p.imag p.imagArg ⋏
    test u.realMixed true p.real p.realArg ⋏ test u.imagMixed true p.imag p.imagArg

theorem checks (h : Γ ⊢[PRAAx] a.clocks) (ok : Γ ⊢[PRAAx] u.tests S a ℓ M p) :
    Γ ⊢[PRAAx] u.tables.checks S a ℓ M p := by
  have run (t : RetainedRows n) (mix : Bool) (Y : PTm 2) (y : PTm n) :=
    t.checks S a ℓ mix p.labels Y p.length M p.labelArg y h
  exact .andI (run _ _ _ _ ok.andE₁) (.andI (run _ _ _ _ ok.andE₂.andE₁)
    (.andI (run _ _ _ _ ok.andE₂.andE₂.andE₁) (run _ _ _ _ ok.andE₂.andE₂.andE₂)))

#print axioms checks

end RetainedTables

end LeanProofs.IPRA.Analysis.PairedDiscriminants
