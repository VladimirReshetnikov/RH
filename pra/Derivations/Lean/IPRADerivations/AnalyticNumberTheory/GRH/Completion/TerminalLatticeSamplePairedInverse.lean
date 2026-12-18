import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSize
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramApproximateInverse

/-! A single bounded approximate inverse on the paired table
supplies the Gram floor. The mesh is fixed before the inverse
is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open TerminalQuotientKernel (zeroAt)
variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (f : TerminalCorrectedGram.Data n)

def inverseScale (H : PTm n) := two*detCap f.columnCount H

def inverseMesh (H : PTm n) := unit (floorBits f.gramCost (inverseScale f H))

def pairedMatrix (S i : PTm n) :=
  TerminalCrossEntries.gram (f.rootTable S) f.rowCount one one f.columnCount i

theorem floor_of_inverse (X S H i : PTm n) (hi : Γ ⊢[PRAAx] lt i f.degree)
    (hs : Γ ⊢[PRAAx] le (inverseMesh f H) S)
    (h : Γ ⊢[PRAAx] rightInverseTest (pairedMatrix f S i) X f.columnCount H) :
    Γ ⊢[PRAAx] floorTest f (inverseScale f H) S i :=
  .andI (Common.one_le_mul _ _ Common.one_le_two (le_add_left _ _))
    (.andI hi (.andI hs (inverse_floor _ _ _ _ h)))

theorem paired_nonzero (X H i : PTm n)
    (hm : Γ ⊢[PRAAx] le one f.degree) (hi : Γ ⊢[PRAAx] lt i f.degree)
    (h : Γ ⊢[PRAAx] rightInverseTest (pairedMatrix f (inverseMesh f H) i) X f.columnCount H) :
    Γ ⊢[PRAAx] neg (zeroAt f.D f.degree) := by
  have low := floor_of_inverse f X _ H i hi (le_refl _) h
  exact value_detects _ _ _ (gram_nonzero f _ _ _ hm low)

#print axioms floor_of_inverse
#print axioms paired_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
