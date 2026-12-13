import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCrossError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramInverse

/-! Supply both the approximate inverse and its height from a
full-column-rank rectangular matrix. The two stacked samples
are compared to that matrix after adjusting the left block. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCharacteristicFactorBounds (entryDistances subst_entryDistances)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open GaussianScalarRectangularDeterminant (subst_rectangularProduct)
open TerminalCrossStack (stack subst_stack)
open TerminalGeneratorFilling (rect)
open TerminalGeneratorGram (diagonalCost)
open TerminalRowMinorGram (crossGram)
open TerminalRowWeightedGram (weightedGram subst_weightedAdjoint subst_weightedGram)
open TerminalReferenceGram (bounded_inverse inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "w" => (one : PTm 2)

private theorem remove_one (P Q b m : PTm n) :
    Γ ⊢[PRAAx] crossGram w P Q (one*b) m zero ≐ crossGram w P Q b m zero := by
  ipra_rw [one_mul b] using [crossGram,subst_rectangularProduct,subst_weightedAdjoint]

private theorem replace_matrix {P Q C m E R : PTm n} (e : Γ ⊢[PRAAx] P ≐ Q)
    (h : Γ ⊢[PRAAx] entryDistances Q C m E R) :
    Γ ⊢[PRAAx] entryDistances P C m E R := by
  ipra_rw [e] using [subst_entryDistances]
  exact h

variable (f : TerminalCorrectedGram.Data n)

def frameCap (Y : PTm n) := TerminalReferenceGram.height Y f.rowCount f.columnCount
def frameDemand (Y E B : PTm n) :=
  inverseDemand f.columnCount (frameCap f Y) (diagonalCost f.rowCount E B)

def aligned (Y E B R z : PTm n) :=
  rect (stack true f.left f.entryDegree f.rowCount f.columnCount z) Y f.rowCount f.columnCount E B R ⋏
  rect (stack false f.right f.entryDegree f.rowCount f.columnCount z) Y f.rowCount f.columnCount E B R

theorem frame_error (Y E B R S i : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] lt i f.degree)
    (h : Γ ⊢[PRAAx] aligned f Y E B R (entry (f.sampleList S) i)) :
    Γ ⊢[PRAAx] entryDistances (pairedMatrix f S i) (weightedGram w Y f.rowCount f.columnCount zero)
      f.columnCount (diagonalCost f.rowCount E B) R := by
  let z := entry (f.sampleList S) i
  have same := TerminalCrossGrid.exact_matrix f.left f.right f.entryDegree f.rowCount
    f.columnCount (f.sampleList S) f.degree i hi
  have eq := remove_one (Γ := Γ) (stack true f.left f.entryDegree f.rowCount f.columnCount z)
    (stack false f.right f.entryDegree f.rowCount f.columnCount z) f.rowCount f.columnCount
  exact replace_matrix (same.eqTrans eq) (cross_error _ _ _ _ _ _ _ _ hr h.andE₁ h.andE₂)

theorem frame_floor (Y E B R S i : PTm n)
    (s : Γ ⊢[PRAAx] shape Y f.rowCount f.columnCount)
    (r : Γ ⊢[PRAAx] rank Y f.rowCount f.columnCount ≐ f.columnCount)
    (hr : Γ ⊢[PRAAx] le (frameDemand f Y E B) R)
    (hs : Γ ⊢[PRAAx] le (inverseMesh f (frameCap f Y)) S)
    (hi : Γ ⊢[PRAAx] lt i f.degree)
    (h : Γ ⊢[PRAAx] aligned f Y E B R (entry (f.sampleList S) i)) :
    Γ ⊢[PRAAx] floorTest f (inverseScale f (frameCap f Y)) S i := by
  have a := bounded_inverse _ _ _ s r
  ipra_rcases a as ⟨pos,bound,id⟩
  have e := frame_error f Y E B R S i (le_trans (Common.one_le_succ _) hr) hi h
  exact floor_of_inverse _ _ _ _ _ hi hs (reference_inverse _ _ _ _ _ _ _ hr e pos bound id)

#print axioms frame_error
#print axioms frame_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
