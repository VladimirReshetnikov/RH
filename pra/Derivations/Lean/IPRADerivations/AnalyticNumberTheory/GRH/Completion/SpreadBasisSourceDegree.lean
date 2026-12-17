import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedInputs
import IPRADerivations.Combinatorics.WeightedTests.FiberMassBound
import IPRADerivations.Foundations.WeightedCounts

/-! # The source degree and the explicit short basis constant

There are f colours of rank k. Charge k for each determinant and a
for the boxes in each colour. With at most f*k global rows, the base
6*h*(f*k)^2 covers the square of the number of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Foundations.WeightedCounts (labelWeight)
open SpreadDecayLogBinomial (le_mul_self)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (massBound subst_massBound sum_le_of_mass_bound)
open SourceCoefficientReductionPivotMember (tableHeightBody heightTotal)
open SpreadMassFibers (covers subst_covers)
open TerminalSourceFamilyTable (columnColours subst_columnColours columns subst_columns familyAt tableSize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boxesByColour (S c f a : PTm n) :=
  covers labelWeight (columns S) f (columnColours S) ⋏
  massBound labelWeight tableHeightBody (columns S) f (columnColours S) (pairT S c) a

def sourceBase (k f h : PTm n) := num 6 * h * pw (f*k) two

def sourceDegree (k f a : PTm n) := k*f + f*a

def sourceBound (k f h a : PTm n) := pw (sourceBase k f h) (num 6 * sourceDegree k f a)

ipra_subst boxesByColour [subst_covers,subst_massBound,subst_columnColours,subst_columns]
ipra_subst sourceBase
ipra_subst sourceDegree
ipra_subst sourceBound [subst_sourceBase,subst_sourceDegree]

variable {S c q k f a h : PTm n}

theorem boxes_le (h : Γ ⊢[PRAAx] boxesByColour S c f a) :
    Γ ⊢[PRAAx] le (heightTotal S c) (f*a) :=
  sum_le_of_mass_bound h.andE₁ h.andE₂

theorem source_room (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f) (hh : Γ ⊢[PRAAx] le one h)
    (rows : Γ ⊢[PRAAx] le q (f*k)) (boxes : Γ ⊢[PRAAx] boxesByColour S c f a) :
    Γ ⊢[PRAAx] degreeRoom S q c k f (sourceBase k f h) (sourceBase k f h)
      (sourceDegree k f a) (sourceBound k f h a) := by
  have e : Γ ⊢[PRAAx] pw (f*k) two ≐ (f*k)*(f*k) := by ipra_pow_eq
  have big : Γ ⊢[PRAAx] le ((f*k)*(f*k)) (sourceBase k f h) := by
    unfold sourceBase
    ipra_rw [e]
    ipra_le! with [hh]
  have hfk : Γ ⊢[PRAAx] le k (f*k) := by ipra_le! with [hf]
  have size : Γ ⊢[PRAAx] le k (sourceBase k f h) :=
    le_trans hfk (le_trans (le_mul_self _) big)
  have hw := Common.add_le_add (le_refl (k*f)) (boxes_le boxes)
  exact .andI hc (.andI ht (.andI (le_trans (Common.mul_le_mul rows rows) big)
    (.andI (le_refl _) (.andI size (.andI (le_trans hk size) (.andI hw (le_refl _)))))))

#print axioms boxes_le
#print axioms source_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
