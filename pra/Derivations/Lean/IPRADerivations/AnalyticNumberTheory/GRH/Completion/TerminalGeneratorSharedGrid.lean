import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramProducer

/-! Select one precision and one monic root list for all three
global factors. The observations can use different radii, and only
the crossed Gram determinant has a nonzero reduction error. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSeparatedDeflation (separation)
open TerminalCrossScalar (shaped ready)
open TerminalGeneratorNorm (mesh)
open TerminalGramProducer (Rates ratio)

variable {Γ : List (Fm PTm 1)}

namespace TerminalGramProducer.Rates

variable (z : Rates)

def selectedCap := ratio z.selectedNum z.selectedDen
def shortCap := ratio z.shortNum z.shortDen

theorem gram_positive (k r : PTm 1) (pos : Γ ⊢[PRAAx] z.positive) :
    Γ ⊢[PRAAx] le one (z.gramDen k r) :=
  Common.one_le_mul _ _ pos.andE₁ (pw_one_le pos.andE₂.andE₁ (monus k r))

theorem short_sign (pos : Γ ⊢[PRAAx] z.positive) :
    Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.sign z.shortCap :=
  GaussianRationalL1.nonnegative_of_representation z.shortCap _ _ pos.andE₂.andE₁
    (RationalIntegerNormalization.normalize_preserves_value (ZT.ofNat z.shortNum) _ pos.andE₂.andE₁)

end TerminalGramProducer.Rates

namespace TerminalCorrectedGram.Data

variable (a : Data 1) (r : PTm 1) (z : Rates)

def commonClock :=
  a.clock a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) a.gramCost +
  a.clock a.G z.gammaNum z.gammaDen zero +
  a.clock a.Z z.volumeNum z.volumeDen zero

def commonBudget (E J : PTm 1) :=
  E + a.gapError (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) J +
  a.allowanceAt a.G z.gammaNum z.gammaDen zero J +
  a.allowanceAt a.Z z.volumeNum z.volumeDen zero J

def funded (J P t : PTm 1) :=
  a.fitsGrid a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) a.gramCost J P t ⋏
  a.fitsGrid a.G z.gammaNum z.gammaDen zero J P t ⋏
  a.fitsGrid a.Z z.volumeNum z.volumeDen zero J P t

def commonCaps (P t : PTm 1) :=
  a.capsAt a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) a.gramCost P t ⋏
  a.capsAt a.G z.gammaNum z.gammaDen zero P t ⋏
  a.capsAt a.Z z.volumeNum z.volumeDen zero P t

def norms :=
  a.normBound a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) ⋏
  a.normBound a.G z.gammaNum z.gammaDen ⋏
  a.normBound a.Z z.volumeNum z.volumeDen

theorem scheduled (E J : PTm 1) :
    let P := a.commonBudget r z E J
    let t := a.commonClock r z
    Γ ⊢[PRAAx] le E (mesh P t) ⋏ a.funded r z J P t := by
  refine .andI (TerminalGeneratorNorm.large _ _ _
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))) ?_
  refine .andI (.andI (le_trans (le_add_right _ _) (le_add_right _ _)) ?_) ?_
  · exact le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  · exact .andI (.andI (le_trans (le_add_left _ _) (le_add_right _ _))
        (le_trans (le_add_left _ _) (le_add_right _ _))) (.andI (le_add_left _ _) (le_add_left _ _))

theorem norms_of_grid (J P t : PTm 1) (hm : Γ ⊢[PRAAx] le one a.degree)
    (pos : Γ ⊢[PRAAx] z.positive) (hj : Γ ⊢[PRAAx] le one J)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList (mesh P t)) J)
    (paid : Γ ⊢[PRAAx] a.funded r z J P t) (h : Γ ⊢[PRAAx] a.commonCaps r z P t) :
    Γ ⊢[PRAAx] a.norms r z := by
  have shape := ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree) hm
  exact .andI (a.norm_of_grid a.D _ _ _ _ _ _ hm shape.andE₂.andE₂
      (z.gram_positive _ _ pos) hj gap paid.andE₁ h.andE₁)
    (.andI (a.norm_of_grid a.G _ _ _ _ _ _ hm (shaped _ _) pos.andE₂.andE₂.andE₁
      hj gap paid.andE₂.andE₁ h.andE₂.andE₁)
      (a.norm_of_grid a.Z _ _ _ _ _ _ hm (shaped _ _) pos.andE₂.andE₂.andE₂
        hj gap paid.andE₂.andE₂ h.andE₂.andE₂))

#print axioms scheduled
#print axioms norms_of_grid

end TerminalCorrectedGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
