import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceStability
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramInverseBounds

/-! Use a nonsingular pilot matrix to choose the height allowance before sampling. Only the indicated square block needs to follow the pilot. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryDistances)
open GaussianRationalHorner (qzero)
open GaussianRationalL1 (raw_den_positive)
open GaussianScalarDeterminant (scalarDet)
open TerminalReferenceGram (minorDen minorPrecision stable_minor gram_of_minor)
open TerminalRowGramVariation (entriesBounded)
open TerminalRowIncreasing (increasingWordBit)
open TerminalRowMinor (rowMinor)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pilotPrice (X b m R : PTm n) :=
  let D := two*minorDen X m
  framePrice b m R (D*D)

def follows (Y b m u X : PTm n) :=
  lt u (pw b m) ⋏ increasingWordBit b m u ≐ one ⋏ neg (scalarDet X m ≐ qzero) ⋏
  entryDistances (rowMinor Y (digitRows b m u) m) X m one (minorPrecision X m)

theorem height_of_pilot (Y b m u X R : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (caps : Γ ⊢[PRAAx] entriesBounded Y b m R) (h : Γ ⊢[PRAAx] follows Y b m u X) :
    Γ ⊢[PRAAx] le (TerminalReferenceGram.height Y b m) (pilotPrice X b m R) := by
  unfold follows at h
  ipra_rcases h as ⟨hu,inc,ne,near⟩
  have hd : Γ ⊢[PRAAx] le one (two*minorDen X m) :=
    Common.one_le_mul _ _ Common.one_le_two (raw_den_positive _)
  have d := stable_minor _ _ _ ne near
  exact height_from_determinant Y b m R _ caps (Common.one_le_mul _ _ hd hd)
    (gram_of_minor Y b m u _ hb hu inc hd d)

#print axioms height_of_pilot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
  (pilotPrice follows height_of_pilot)

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
