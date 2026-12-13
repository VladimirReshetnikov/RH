import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountFees
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSupplement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftClassPrice

/-! Cover the supplemental columns by their actual squared length bound. A single binary length gives the short exponent and works even for a zero bound. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open EffectiveIndexLogarithm (log_le_of_le_two_pow)
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_represents)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (order_of_representations)
open RationalIntegerNormalization (normalize_preserves_value)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalLatticeSample (shortPrice)
open TerminalLiftKernel.Program (spend)
open TerminalRateBudget (scale scale_positive raw refinement)
open TerminalRateCeiling (top bottom paid fits under)
open TerminalRateMargin (cap)
open TerminalRateProduct (change_scale)
open TerminalSourceFamilyTable (columns)

variable {Γ : List (Fm PTm 1)}

def size (S q l : PTm 1) :=
  let b := retainedFillingCount (cellDiagram S q l) (columns S)
  let H := pw q (heightTotal S l)
  b*(H*H)

def short (D S q l : PTm 1) := ZT.ofNat (D*binaryLength (size S q l))

theorem cover (D k H : PTm 1) (hd : Γ ⊢[PRAAx] le one D) (a : ZT 1)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (D*binaryLength H)) a) :
    Γ ⊢[PRAAx] rationalLE (natCode H) (cap (scale D k) (raw k a)) := by
  let V := binaryLength H
  let X := pw two V
  let J := scale D k
  have hj := scale_positive D k hd
  have hx : Γ ⊢[PRAAx] le one X := pw_one_le Common.one_le_two V
  have init : Γ ⊢[PRAAx] under X one one (ZT.ofNat V*ZT.ofNat one) :=
    .andI (.andI hx (le_refl one)) (log_le_of_le_two_pow _ _ hx (le_refl _))
  have cost : Γ ⊢[PRAAx] under X one J (ZT.ofNat (J*V)) :=
    change_scale (le_refl one) hj init (by
      apply ZT.derive
      simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
      ring)
  have room : Γ ⊢[PRAAx] zle (ZT.ofNat (J*V)) (raw k a) := by
    dsimp only [J,V,scale,raw]
    ipra_zle 𝔞 (refinement k)*zsl h
  have cmp := fits X one J (raw k a) hj (spend hj cost room)
  have hb := (paid J (raw k a) hj).andE₁.andE₂
  refine transitive (natCode_order H X (binary_length_correct H).andE₁) ?_
  exact order_of_representations _ _ _ _ _ _ (natCode_represents X)
    (normalize_preserves_value _ _ hb) (le_refl _) hb (by ipra_zle sl cmp)

theorem short_paid (D k S q l : PTm 1) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rationalLE (shortPrice S q l) (cap (scale D k) (raw k (short D S q l))) :=
  cover D k (size S q l) hd _ (PolynomialBisection.zle_refl _)

#print axioms cover
#print axioms short_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
