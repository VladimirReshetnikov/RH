import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCyclicCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCyclicFourierShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeClassParity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedModeReflection

/-! The shifted synthesis phases descend exactly from the period grid
to the conductor. The positive Fourier mode uses the negative residue
and the complementary Fourier mode uses the positive residue. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModePhase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)
open CharacterAdditiveGram (frequency)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseArithmetic (rootSample_scale_order)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedCyclicCharacter (scaled_remainder)
open TwistThetaCyclicFourierShift (shiftPhase)
open TwistThetaNativeClassParity (negativeIndex)
open TwistThetaPeriodizedFourierFold (mode)
open TwistThetaPeriodizedModeReflection (root_congr mode_reflect)
open TwistThetaSignedPeriodizedRows (positive_pair_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

theorem mode_bound (p P j r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (phaseClock zero) p) :
    Γ ⊢[PRAAx] bounded (mode p P j r) two one := by
  have small := le_of_lt (div_mod_at (x := j*r) (Common.pos_of_one_le hP)).andE₂
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _)
    ((congrAdd (pw_zero two) (.eqRefl one)).eqTrans (by ipra_ring)) (pw_zero two)
    (RetainedCharacterDyadicRadius.root_bound p P _ zero hP small hp)

theorem rescale (p P F u j r : PTm n) (hF : Γ ⊢[PRAAx] le one F) (hu : Γ ⊢[PRAAx] le one u)
    (size : Γ ⊢[PRAAx] P ≐ F*u) :
    Γ ⊢[PRAAx] mode p P j (r*u) ≐ mode p F j r := by
  have address := (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] j*(r*u) ≐ u*(j*r)) size).eqTrans
    (scaled_remainder F u (j*r) hF hu)
  refine (?_ : Γ ⊢[PRAAx] _ ≐ rootSample p (u*F) (u*rem (j*r) F)).eqTrans
    (rootSample_scale_order p F _ u hF hu)
  unfold mode
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p, size.eqTrans (mul_comm _ _), address] using [subst_rootSample]

theorem complement_address (P a b : PTm n) (hb : Γ ⊢[PRAAx] le b P) (ordered : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] frequency P a b ≐ monus P (monus b a) := by
  apply (Common.monus_of_eq (a := P) (b := monus b a) (d := frequency P a b) ?_).eqSymm
  unfold frequency
  ipra_lc natEq (eq_add_of_le hb)+natEq (eq_add_of_le ordered)

theorem positive_phase (p P F u a b r : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hu : Γ ⊢[PRAAx] le one u) (size : Γ ⊢[PRAAx] P ≐ F*u)
    (hr : Γ ⊢[PRAAx] le r F) (hb : Γ ⊢[PRAAx] le b P) (ordered : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] shiftPhase p P (frequency P a b) (r*u) ≐ mode p F (negativeIndex F (monus a b)) r := by
  let j := monus a b
  have hP := le_congr (.eqRefl _) size.eqSymm (positive_product _ _ hF hu)
  have cut := eq_add_of_le hr
  have reduced : Γ ⊢[PRAAx] monus P (r*u) ≐ monus F r*u := by
    apply Common.monus_of_eq
    ipra_lc natEq size+𝔞 u*natEq cut
  have address := (positive_pair_residue P a b (monus P (r*u)) hP hb ordered).eqTrans
    (congrAp2 remF (congrMul (.eqRefl j) reduced) (.eqRefl P))
  have scaled := rescale p P F u j (monus F r) hF hu size
  have pos := Common.pos_of_one_le hF
  have split := div_mod_at (x := j) pos
  have comp := eq_add_of_le (le_of_lt split.andE₂)
  have e : Γ ⊢[PRAAx] j*monus F r+F*(r+quo j F*r) ≐ negativeIndex F j*r+F*j := by
    unfold negativeIndex
    ipra_lc -𝔞 j*natEq cut-𝔞 r*natEq split.andE₁+𝔞 r*natEq comp
  exact (root_congr p P address).eqTrans (scaled.eqTrans (root_congr p F (rem_eq_of_eq pos e)))

theorem negative_phase (p P F u a b r : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hu : Γ ⊢[PRAAx] le one u) (size : Γ ⊢[PRAAx] P ≐ F*u)
    (hr : Γ ⊢[PRAAx] le r F) (hb : Γ ⊢[PRAAx] le b P) (ordered : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] shiftPhase p P (frequency P a b) (r*u) ≐ mode p F (monus b a) r := by
  let j := monus b a
  let s := monus P (r*u)
  have hP := le_congr (.eqRefl _) size.eqSymm (positive_product _ _ hF hu)
  have hj : Γ ⊢[PRAAx] le j P := le_trans (Common.monus_le_self _ _) hb
  have inside := le_congr (.eqRefl _) size.eqSymm (mul_le_mul_right u hr)
  have comp := complement_address P a b hb ordered
  have first := root_congr p P (congrAp2 remF (congrMul comp (.eqRefl s)) (.eqRefl P))
  have last := root_congr p P (congrAp2 remF (congrMul (.eqRefl j) (Common.monus_monus_of_le inside)) (.eqRefl P))
  exact first.eqTrans ((mode_reflect p P j s hP hj (Common.monus_le_self _ _)).eqTrans
    (last.eqTrans (rescale p P F u j r hF hu size)))

#print axioms mode_bound
#print axioms positive_phase
#print axioms negative_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddModePhase
