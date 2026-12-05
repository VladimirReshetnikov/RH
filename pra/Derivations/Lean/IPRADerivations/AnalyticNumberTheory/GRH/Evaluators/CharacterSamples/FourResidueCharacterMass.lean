import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourResidueAxisMass
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourResidueAxisMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicCycle

/-! The mass gap and the actual sampled cycle give an original, uncentered
four-column character value of magnitude at least one part in 128. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueCharacterMass
open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SmallModulusRealAxisMass (mass mass_cap)
open FourResidueAxisMass (column_order paid_gap)
open FourResidueAxisMargin (cycle weighted weighted_lower)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (block count)
open ChangedLevelCharacterSamples (sample)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
open RetainedCharacterDyadicCycle (cycleSamplePrecision cycle_dyadic)
open RetainedCharacterCycle (cycleSum)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (M K a b q h y o c : PTm n) :=
  let m := mass M K a b q
  let z := sample q o c
  weighted (m one) (m (one+h)) (m y) (m (y+h)) (unit K) (z (one+h)) (z y) (z (y+h))

/-- Factor out the smallest actual column, apply the paid scalar gap
and transfer the generated character's dyadic cycle bound. -/
theorem lower_at (M K a b q h y o c s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le b (two*a))
    (hh : Γ ⊢[PRAAx] le one h) (hy : Γ ⊢[PRAAx] le two y)
    (weightClock : Γ ⊢[PRAAx] le (num 128*succ M) (unit K))
    (samples : Γ ⊢[PRAAx] le (num 384*succ M+one) (unit s))
    (hc : Γ ⊢[PRAAx] le (phaseClock s) c) (cyc : Γ ⊢[PRAAx] le (cycleSamplePrecision q s) c)
    (readback : let T := entry (block q) o
      let z := sample q o c
      Γ ⊢[PRAAx] cycleSum (sndT T) q (fstT T) c ≐ cycle (z (one+h)) (z y) (z (y+h))) :
    Γ ⊢[PRAAx] lower (value (succ M) K a b q h y o c) one (num 128) := by
  let m := mass (succ M) K a b q
  let F := m (y+h)
  let d (r : PTm n) := monus (m r) F
  let z := sample q o c
  let D := unit K
  let U := unit s
  have hy' := le_trans Common.one_le_two hy
  have split (r : PTm n) (rle : Γ ⊢[PRAAx] le r (y+h)) : Γ ⊢[PRAAx] m r ≐ d r+F :=
    (eq_add_of_le (column_order (succ M) K a b q r (y+h) rle)).eqTrans (add_comm _ _)
  have eA := split one (le_trans hy' (le_add_right y h))
  have eB := split (one+h) (add_le_add_right h hy')
  have eC := split y (le_add_right y h)
  have actual := paid_gap M K a b q h y hb half hh hy weightClock
  have gain : Γ ⊢[PRAAx] le (num 64*(d (one+h)+d y)+D) (num 64*d one) := by
    have a' := natEq eA
    have b' := natEq eB
    have c' := natEq eC
    change Γ ⊢[PRAAx] le (num 64*(m (one+h)+m y)+D) (num 64*(m one+F)) at actual
    ipra_le sl actual using
      try ipra_simps
      rw [a',b',c']
      ring
  have cap (r : PTm n) : Γ ⊢[PRAAx] le (d r) (succ M*D) :=
    le_trans (Common.monus_le_self _ _) (mass_cap _ _ _ _ _ _)
  have budget : Γ ⊢[PRAAx] le (num 128*(d (one+h)+d y+F)+one) (U*D) := by
    have fit := mul_le_mul_right D samples
    ipra_le sl fit + 128*sl (cap (one+h)) + 128*sl (cap y) + 128*sl (mass_cap (succ M) K a b q (y+h)) + sl (unit_positive (Γ := Γ) K)
  have pos := Common.pos_of_one_le hq
  have hcy := bound_congr readback (.eqRefl _) (.eqRefl _) (cycle_dyadic q o c s pos ho cyc)
  have floor := weighted_lower (d one) (d (one+h)) (d y) F D U (z (one+h)) (z y) (z (y+h))
    (unit_positive K) (unit_positive s) gain budget (sample_bound _ _ _ _ _ pos ho hc)
    (sample_bound _ _ _ _ _ pos ho hc) hcy
  have read := qadd_congr (qadd_congr (qadd_congr (radius_congr eA (.eqRefl D))
    (qmul_congr (.eqRefl (z (one+h))) (radius_congr eB (.eqRefl D))))
    (qmul_congr (.eqRefl (z y)) (radius_congr eC (.eqRefl D)))) (.eqRefl (qmul (z (y+h)) (radiusPoint F D)))
  exact lower_congr read.eqSymm (.eqRefl _) (.eqRefl _) floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourResidueCharacterMass
