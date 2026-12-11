import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedAbelHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedCompactPoisson
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedReciprocalSlice
import IPRADerivations.Core.RewriteTactics

/-! The complete retained-character prefix of the stored Mellin chart.
The part below the reciprocal seam uses Abel cancellation. The rest
uses the actual Poisson comparison and the unmarked detector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedLeftPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GeneratedExponentTables (count)
open RectangularGridIndex (column last row)
open RetainedPrimitivePacket (conductor)
open TwistChoiceSelection (parameters)
open TwistThetaCharacterAmplitudes (characterBody)
open TwistThetaCoefficientPhaseTransfer (subst_data)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaCommonMellinPolynomialSlices (origin_polynomial_split)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaGammaStripChart (radius)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAbelAllHigh (width_head_guards)
open TwistThetaOrdinaryStoredSubstitution (substSchedule subst_uniform)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedLogCap)
open TwistThetaPanelSchedule (precision)
open TwistThetaPrimitiveCatalogueEntries (subst_thetaParity)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaRetainedAbelBudget (head_cost_paid conductor_bounds)
open TwistThetaRetainedAbelHead (stored_head)
open TwistThetaRetainedCompactPoisson (stored_poisson)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaRetainedPrimitiveData (data thetaParity)
open TwistThetaRetainedReciprocalSlice (stored_compact_slice)
open TwistThetaStripBoundaryInputs (gridPoint)
open TwistThetaStripGrid (denominator denominator_positive height imaginaryNumerator width)
open TwistThetaStripMollifierVertex (phaseNumerator phaseDenominator indexed_vertex)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def storedPrefix (d Q o s t z Y C : PTm n) : PTm n :=
  let J := uniformSchedule t z Y C
  let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  originPolynomial characterBody I J.columns d J.timeDenominator (thetaParity Q o) J.rowClock
    (data Q o s) z (radius Y+one) (storedLogCap t J) J.rowClock

@[simp] theorem subst_storedPrefix {m : ℕ} (σ : Fin n → PTm m) (d Q o s t z Y C : PTm n) :
    Syn.subst σ (storedPrefix d Q o s t z Y C) =
      storedPrefix (Syn.subst σ d) (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ s)
        (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ Y) (Syn.subst σ C) := by
  have chart := subst_uniform σ t z Y C
  simp [storedPrefix, ← chart, substSchedule, subst_thetaParity, subst_data, one]

theorem time_floor (Q g W h : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hg : Γ ⊢[PRAAx] le one g)
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width Q g h) W) :
    Γ ⊢[PRAAx] le (num 128) (pw (Q*W) g) := by
  ipra_rcases (width_head_guards Q g W h hQ hg scheduled) as ⟨large, base⟩
  have hS := le_trans (pw_one_le Common.one_le_two g) base
  have floor := le_congr (pw_numeral 2 7) (.eqRefl _) (pw_le_pw_exp Common.one_le_two
    (by ipra_le! : Γ ⊢[PRAAx] le (num 7) (num 50)))
  exact le_trans (le_trans floor large) (le_congr (pw_one (Q*W)) (.eqRefl _) (pw_le_pw_exp hS hg))

set_option maxHeartbeats 1100000 in
/-- The detector's original phase precision suffices for both sides of
the seam. The auxiliary high-time clock can be chosen internally. -/
theorem prefix_bound (d Q o a g W s p₀ z h b i : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hW : Γ ⊢[PRAAx] le one W) (size : Γ ⊢[PRAAx] le two (Q*W))
    (hg : Γ ⊢[PRAAx] le one g) (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width Q g h) W)
    (hd : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (class7 : Γ ⊢[PRAAx] rem (succ d) (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) (succ d) ≐ one)
    (small : Γ ⊢[PRAAx] le (conductor Q o*succ d) (pw (Q*W) (two*g)))
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le i (last (width b) (height (stripHeight (Q*W) g h) b)))
    (bits : Γ ⊢[PRAAx] le (detectorBits (pw (Q*W) g)) s)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision Q g W) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters Q a (selectorData Q g W s p₀ z)) ≐ zero) :
    let S := Q*W
    let t := pw S g
    let Y := stripHeight S g h
    let C := S*S+num 3
    Γ ⊢[PRAAx] bounded (evaluate (storedPrefix d Q o s t z Y C) (gridPoint Y b i)) (two*C) one := by
  intro S t Y C
  let J := uniformSchedule t z Y C
  let V := J.timeDenominator
  let r := J.rowClock
  let I := pred (meshFactor t (coefficientCutoff t)*J.detectorRefinement)
  let P := conductor Q o*succ d
  let A := quo V (num 16*P)
  let L := monus I A
  let M := radius Y+one
  let E := storedLogCap t J
  let j := thetaParity Q o
  let x := data Q o s
  let D := denominator b
  let B := phaseDenominator D
  let w := shifted (phaseNumerator (column (width b) i) D (imaginaryNumerator Y b (row (width b) i))) B
  have large := time_floor Q g W h hQ hg scheduled
  have hP := positive_product _ _ (conductor_bounds Q o hQ ho).andE₁ (Common.one_le_succ d)
  have paid : Γ ⊢[PRAAx] le P (t*t) := le_congr (.eqRefl _) (by unfold t; ipra_pow_eq) small
  have hB : Γ ⊢[PRAAx] le one B := by
    ipra_pos with [denominator_positive b hb] using [D, B, phaseDenominator]
  ipra_rcases (indexed_vertex Y b i hb hi) as ⟨⟨_, phase, _, disk⟩, readPoint⟩
  have diskM : Γ ⊢[PRAAx] bounded (coefficient w B) M one :=
    bounded_radius_mono_one (le_add_right (radius Y) one) disk
  have charge := head_cost_paid Q o g W h (succ d) hQ ho hg scheduled (Common.one_le_succ d) small
  ipra_cases le_total I A as [before, after] with [hQ, ho, hW, size, hd, odd, class7, cop, bits, clock₀, off,
    large, hP, paid, hB, phase, diskM, readPoint, charge]
  · have head := (stored_head Q o d s t z Y C I w (radius Y) B hQ ho hd odd cop large paid
      bits hB phase diskM) (le_refl I) before
    have cap : le I A :: Γ ⊢[PRAAx] le (S*S) (two*C) := by unfold C; ipra_le 𝔞 S*𝔞 S+6
    exact bound_congr (evaluate_congr (.eqRefl _) readPoint) (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_one (le_trans charge cap) head)
  · let Δ := le A I :: Γ
    let K := precision (coefficientCutoff t) (normClock t (num 64))
    let p := widthPrecision Q g W+K
    have late : Δ ⊢[PRAAx] le K p := le_add_left _ _
    have rows := stored_poisson Q o s d t z Y C p hQ ho hd odd class7 cop large paid bits late
    have head := (stored_head Q o d s t z Y C A w (radius Y) B hQ ho hd odd cop large paid
      bits hB phase diskM) after (le_refl A)
    have compact := (stored_compact_slice d o Q a g W s p₀ p z P Y w (radius Y) B hQ ho hW size
      (le_trans (by ipra_le!) large) hP paid hB phase diskM clock₀ (le_add_right _ _) off) after late rows
    have cut : Δ ⊢[PRAAx] I ≐ A+L := eq_add_of_le after
    have terminal : Δ ⊢[PRAAx] originPolynomial characterBody I J.columns d V j r x z M E r ≐
        originPolynomial characterBody (A+L) J.columns d V j r x z M E r := by ipra_congr! with [cut]
    have split := origin_polynomial_split (Γ := Δ) characterBody A L J.columns d V j r x z M E r (centered w B)
    have read := (evaluate_congr terminal readPoint.eqSymm).eqTrans split
    have total := bounded_sum_one (bounded_radius_mono_one charge head) compact
    have cap : Δ ⊢[PRAAx] le (S*S+(S*S+one)) (two*C) := by unfold C; ipra_le!
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one cap total)

#print axioms prefix_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedLeftPrefix
