import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianParityVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalTruncation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! A uniform polynomial modulus for the actual finite prime theta sum
between two times with the same positive rational denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_right bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianNamedSmallPerturbationTransport (budgetNumerator budgetDenominator denominator_positive)
open TwistThetaGaussianShiftIdentity (piBound squareIncrement)
open TwistThetaGaussianParityVariation (sample subst_sample errorNumerator original_weight_variation)
open TwistThetaAmplitudes (unitAmplitudes amplitude_at subst_unitAmplitudes)
open TwistThetaCandidateReadback (primeThetaBody primeCharacter prime_body_at)
open TwistThetaOriginalCoefficients (originalBody originalData original_body_at subst_originalData)
open TwistThetaOriginalTruncation (thetaSum character_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def smallPanel (N W V x : PTm n) : Fm PTm n := le (num 32*N*N*W*piBound x) V
def rowNumerator (N W V x p q : PTm n) : PTm n :=
  (N+num 1536*N*N*N*piBound x)*W*(V*unit p*unit q)+(num 16*N)*(V*V)*(unit p+unit q)

ipra_subst smallPanel [GaussianNameBounds.subst_U]
ipra_subst rowNumerator [GaussianNameBounds.subst_U, GaussianCoefficientNameBounds.subst_unit]

private theorem uniform_sample_variation (a N U W V j x p q : PTm n)
    (ha : Γ ⊢[PRAAx] le a N) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (high : Γ ⊢[PRAAx] le (U+W) (num 16*V))
    (mesh : Γ ⊢[PRAAx] smallPanel N W V x) :
    Γ ⊢[PRAAx] distanceBounded (sample (a*(U+W)) V j x p) (sample (a*U) V j x q)
      (rowNumerator N W V x p q) (budgetDenominator p q (V*V)) := by
  let A := a*U
  let E := a*W
  let G := squareIncrement A E
  let M := num 16*N
  let Q := piBound x
  have hM : Γ ⊢[PRAAx] le one M := by ipra_pos with [hN] using [M]
  have hD : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  have low := le_trans (le_add_right U W) high
  have cap : Γ ⊢[PRAAx] le A (M*V) :=
    le_congr (.eqRefl _) (by dsimp only [M]; ipra_ring) (Common.mul_le_mul ha low)
  have twoNodes : Γ ⊢[PRAAx] le (U+(U+W)) (num 32*V) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ low high)
  have linear : Γ ⊢[PRAAx] le (two*A+E) (num 32*N*V) :=
    le_congr (by dsimp only [A,E]; ipra_ring) (by ipra_ring) (Common.mul_le_mul ha twoNodes)
  have inc : Γ ⊢[PRAAx] le E (N*W) := mul_le_mul_right W ha
  have gap : Γ ⊢[PRAAx] le G (num 32*N*N*W*V) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul inc linear)
  have small : Γ ⊢[PRAAx] le (G*Q) (V*V) := le_trans (mul_le_mul_right Q gap)
    (le_congr (by dsimp only [Q,smallPanel] at mesh ⊢; ipra_ring) (.eqRefl _) (mul_le_mul_right V mesh))
  have original := original_weight_variation A E V j x M p q hV hM hj cap small
  have charge : Γ ⊢[PRAAx] le (errorNumerator A E V x M p q) (rowNumerator N W V x p q) := by
    unfold errorNumerator budgetNumerator rowNumerator
    have pay := add_le_add₂ (mul_le_mul_right (V*unit p*unit q) inc)
      (add_le_add₂ (mul_le_mul_right (M*num 3*Q*unit p*unit q) gap)
        (le_refl (M*(V*V)*(unit p+unit q))))
    exact le_congr (by dsimp only [Q,G]; ipra_ring) (by dsimp only [M,Q]; ipra_ring) pay
  have read : Γ ⊢[PRAAx] sample (A+E) V j x p ≐ sample (a*(U+W)) V j x p := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [(by dsimp only [A,E]; ipra_ring), .eqRefl V, .eqRefl j, .eqRefl x, .eqRefl p]
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same (denominator_positive p q _ hD) charge original)

private theorem prime_sample_at (f : PTm 2) (i r U V j p x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (primeThetaBody (originalBody f)) i (pairT r (originalData U V j p x z)) ≐
      qmul (qmul (primeCharacter r (succ i)) (inst2 f i x)) (sample (succ i*U) V j z p) := by
  let a := inst2 f i x
  let w := sample (succ i*U) V j z p
  let c := primeCharacter r (succ i)
  have read := (prime_body_at (Γ := Γ) (originalBody f) r (originalData U V j p x z) i).eqTrans
    (qmul_congr (original_body_at f i U V j p x z) (.eqRefl c))
  exact read.eqTrans ((qmul_commutative (qmul a w) c).eqTrans (qmul_associative c a w).eqSymm)

private theorem prime_panel_row (f : PTm 2) (i N r U W V j p q x z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (high : Γ ⊢[PRAAx] le (U+W) (num 16*V))
    (mesh : Γ ⊢[PRAAx] smallPanel N W V z) (amp : Γ ⊢[PRAAx] bounded (inst2 f i x) one one) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (primeThetaBody (originalBody f)) i (pairT r (originalData (U+W) V j p x z)))
      (inst2 (primeThetaBody (originalBody f)) i (pairT r (originalData U V j q x z)))
      (rowNumerator N W V z p q) (budgetDenominator p q (V*V)) := by
  have hD : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  have phase := bounded_product_one_right (le_refl one) (character_unit r (succ i)) amp
  have hPhase := bound_congr (.eqRefl _) (one_mul one) (.eqRefl _) phase
  have shift := uniform_sample_variation (succ i) N U W V j z p q hi hN hV hj high mesh
  have product := distance_mul_left_one (denominator_positive p q _ hD) hPhase shift
  exact distance_congr (prime_sample_at f i r (U+W) V j p x z).eqSymm
    (prime_sample_at f i r U V j q x z).eqSymm (one_mul _) (.eqRefl _) product

/-- The actual length-N prime theta sum varies between two panel times
by a polynomial leading radius and the exact two dyadic clock errors. -/
theorem original_theta_panel_variation (f : PTm 2) (N r U W V j p q x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (high : Γ ⊢[PRAAx] le (U+W) (num 16*V)) (mesh : Γ ⊢[PRAAx] smallPanel N W V z)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] distanceBounded
      (thetaSum f N r (U+W) V j p x z) (thetaSum f N r U V j q x z)
      (N*rowNumerator N W V z p q) (budgetDenominator p q (V*V)) := by
  have hD : Γ ⊢[PRAAx] le one (V*V) := by ipra_pos with [hV]
  apply QSumTactics.qsum_distance_bounded _ _ _ _ _ _ _ (denominator_positive p q _ hD)
  ipra_enter [hi] with [hN, hV, hj, high, mesh, coef]
    using [subst_originalData, subst_unitAmplitudes, subst_smallPanel, subst_rowNumerator,
      GaussianNamedSmallPerturbationTransport.subst_budgetDenominator]
  exact prime_panel_row f (var 0) (Syn.shift N) (Syn.shift r) (Syn.shift U) (Syn.shift W)
    (Syn.shift V) (Syn.shift j) (Syn.shift p) (Syn.shift q) (Syn.shift x) (Syn.shift z)
    hi hN hV hj high mesh (amplitude_at f (Syn.shift N) (Syn.shift x) (var 0) coef hi)

#print axioms original_theta_panel_variation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPanelVariation
