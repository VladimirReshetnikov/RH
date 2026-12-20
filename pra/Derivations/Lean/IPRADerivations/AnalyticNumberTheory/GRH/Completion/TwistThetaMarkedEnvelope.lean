import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalMarkedMoments
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedNormRoots

/-! Lower rational square-root observations of the actual timed theta
norms, with an explicit bound on the width of each bracket. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMarkedEnvelope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianWeightedNormRoots (lower upper subst_lower bracket)
open GaussianRationalFiniteSum renaming sum → gsum, subst_sum → subst_gsum
open RationalArithmetic (add multiply negative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalConvexSecants (nonnegative scale)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalSquareRootBounds (square)
open TwistChoiceSelection (parameters markedCount)
open TwistThetaCandidateReadback (primeThetaBody)
open TwistThetaOriginalCoefficients (originalBody originalData)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaMarkedFirstMoment (primeNorm envelopeBound firstMoment)
open TwistThetaOriginalMarkedMoments (momentRadius original_marked_first_moment_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def theta (f : PTm 2) (N i x : PTm n) : PTm n :=
  gsum (primeThetaBody f) N (pairT (succ i) x)

ipra_subst theta [subst_gsum]

def sampleData (N U V x H : PTm n) : PTm n :=
  pairT (pairT N x) (pairT (pairT U V) H)

ipra_subst sampleData

def lowerBody (f : PTm 2) : PTm 2 :=
  let d := var 1
  let input := fstT d
  let time := fstT (sndT d)
  lower (theta f (fstT input) (var 0) (sndT input)) (fstT time) (sndT time) (sndT (sndT d))

theorem lower_at (f : PTm 2) (N U V i x H : PTm n) :
    Γ ⊢[PRAAx] inst2 (lowerBody f) i (sampleData N U V x H) ≐ lower (theta f N i x) U V H := by
  simp only [lowerBody, inst2, subst_lower, subst_theta, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, sampleData]
  ipra_rw* [fst_pair, snd_pair]

def upperAt (f : PTm 2) (N U V i x H : PTm n) : PTm n :=
  upper (theta f N i x) U V H

/-- The actual encoded lower row and its upper endpoint give the same
bracket for the literal prime theta norm. -/
theorem row_bracket (f : PTm 2) (N U V i x H : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H) :
    let w := multiply (fraction U V) (primeNorm f N i x)
    let l := inst2 (lowerBody f) i (sampleData N U V x H)
    let u := upperAt f N U V i x H
    Γ ⊢[PRAAx] nonnegative l ⋏ (rationalLE (square l) w ⋏
      (neg (rationalLE (square u) w) ⋏ rationalLE (add u (negative l)) (fraction one H))) := by
  intro w l u
  have read := lower_at (Γ := Γ) f N U V i x H
  ipra_rcases (bracket (theta f N i x) U V H hV hH) as ⟨positive, low, high, width⟩
  exact .andI (rationalLE_congr (.eqRefl _) read.eqSymm positive)
    (.andI (rationalLE_congr (RationalAlgebra.multiply_congr read read).eqSymm (.eqRefl _) low)
      (.andI high (rationalLE_congr
        (RationalAlgebra.add_congr (.eqRefl _) (RationalAlgebra.negative_congr read.eqSymm)) (.eqRefl _) width)))

/-- The computed rows supply both of the hypotheses of the marked
first-moment theorem. The square comparison holds at every row. -/
theorem envelope_rows (f detector : PTm 2) (N X U V x y H : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] nonnegativeRows (lowerBody f) X (sampleData N U V x H) ⋏
      envelopeBound f detector (lowerBody f) N X U V x y (sampleData N U V x H) := by
  refine .andI ?_ ?_
  · unfold nonnegativeRows
    ipra_enter [_hi] with [hV, hH] using [subst_sampleData]
    exact (row_bracket f (Syn.shift N) (Syn.shift U) (Syn.shift V) (var 0)
      (Syn.shift x) (Syn.shift H) hV hH).andE₁
  · unfold envelopeBound
    ipra_enter [_hi, _marked] with [hV, hH] using [subst_sampleData]
    exact (row_bracket f (Syn.shift N) (Syn.shift U) (Syn.shift V) (var 0)
      (Syn.shift x) (Syn.shift H) hV hH).andE₂.andE₁

/-- The literal lower square-root samples of the original theta norms
satisfy the explicit marked first-moment estimate. -/
theorem sampled_first_moment_le (f detector : PTm 2) (N T U V j coefficientPrecision amplitudeData piData
    k timePrecision reciprocalPrecision modulus residue detectorData H : PTm n)
    (hk : Γ ⊢[PRAAx] le two k) (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V)
    (hScale : Γ ⊢[PRAAx] le V (T*U)) (hj : Γ ⊢[PRAAx] le j one)
    (coef : Γ ⊢[PRAAx] unitAmplitudes f N amplitudeData) (hH : Γ ⊢[PRAAx] le one H) :
    let y := parameters modulus residue detectorData
    let g := originalBody f
    let x := originalData U V j coefficientPrecision amplitudeData piData
    let first := firstMoment detector (lowerBody g) (T*T) y (sampleData N U V x H)
    Γ ⊢[PRAAx] rationalLE (multiply first first)
      (scale (markedCount detector (T*T) y) (momentRadius T k U V timePrecision)) := by
  intro y g x first
  ipra_rcases (envelope_rows g detector N (T*T) U V x y H hV hH) as ⟨positive, domination⟩
  exact original_marked_first_moment_le f detector (lowerBody g) N T U V j coefficientPrecision
    amplitudeData piData k timePrecision reciprocalPrecision modulus residue detectorData (sampleData N U V x H)
    hk hN hV hScale hj coef positive domination

#print axioms row_bracket
#print axioms sampled_first_moment_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMarkedEnvelope
