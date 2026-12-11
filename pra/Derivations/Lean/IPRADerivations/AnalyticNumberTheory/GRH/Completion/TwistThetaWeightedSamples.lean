import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTimedMoment

/-! Literal finite Gaussian weights on each positive theta input. A
complex coefficient bounded by one preserves the same rational radius
used in the exponent-cleared pair estimate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWeightedSamples

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalPolynomialExponential (subst_scalarSum)
open GaussianDominantPairAlgebra (radius_bounded)
open TwistThetaGaussianReadback (literalWeight weight_readback)
open TwistThetaGaussianEnvelope (weightNumerator weightDenominator envelope)
open TwistThetaCharacterFold (pairWeight)
open TwistThetaTimedMoment (timed_pair_bound)
open TwistReflectedJacobiBound (magnitude)
open TwistOddPartSquare (oddPart)
open TwistSquarePairIndex (leftIndex rightIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleData (U V G H j x : PTm n) : PTm n :=
  pairT (pairT U V) (pairT (pairT G H) (pairT j x))

/-- Both supplied bodies are read at the same zero-based index. The
Gaussian argument uses the corresponding positive integer. -/
def sampleTerm (f cut : PTm 2) (i U V G H j x : PTm n) : PTm n :=
  qmul (inst2 f i x) (literalWeight (succ i*U) V G H j (inst2 cut i x))

ipra_subst sampleData
ipra_subst sampleTerm [literalWeight, subst_scalarSum, subst_inst2]

def sampleBody (f cut : PTm 2) : PTm 2 :=
  let data := var 1
  let time := fstT data
  let scale := fstT (sndT data)
  let input := sndT (sndT data)
  sampleTerm f cut (var 0) (fstT time) (sndT time) (fstT scale) (sndT scale) (fstT input) (sndT input)

theorem sample_at (f cut : PTm 2) (i U V G H j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (sampleBody f cut) i (sampleData U V G H j x) ≐ sampleTerm f cut i U V G H j x := by
  simp only [sampleBody, inst2, subst_sampleTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, sampleData]
  ipra_rw* [fst_pair, snd_pair]

theorem sample_bound (f cut : PTm 2) (i U V G H j x : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (hG : Γ ⊢[PRAAx] le (two*H) G) (hj : Γ ⊢[PRAAx] le j one)
    (hc : Γ ⊢[PRAAx] le two (inst2 cut i x)) (hf : Γ ⊢[PRAAx] bounded (inst2 f i x) one one) :
    let A := succ i*U
    let K := inst2 cut i x
    let C := weightNumerator A V G H j K
    let D := weightDenominator A V G H j K
    Γ ⊢[PRAAx] le one D ⋏ bounded (inst2 (sampleBody f cut) i (sampleData U V G H j x)) C D := by
  intro A K C D
  have hD : Γ ⊢[PRAAx] le one D := (envelope A V G H j K hV hH hG hj hc).andE₁
  have read := weight_readback A V G H j K hV hH hG hc
  refine .andI hD (bound_congr ((sample_at f cut i U V G H j x).eqTrans (qmul_congr (.eqRefl _) read)).eqSymm
    (one_mul C) (.eqRefl _) ?_)
  exact bounded_product_one_left hD hf (radius_bounded C D hD)

/-- The literal timed pair in the finite moment satisfies the same
numerator and denominator bound as the normalized power comparison. -/
theorem actual_timed_pair_bound (f cut : PTm 2) (N T s U V G H j x : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hH : Γ ⊢[PRAAx] le one H)
    (hG : Γ ⊢[PRAAx] le (two*H) G) (hj : Γ ⊢[PRAAx] le j one)
    (leftCut : Γ ⊢[PRAAx] le two (inst2 cut (quo s N) x))
    (rightCut : Γ ⊢[PRAAx] le two (inst2 cut (rem s N) x))
    (leftCoeff : Γ ⊢[PRAAx] bounded (inst2 f (quo s N) x) one one)
    (rightCoeff : Γ ⊢[PRAAx] bounded (inst2 f (rem s N) x) one one) :
    let a := leftIndex N s
    let b := rightIndex N s
    let Kₐ := inst2 cut (quo s N) x
    let Kᵦ := inst2 cut (rem s N) x
    let Cₐ := weightNumerator (a*U) V G H j Kₐ
    let Cᵦ := weightNumerator (b*U) V G H j Kᵦ
    let Dₐ := weightDenominator (a*U) V G H j Kₐ
    let Dᵦ := weightDenominator (b*U) V G H j Kᵦ
    let P := magnitude (T*T) (oddPart (a*b))
    let x' := sampleData U V G H j x
    Γ ⊢[PRAAx] bounded (qmul (GaussianDominantPairAlgebra.radiusPoint U V)
      (pairWeight (sampleBody f cut) N (T*T) s x')) (U*P*Cₐ*Cᵦ) (V*Dₐ*Dᵦ) := by
  intro a b Kₐ Kᵦ Cₐ Cᵦ Dₐ Dᵦ P x'
  have left := sample_bound f cut (quo s N) U V G H j x hV hH hG hj leftCut leftCoeff
  have right := sample_bound f cut (rem s N) U V G H j x hV hH hG hj rightCut rightCoeff
  exact timed_pair_bound (sampleBody f cut) N (T*T) s x' U V Cₐ Dₐ Cᵦ Dᵦ hV
    left.andE₁ right.andE₁ left.andE₂ right.andE₂

#print axioms sample_at
#print axioms actual_timed_pair_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaWeightedSamples
