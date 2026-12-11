import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOriginalGaussian

/-! Actual Gaussian weights of the finite theta coefficient rows, using
the original named pi input and its computed per-row observation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalCoefficients

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power bounded_product_one_left bound_congr)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open TwistThetaOriginalGaussian (weightF weightData piClock weightCutoff weight_cutoff_guard weight_at)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard)
open TwistThetaGaussianEnvelope (weightNumerator weightDenominator envelope)
open TwistThetaGaussianReadback (weight_readback)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def originalData (U V j p x z : PTm n) : PTm n :=
  pairT (pairT U V) (pairT (pairT j p) (pairT x z))

def originalTerm (f : PTm 2) (i U V j p x z : PTm n) : PTm n :=
  let A := succ i*U
  qmul (inst2 f i x) (qmul (power (radiusPoint A V) j) (ap2 weightF p (weightData A V z)))

ipra_subst originalData
ipra_subst originalTerm [subst_inst2, subst_ap2]

def originalBody (f : PTm 2) : PTm 2 :=
  let q := var 1
  let u := fstT q
  let r := fstT (sndT q)
  let d := sndT (sndT q)
  originalTerm f (var 0) (fstT u) (sndT u) (fstT r) (sndT r) (fstT d) (sndT d)

theorem original_body_at (f : PTm 2) (i U V j p x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (originalBody f) i (originalData U V j p x z) ≐ originalTerm f i U V j p x z := by
  simp only [originalBody, inst2, subst_originalTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, originalData]
  let rest := pairT (pairT j p) (pairT x z)
  have time := fst_pair (Γ := Γ) (pairT U V) rest
  have restRead := snd_pair (Γ := Γ) (pairT U V) rest
  have clocks := (congrFst restRead).eqTrans (fst_pair (pairT j p) (pairT x z))
  have inputs := (congrSnd restRead).eqTrans (snd_pair (pairT j p) (pairT x z))
  ipra_congr (originalTerm f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl i, (congrFst time).eqTrans (fst_pair U V), (congrSnd time).eqTrans (snd_pair U V),
      (congrFst clocks).eqTrans (fst_pair j p), (congrSnd clocks).eqTrans (snd_pair j p),
      (congrFst inputs).eqTrans (fst_pair x z), (congrSnd inputs).eqTrans (snd_pair x z)]
    using [subst_originalTerm]

/-- The original coefficient sample obeys the same two elementary
Gaussian envelopes as the finite quotient, at its own pi clock. -/
theorem original_weight_bound (f : PTm 2) (i U V j p x z : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hf : Γ ⊢[PRAAx] bounded (inst2 f i x) one one) :
    let A := succ i*U
    let t := piClock A z p
    let K := weightCutoff A z p
    let C := weightNumerator A V (piNumerator t) (piDenominator t) j K
    let D := weightDenominator A V (piNumerator t) (piDenominator t) j K
    Γ ⊢[PRAAx] le one D ⋏ le C D ⋏ le (A*A*C) (V*V*D) ⋏
      bounded (inst2 (originalBody f) i (originalData U V j p x z)) C D := by
  intro A t K C D
  ipra_rcases (pi_guard (Γ := Γ) t) as ⟨hH, hG⟩
  have hK := weight_cutoff_guard (Γ := Γ) A z p
  ipra_rcases (envelope A V (piNumerator t) (piDenominator t) j K hV hH hG hj hK) as ⟨hD, hUnit, hSquare⟩
  have gauss := (weight_at A V j z p hV).eqTrans
    (weight_readback A V (piNumerator t) (piDenominator t) j K hV hH hG hK)
  have row := (original_body_at f i U V j p x z).eqTrans (qmul_congr (.eqRefl _) gauss)
  exact .andI hD (.andI hUnit (.andI hSquare
    (bound_congr row.eqSymm (one_mul C) (.eqRefl D) (bounded_product_one_left hD hf (radius_bounded C D hD)))))

#print axioms original_weight_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOriginalCoefficients
