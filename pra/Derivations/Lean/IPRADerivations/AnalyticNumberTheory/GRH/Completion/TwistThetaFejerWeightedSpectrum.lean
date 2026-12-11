import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerApproximation

/-! The finite Fejér convolution expands exactly into pairs of the
literal sampled Fourier modes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerWeightedSpectrum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFrequencyEnergy (energyMatrix energyBody energy_row)
open GaussianRationalFubini (row rowBody row_entry rowFirst rowSumBody row_sum_at columnFirst)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (weight subst_weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaFejerApproximation (convolution weightedBody weighted_at)
open TwistThetaFejerMean (modeBody)
open TwistThetaFejerNormalizedMean (native_kernel_energy)
open TwistThetaFejerWeightedErrors (average)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p P M x : PTm n) : PTm n := pairT x (pairT M (pairT p P))
ipra_subst data

def matrix (f : PTm 2) : PTm 3 :=
  qmul (inst2 f (var 0) (fstT (var 2))) (inst3 (energyMatrix modeBody) (var 0) (var 1) (sndT (var 2)))

theorem matrix_at (f : PTm 2) (p P M x r t : PTm n) : Γ ⊢[PRAAx]
    inst3 (matrix f) r t (data p P M x) ≐
      qmul (inst2 f r x) (inst3 (energyMatrix modeBody) r t (pairT M (pairT p P))) := by
  let z := pairT M (pairT p P)
  change Γ ⊢[PRAAx] Syn.subst ![r,t,pairT x z] (matrix f) ≐ _
  simp only [matrix, subst_qmul, subst_inst2, subst_inst3, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact qmul_congr (congrInst2 f (.eqRefl _) (fst_pair x z))
    (congrInst3 (energyMatrix modeBody) (.eqRefl _) (.eqRefl _) (snd_pair x z))

private theorem weighted_row (f : PTm 2) (p P M x r : PTm n) (hM : Γ ⊢[PRAAx] le one M) : Γ ⊢[PRAAx]
    row (matrix f) r (M*M) (data p P M x) ≐
      qmul (inst2 f r x) (inst2 (energyBody modeBody) r (pairT M (pairT p P))) := by
  let B := rowBody (energyMatrix modeBody)
  let v := inst2 f r x
  let y := pairT r (pairT M (pairT p P))
  let z := data p P M x
  have pull : Γ ⊢[PRAAx] row (matrix f) r (M*M) z ≐ sum (multiplyBody B) (M*M) (pairT v y) := by
    unfold row
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_live] using [v, y, z, Syn.shift, subst_pairT, subst_data, PTm.subst_mul]
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh M*sh M) :: Γ.map Fm.shift
    let d := data (sh p) (sh P) (sh M) (sh x)
    let z' := pairT (sh M) (pairT (sh p) (sh P))
    have lhs := (congrInst3 (Γ := Δ) (matrix f) (fst_pair (sh r) d) (.eqRefl i) (snd_pair (sh r) d)).eqTrans
      (matrix_at f (sh p) (sh P) (sh M) (sh x) (sh r) i)
    have rhs := (multiply_body_at (Γ := Δ) B (inst2 f (sh r) (sh x)) i (pairT (sh r) z')).eqTrans
      (qmul_congr (.eqRefl _) (row_entry (energyMatrix modeBody) (sh r) i z'))
    exact lhs.eqTrans rhs.eqSymm
  exact pull.eqTrans ((sum_multiply B v (M*M) y).eqTrans
    (qmul_congr (.eqRefl _) (energy_row modeBody M r (pairT p P) hM).eqSymm))

private theorem convolution_row (f : PTm 2) (p P M x r : PTm n) (hM : Γ ⊢[PRAAx] le one M) : Γ ⊢[PRAAx]
    inst2 (weightedBody f) r (TwistThetaFejerApproximation.data p P M x) ≐
      qmul (weight one one M) (row (matrix f) r (M*M) (data p P M x)) := by
  let v := inst2 f r x
  let E := inst2 (energyBody modeBody) r (pairT M (pairT p P))
  let W := weight one one M
  exact (weighted_at f p P M x r).eqTrans
    ((qmul_congr (native_kernel_energy p P M r hM) (.eqRefl v)).eqTrans
      ((qmul_associative W E v).eqTrans
        (qmul_congr (.eqRefl W) ((qmul_commutative E v).eqTrans (weighted_row f p P M x r hM).eqSymm))))

/-- Apply the exact Fubini theorem after pulling out the fixed
normalization of the mode kernel. -/
theorem convolution_by_pairs (f : PTm 2) (p P M x : PTm n) (hM : Γ ⊢[PRAAx] le one M) : Γ ⊢[PRAAx]
    convolution f p P M x ≐ qmul (weight one one P)
      (qmul (weight one one M) (columnFirst (matrix f) P (M*M) (data p P M x))) := by
  let w := weight one one M
  let r := rowSumBody (matrix f)
  let y := pairT (M*M) (data p P M x)
  have scaleSum : Γ ⊢[PRAAx] sum (weightedBody f) P (TwistThetaFejerApproximation.data p P M x) ≐
      sum (multiplyBody r) P (pairT w y) := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_live] with [hM] using [w, y, Syn.shift, TwistThetaFejerApproximation.subst_data,
      GaussianRationalRiemannRefinement.subst_weight, subst_data, subst_pairT, PTm.subst_mul]
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let z := data (sh p) (sh P) (sh M) (sh x)
    let m := sh M*sh M
    have head := convolution_row f (sh p) (sh P) (sh M) (sh x) i hM
    exact head.eqTrans ((multiply_body_at r (weight one one (sh M)) i (pairT m z)).eqTrans
      (qmul_congr (.eqRefl _) (row_sum_at (matrix f) i m z))).eqSymm
  exact qmul_congr (.eqRefl _)
    (scaleSum.eqTrans ((sum_multiply r w P y).eqTrans
      (qmul_congr (.eqRefl _) (GaussianRationalFubini.fubini (matrix f) P (M*M) (data p P M x)))))

#print axioms convolution_by_pairs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerWeightedSpectrum
