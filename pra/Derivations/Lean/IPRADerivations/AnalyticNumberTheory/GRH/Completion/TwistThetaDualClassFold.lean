import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFiniteFourierFubini
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDualFourierPrefix

/-! The native dual prefix is exactly the finite fold of the original
Gaussian observations with their class phases and native residue coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDualClassFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (row rowFirst)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaDualFourierPrefix (dualPrefix coefficientBody frequencyData coefficient_at subst_frequencyData)
open TwistThetaFiniteFourierFubini (phaseBody phaseSum phase_at data subst_data matrix row_at weightedBody weighted_at weighted_fourier_fubini)
open TwistThetaGaussianParityVariation renaming sample → gaussianWeight, subst_sample → subst_gaussianWeight
open TwistThetaOriginalCoefficients (originalBody originalData original_body_at subst_originalData)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def positiveFrequency : PTm 2 := succ (var 0)

theorem positive_frequency_at (k x : PTm n) : inst2 positiveFrequency k x = succ k := by
  simp only [positiveFrequency, inst2, PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero]

def gaussianBody : PTm 2 :=
  let x := var 1
  let uv := fstT x
  let jp := fstT (sndT x)
  gaussianWeight (succ (var 0)*fstT uv) (sndT uv) (fstT jp) (sndT (sndT (sndT x))) (sndT jp)

theorem gaussian_at_parameter (k U V j p xArg z : PTm n) :
    Γ ⊢[PRAAx] inst2 gaussianBody k (originalData U V j p xArg z) ≐ gaussianWeight (succ k*U) V j z p := by
  let x := originalData U V j p xArg z
  let uv := fstT x
  let jp := fstT (sndT x)
  have u : Γ ⊢[PRAAx] fstT uv ≐ U := by ipra_pair_simp using [uv, x, originalData]
  have v : Γ ⊢[PRAAx] sndT uv ≐ V := by ipra_pair_simp using [uv, x, originalData]
  have jr : Γ ⊢[PRAAx] fstT jp ≐ j := by ipra_pair_simp using [jp, x, originalData]
  have pr : Γ ⊢[PRAAx] sndT jp ≐ p := by ipra_pair_simp using [jp, x, originalData]
  have zr : Γ ⊢[PRAAx] sndT (sndT (sndT x)) ≐ z := by ipra_pair_simp using [x, originalData]
  change Γ ⊢[PRAAx] inst2 gaussianBody k x ≐ _
  simp only [gaussianBody, inst2, subst_gaussianWeight, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, PTm.subst_mul, PTm.subst_succ]
  ipra_congr (gaussianWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [congrMul (.eqRefl (succ k)) u, v, jr, zr, pr]

theorem gaussian_at (k U V j p z : PTm n) :
    Γ ⊢[PRAAx] inst2 gaussianBody k (originalData U V j p zero z) ≐ gaussianWeight (succ k*U) V j z p :=
  gaussian_at_parameter k U V j p zero z

def dualKernel (index : PTm 2) (H l a N U V j p z : PTm n) : PTm n :=
  phaseSum index gaussianBody H l a N (originalData U V j p zero z)

theorem dual_class_row (index : PTm 2) (q o d c l a N U V j p z : PTm n) :
    Γ ⊢[PRAAx] row (matrix index gaussianBody) a N (data q o d c l (originalData U V j p zero z)) ≐
      qmul (nativeTwist q o d c a) (dualKernel index (q*d) l a N U V j p z) :=
  row_at index gaussianBody q o d c l a N (originalData U V j p zero z)

private theorem native_dual_row (q o d c l k U V j p xArg z : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedBody positiveFrequency gaussianBody) k (data q o d c l (originalData U V j p xArg z)) ≐
      inst2 (originalBody coefficientBody) k (originalData U V j p (frequencyData q o d c l) z) := by
  let x := originalData U V j p xArg z
  let W := gaussianWeight (succ k*U) V j z p
  let F := TwistThetaGaussFrequency.frequencySum q o d c l (succ k)
  let dft := frequencyData q o d c l
  have weighted := weighted_at (Γ := Γ) positiveFrequency gaussianBody q o d c l k x
  rw [positive_frequency_at] at weighted
  have left := weighted.eqTrans ((qmul_congr (gaussian_at_parameter k U V j p xArg z) (.eqRefl F)).eqTrans (qmul_commutative W F))
  have right : Γ ⊢[PRAAx] inst2 (originalBody coefficientBody) k (originalData U V j p dft z) ≐
      qmul (inst2 coefficientBody k dft) W := original_body_at coefficientBody k U V j p dft z
  exact left.eqTrans (right.eqTrans (qmul_congr (coefficient_at q o d c l k) (.eqRefl W))).eqSymm

theorem dual_weighted_prefix (q o d c l N U V j p xArg z : PTm n) :
    Γ ⊢[PRAAx] sum (weightedBody positiveFrequency gaussianBody) N (data q o d c l (originalData U V j p xArg z)) ≐
      dualPrefix q o d c l N U V j p z := by
  ipra_qsum_congr [_live] using [dualPrefix, subst_data, subst_originalData, subst_frequencyData]
  let sh (r : PTm n) := Syn.shift r
  exact native_dual_row (sh q) (sh o) (sh d) (sh c) (sh l) (var 0) (sh U) (sh V) (sh j) (sh p) (sh xArg) (sh z)

/-- The positive-frequency fold with the literal original Gaussian
clock is the same finite computation as summing its native class rows. -/
theorem dual_prefix_by_classes (q o d c l N U V j p z : PTm n) :
    Γ ⊢[PRAAx] rowFirst (matrix positiveFrequency gaussianBody) (q*d) N (data q o d c l (originalData U V j p zero z)) ≐
      dualPrefix q o d c l N U V j p z :=
  (weighted_fourier_fubini positiveFrequency gaussianBody q o d c l N (originalData U V j p zero z)).eqTrans
    (dual_weighted_prefix q o d c l N U V j p zero z)

#print axioms dual_class_row
#print axioms dual_prefix_by_classes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDualClassFold
