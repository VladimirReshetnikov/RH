import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianBinaryPeak
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRealEnergy

/-! # A sign table with its own diagonal as the coefficient signs

Given an arbitrary table of parity exponents B and weights |g|²,
take the coefficient in column j to be |g(j)|² times the sign
in position (j,j). This row witnesses cancellation of any negative
coefficient. The inputs need no parity, positivity or shape proofs. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianPositiveRealArithmetic (sign_congr)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalHorner (qmul qmul_canonical subst_qmul)
open GaussianRationalMetric (qnegative qnegative_canonical subst_qnegative)
open GaussianRationalPowerAlgebra (power_one)
open GaussianRationalReciprocal (power powerF power_zero subst_power)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianRealEnergy (norm_positive)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phase (k : PTm n) := power (qnegative qone) (par k)
ipra_subst phase [subst_power,subst_qnegative,subst_qone]

def diagonal (B : PTm 3) (g : PTm 2) :=
  qmul (qmul (point g) g) (phase (inst3 B (var 0) (var 0) (var 1)))

theorem phase_binary (k : PTm n) : Γ ⊢[PRAAx] binary (phase k) := by
  ipra_cases (par_cases k) as [even,odd]
  · exact .orI₁ ((congrAp2 powerF even (.eqRefl _)).eqTrans (power_zero _))
  · exact .orI₂ ((congrAp2 powerF odd (.eqRefl _)).eqTrans (power_one _ (qnegative_canonical _)))

theorem phase_at (B : PTm 3) (i j x : PTm n) :
    inst3 (phase B) i j x = phase (inst3 B i j x) := by
  simp only [inst3,subst_phase]

theorem diagonal_at (B : PTm 3) (g : PTm 2) (j x : PTm n) :
    inst2 (diagonal B g) j x =
      qmul (qmul (point (inst2 g j x)) (inst2 g j x)) (inst3 (phase B) j j x) := by
  rw [phase_at]
  simp only [diagonal,inst2,subst_qmul,subst_point,subst_phase,subst_inst3,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem diagonal_support (B : PTm 3) (g : PTm 2) (N j x : PTm n)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] supported (phase B) N j j x (inst2 (diagonal B g) j x) := by
  unfold supported
  rw [diagonal_at,phase_at]
  have hs := phase_binary (Γ := Γ) (inst3 B j j x)
  unfold binary at hs
  ipra_cases hs as [pos,neg] with [hj]
  · exact .orI₂ (sign_congr (congrFst ((qmul_congr (.eqRefl _) pos).eqTrans
      (qmul_one_right _ (qmul_canonical _ _)))).eqSymm (norm_positive _).andE₂)
  · exact .orI₁ (.andI hj neg)

theorem diagonal_valid (B : PTm 3) (g : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] valid (phase B) (diagonal B g) (var 0) N N x := by
  unfold valid
  ipra_enter [hj]
  refine .andI ?_ (diagonal_support B g _ _ _ hj)
  unfold signs
  ipra_enter [_hi]
  rw [phase_at]
  exact phase_binary _

#print axioms phase_binary
#print axioms phase_at
#print axioms diagonal_at
#print axioms diagonal_support
#print axioms diagonal_valid

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
