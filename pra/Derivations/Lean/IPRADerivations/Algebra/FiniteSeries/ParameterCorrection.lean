import IPRADerivations.Algebra.FiniteSeries.ScaledResidueError
import IPRADerivations.Algebra.FiniteSeries.MonicCancellation
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjectionScale

/-! # Correct a scaled equation while preserving the residue

Suppose X^N = pU and U has inverse V. If t(c X^b A) = tB at
precision q = p^k, with b ≤ N and c p t < q, write the error as
c p H. Adding X^(N−b) V H to A solves the original equation and
preserves every coordinate modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients MonicCoefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (packet_scalar_cancel)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def parameterCorrection (q p F R S N b X V c A B : PTm n) :=
  let C := coeffPower q F R S X b
  let Y := coeffScale q F c (coeffMul q F R S C A)
  coeffAdd q F A (periodScale q F R S N b X V (residueError q F (c*p) B Y))
omit [Coefficients] in
ipra_subst parameterCorrection [subst_coeffPower,subst_coeffScale,subst_coeffMul,subst_coeffAdd,
  subst_periodScale,subst_residueError]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem parameter_correction (p k F R S N b X U V c t A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] le b N)
    (root : let q := pw p k
      Γ ⊢[PRAAx] coeffPower q F R S X N ≐ coeffScale q F p U)
    (inv : let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (hc : Γ ⊢[PRAAx] le one c) (ht : Γ ⊢[PRAAx] le one t)
    (small : Γ ⊢[PRAAx] lt (c*p*t) (pw p k))
    (red : Γ ⊢[PRAAx] coeffScale (pw p k) F one B ≐ B)
    (eq : let q := pw p k
      let C := coeffPower q F R S X b
      Γ ⊢[PRAAx] coeffScale q F t (coeffScale q F c (coeffMul q F R S C A)) ≐ coeffScale q F t B) :
    let q := pw p k
    let C := coeffPower q F R S X b
    let Z := parameterCorrection q p F R S N b X V c A B
    Γ ⊢[PRAAx] coeffScale q F c (coeffMul q F R S C Z) ≐ B ⋏
      coeffScale p F one Z ≐ coeffScale p F one A := by
  intro q C Z
  let Y := coeffScale q F c (coeffMul q F R S C A)
  let H := residueError q F (c*p) B Y
  have pos := le_trans Common.one_le_two hq
  have pp := le_trans Common.one_le_two hp.andE₁
  have fixed : Γ ⊢[PRAAx] coeffScale q F one Y ≐ Y := by
    refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]
  have err := scaled_residue_error p k F (c*p) t B Y hp (Common.one_le_mul _ _ hc pp) ht
    small red fixed eq.eqSymm
  have sol : Γ ⊢[PRAAx] coeffScale q F c (coeffMul q F R S C Z) ≐ B := by
    refine (scalar_right_congr _ _ _ (mul_add_vec _ _ _ _ _ _ _ pos)).eqTrans ?_
    refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ err.eqSymm)
    exact sum_congr _ _ (.eqRefl _) ((scalar_right_congr _ _ _
      (period_scale q F R S p N b X U V H hq hF hR hb root inv).eqSymm).eqTrans
        (scale_mul _ _ _ _ _ pos))
  refine .andI sol ?_
  have both := (scale_mul q F t c (coeffMul q F R S C Z) pos).eqSymm.eqTrans
    ((scalar_right_congr _ _ _ sol).eqTrans (eq.eqSymm.eqTrans (scale_mul _ _ _ _ _ pos)))
  have scaled := replace_parameter_factor q p F N b R S X U V (t*c) Z A hq hF hR hb root inv both
  have bound := lt_congr ((mul_comm _ _).eqTrans (mul_assoc _ _ _).eqSymm) (.eqRefl _) small
  rw [coordinate_scale,coordinate_scale] at scaled ⊢
  exact packet_scalar_cancel p k F F (t*c*p) Z A hp
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ ht hc) pp) bound (le_refl _) scaled

#print axioms subst_parameterCorrection
#print axioms parameter_correction

end LeanProofs.IPRA.Algebra.FiniteSeries
