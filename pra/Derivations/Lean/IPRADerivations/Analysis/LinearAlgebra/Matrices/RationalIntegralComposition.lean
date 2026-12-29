import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerComposition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralCompanion

/-! # Integral coefficients and finite precision for polynomial composition

The coefficients are entries of an integral matrix, obtained by
evaluating the two polynomials on a shift. When the inner evaluation
is known only at finite precision, the same precision suffices for
the composed polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1130000
set_option maxRecDepth 22200

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt transAt eqAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {p A B m D d e y z k : PTm n}

theorem integral_last_row (h : Γ ⊢[PRAAx] integralRect p A (succ D) (succ D)) :
    Γ ⊢[PRAAx] coefficientsIntegral companionCoefficients p D (pairT A (succ D)) := by
  unfold coefficientsIntegral
  ipra_enter [hi] with [h] using [subst_integralRect,subst_integral,subst_inst2,subst_pairT]
  ipra_scope i _ Δ shifting [D,A]
  have ex := (companionCoefficients_at A' (succ D') i (Γ := Δ)).eqTrans
    (cell_congr (.eqRefl _) (pred_succ D') (.eqRefl _))
  exact integral_congr (.eqRefl _) ex.eqSymm (integralRect_at h (le_refl _) hi)

theorem composition_integral (D : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (hg : Γ ⊢[PRAAx] coefficientsIntegral G p e z) :
    Γ ⊢[PRAAx] coefficientsIntegral companionCoefficients p D (compositionData F G D d y e z) :=
  integral_last_row (scalarHorner_integral F (succ d) hp
    (scalarHorner_integral G (succ e) hp (shift_integral (succ D) hp) hg) hf)

theorem composition_modAt (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le m (succ D)) (hd : Γ ⊢[PRAAx] le (nestingBound d e) D)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (hg : Γ ⊢[PRAAx] coefficientsIntegral G p e z)
    (eq : Γ ⊢[PRAAx] modAt p k (scalarHorner G A m e z (succ e)) B m m) :
    Γ ⊢[PRAAx] modAt p k (scalarHorner companionCoefficients A m D
      (compositionData F G D d y e z) (succ D)) (scalarHorner F B m d y (succ d)) m m :=
  transAt hp (eqAt hp (scalarHorner_composition F G A y z hm hd))
    (scalarHorner_modAt F hp (scalarHorner_integral G (succ e) hp ha hg) hb hf (le_refl _) eq)

#print axioms integral_last_row
#print axioms composition_integral
#print axioms composition_modAt

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
