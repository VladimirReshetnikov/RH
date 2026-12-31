import IPRADerivations.Algebra.QuadraticTensorEvaluation
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInversePower
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSixthRoot

/-! # Norms of two-term cyclotomic polynomials

Expand (A + B Z^a)(Ā + B̄ Z^(P−a)) using the four reduced powers.
If P = 6a, the norm test in the two-generator order gives the full
coefficient vector of this product modulo K. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticTensorNorm (expansion normValue read_norm)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.QBody (selector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normCoefficient (T P a i : PTm n) (A B : QT n) :=
  expansion T A B (coefficient P i zero) (coefficient P i a)
    (coefficient P i (monus P a)) (coefficient P i (monus P a+a))

theorem sixth_norm (T K P a i : PTm n) (A B : QT n) (e : ZT n)
    (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] P ≐ num 6*a)
    (ha : Γ ⊢[PRAAx] lt a (phi P)) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (g : Γ ⊢[PRAAx] normValue T K A B e) :
    Γ ⊢[PRAAx] QBody.congr (normCoefficient T P a i A B) (selector e zero i) K := by
  have u := coefficient_delta P i zero hp hi (le_trans (Common.one_le_succ i) hi)
  have v := ZT.eq_trans (inverse_power P i a hp hi ha) (ZT.eq_symm u)
  refine QBody.congr_trans (read_norm T K A B _ _ _ _ e hk (sixth_root hp h hi).andE₂ v g)
    (QBody.congr_of_eq hk (.andI ?_ (ZT.eq_refl _)))
  ipra_zlc [QT.ofInt,selector] ZT.toZ Γ e * u

#print axioms sixth_norm

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix
