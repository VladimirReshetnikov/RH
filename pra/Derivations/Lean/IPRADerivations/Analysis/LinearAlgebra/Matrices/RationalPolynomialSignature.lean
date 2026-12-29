import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerMonomial
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralComposition

/-! # Power trace signatures after polynomial evaluation

To compare the first r power traces of P(A) and P(B), it suffices
to match a longer initial segment of the traces of A and B. The
same conclusion holds if the two outputs are given only modulo
the prime power. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 24700

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power_integral)
open RationalMatrixAlgebra
open RationalMatrixValuation (traceSignature subst_traceSignature traceSignature_ext
  traceSignature_eq_of_modAt traceDigit subst_traceDigit traceResidue_eq_of_modAt eqAt modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p k A B U V m d y i r N : PTm n}

theorem polynomial_traceDigit (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (eq : Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B)
    (hm : Γ ⊢[PRAAx] le m (succ N)) (hd : Γ ⊢[PRAAx] le (nestingBound (succ i) d) N) :
    Γ ⊢[PRAAx] traceDigit p k m (scalarHorner F A m d y (succ d)) i ≐
      traceDigit p k m (scalarHorner F B m d y (succ d)) i := by
  have c := composition_integral N hp (monomial_integral (succ i) hp) hf
  have read {X : PTm n} (ix : Γ ⊢[PRAAx] integralRect p X m m) :=
    traceResidue_eq_of_modAt (k := k) hp (scalarHorner_integral _ (succ N) hp ix c)
      (power_integral _ _ _ (succ i) hp (scalarHorner_integral _ (succ d) hp ix hf))
      (eqAt hp (matEq_trans (scalarHorner_composition monomial F X zero y hm hd)
        (scalarHorner_monomial (scalarHorner F X m d y (succ d)) m (succ i))))
  exact ipra_chain [← read ia,scalarHorner_traceResidue hp ia ib c eq (le_refl N),read ib]

theorem polynomial_signature (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (eq : Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B)
    (hm : Γ ⊢[PRAAx] le m (succ N)) (hd : Γ ⊢[PRAAx] le (nestingBound r d) N) :
    Γ ⊢[PRAAx] traceSignature p k m r (scalarHorner F A m d y (succ d)) ≐
      traceSignature p k m r (scalarHorner F B m d y (succ d)) := by
  refine traceSignature_ext ?_
  ipra_enter [hi] with [hp,ia,ib,hf,eq,hm,hd] using [subst_prime,subst_integralRect,
    subst_coefficientsIntegral,subst_traceSignature,subst_nestingBound,subst_traceDigit,subst_scalarHorner]
  exact polynomial_traceDigit hp ia ib hf eq hm
    (le_trans (mul_le_mul_right _ (Order.succ_le_succ hi)) hd)

theorem polynomial_signature_at (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (iu : Γ ⊢[PRAAx] integralRect p U m m) (iv : Γ ⊢[PRAAx] integralRect p V m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (eq : Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B)
    (hm : Γ ⊢[PRAAx] le m (succ N)) (hd : Γ ⊢[PRAAx] le (nestingBound r d) N)
    (ha : Γ ⊢[PRAAx] modAt p k (scalarHorner F A m d y (succ d)) U m m)
    (hb : Γ ⊢[PRAAx] modAt p k (scalarHorner F B m d y (succ d)) V m m) :
    Γ ⊢[PRAAx] traceSignature p k m r U ≐ traceSignature p k m r V :=
  ipra_chain [← traceSignature_eq_of_modAt r hp (scalarHorner_integral _ _ hp ia hf) iu ha,
    polynomial_signature hp ia ib hf eq hm hd,
    traceSignature_eq_of_modAt r hp (scalarHorner_integral _ _ hp ib hf) iv hb]

#print axioms polynomial_traceDigit
#print axioms polynomial_signature
#print axioms polynomial_signature_at

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
