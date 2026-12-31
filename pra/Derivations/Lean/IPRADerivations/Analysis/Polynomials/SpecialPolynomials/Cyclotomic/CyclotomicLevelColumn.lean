import IPRADerivations.Algebra.QuadraticCoprimeColumn
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSplitAction
import IPRADerivations.DiophantineNumberTheory.QuadraticPowerConductor

/-! # Separating the conductor and the principal level

Take the conductor P itself as the denominator. The cofactor gives
the level condition on the unmodified numerator. Conversely, when
the norm D is coprime to P, the power and different tests at P can
be combined with that single level condition to recover the mixed test. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (principalBit integralBit cancel_principal coprime_column principal_action column_test
    subst_principalBit pairDot_test test_congr liftZ liftQ)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
  (args leftRow rightRow integral_condition principal_power power_conductor return_column
    returnExponent)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns (powerCondition)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cancel P after applying the cofactor. This direction works even at a common prime. -/
theorem different_to_level (f g : ZB) (k T D x : PTm n) (η : QT n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (h : Γ ⊢[PRAAx] le one (differentBit f g k T (succ k*D) x η)) :
    Γ ⊢[PRAAx] le one (principalBit f g (-ZT.ofNat T) (ZT.ofNat one) η D (rank k) x) := by
  have hp := Common.one_le_succ (Γ := Γ) k
  have ht := Common.one_le_mul _ _ hp hd
  unfold LeanProofs.IPRA.Algebra.HermitianForms.norm at hn
  refine (column_test f g _ _ η D _ _ hd).iffMpr ?_
  ipra_enter [hi] with [hp,hd,ht,hn,h] using [differentBit,subst_principalBit,subst_rank,
    differentArgs,ZB.subst_actionArgs,subst_differentMatrix,liftZ,liftQ,
    ZT.subst_add,ZT.subst_mul,ZT.subst_eq,ZT.subst_sub,ZT.subst_neg,ZT.subst_ofNat]
  ipra_scope i sh Δ
  refine cancel_principal _ _ _ _ _ _ hp hd hn ?_
  refine (test_congr _ _ _ _ _ _ ht (recover_pair f g (sh k) (sh x) i hi)).iffMp ?_
  exact pairDot_test _ _ GaussianSignedAction.row _ _ _ _ _ _ (cofactorArgs (sh k) i) ht h

def conductorTests (f g : ZB) (k T l x : PTm n) :=
  powerCondition f g (rank k) T (succ k) l x ⋏
    le one (integralBit (applyDifferent f) (applyDifferent g) (succ k) (rank k) (differentArgs k x))

theorem split_level (f g : ZB) (k T D l x : PTm n) (η : QT n)
    (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd (succ k) D ≐ one)
    (ht : Γ ⊢[PRAAx] dvd (succ k) (pw T l)) :
    Γ ⊢[PRAAx] Fm.iff (le one (splitBit f g k T (succ k*D) x η))
      (conductorTests f g k T l x ⋏
        le one (principalBit f g (-ZT.ofNat T) (ZT.ofNat one) η D (rank k) x)) := by
  have hp := Common.one_le_succ (Γ := Γ) k
  have hK := Common.one_le_mul _ _ hp hd
  have j := coprime_column (applyDifferent f) (applyDifferent g) _ _ η _ _ (rank k)
    (differentArgs k x) hp hd hn hc
  have u := fun i => coprime_column (leftRow f g) (rightRow f g) _ _ η _ _ (rank k)
    (args T i x) hp hd hn hc
  refine (split_iff f g k T _ x η hK).iffTrans (.iffI ?_ ?_)
  · ipra_enter_only [h]
    have a := ((u (returnExponent T (succ k*D))).wk.iffMp h.andE₁).andE₁
    exact .andI (.andI (power_conductor f g _ T _ l _ x hp.wk ht.wk a) (j.wk.iffMp h.andE₂).andE₁)
      (different_to_level f g k T D x η hd.wk hn.wk h.andE₂)
  · ipra_enter_only [h]
    refine .andI (return_column f g _ _ _ _ l η hK.wk ((u l).wk.iffMpr (.andI ?_ ?_)))
      (j.wk.iffMpr (.andI h.andE₁.andE₂ ?_))
    · exact (integral_condition f g _ T _ l x hp.wk).iffMpr h.andE₁.andE₁
    · exact principal_power f g _ T _ l x η hd.wk h.andE₂
    · exact principal_action GaussianSignedAction.row f g _ _ η _ _ _ (differentMatrix k) _ hd.wk h.andE₂

#print axioms different_to_level
#print axioms split_level

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
