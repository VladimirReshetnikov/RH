import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFormalShift
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSignedEntry
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicUnitShift
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDifferentColumn

/-! # The formal derivative in the trace lattice

Use Φ′ itself as the local multiplier. The existing trace test
uses X Φ′. The shift by X and its inverse by X^(P−1) have
integral matrices, so the two divisibility tests agree modulo
every positive D, even when P and D have common factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable
  (cyclotomicRow subst_cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows (differentRows)
open GaussianMonicTrace
  (formalRows subst_formalRows formal_integer formal_shift formal_shape undo_shift move_right)
open GaussianSignedAction (integers)
open RationalMonicAction (action subst_action action_integers signed_product_criterion shift_zero)
open RationalSignedPowerBasis (polynomial)
open LeanProofs.IPRA.ZB (testDiv actionArgs subst_actionArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def formalMatrix (P : PTm n) :=
  let F := cyclotomicRow P
  action F (formalRows F (phi P)) (phi P)

def formalArgs (P x : PTm n) := actionArgs (phi P) (formalMatrix P) x

ipra_subst formalMatrix [subst_action,subst_formalRows,subst_cyclotomicRow,phi]
ipra_subst formalArgs [subst_actionArgs,subst_formalMatrix,phi]

theorem formal_integers (P : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] integers (formalMatrix P) (phi P) :=
  action_integers _ _ _ (integral_basis P hp)
    (formal_integer _ _ (basis P hp).andE₂.andE₂ (integral_basis P hp))

theorem formal_column (f : ZB) (P x D : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (applyDifferent f) (phi P) (formalArgs P x) D))
      (dividesProduct f P x D) := by
  ipra_rw [Common.pos_of_one_le hp] using
    [Fm.iff,ZB.subst_testDiv,subst_formalArgs,subst_dividesProduct,phi]
  let k := pred P
  let N := succ k
  let m := phi N
  let F := cyclotomicRow N
  let G := polynomial f m x
  let H := formalRows F m
  let J := differentRows F m
  have hn := Common.one_le_succ (Γ := Γ) k
  have b := basis N hn
  have hm := b.andE₁
  have len := b.andE₂.andE₁
  have hF := b.andE₂.andE₂
  have iF := integral_basis N hn
  have step := formal_shift F m hm len hF
  have back := undo_shift F H J m k hm hF (formal_shape _ _) (period_divides k) step
  refine (signed_product_criterion f F H m x D hd hm len hF (formal_integers N hn)).iffTrans
    (.iffI (.impI ?_) (.impI ?_))
  · exact shift_zero F _ _ m one D hd.wk iF.wk
      (move_right F H J G m _ hm len hF step).wk Prf.hyp0
  · exact shift_zero F _ _ m k D hd.wk iF.wk
      (move_right F J H G m _ hm len hF back).wk Prf.hyp0

#print axioms formal_integers
#print axioms formal_column

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
