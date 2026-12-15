import IPRADerivations.Algebra.FiniteSeries.MatrixPrograms
import IPRADerivations.Algebra.FiniteSeries.WordOrders

/-! # Taylor programs on matrix rows preserve the two initial zero blocks -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def matrixTaylorBody (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let e := sndT (sndT (var 1))
  let B := networkForm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT e) (var 0)
  taylorAt f (fstT a) (sndT a) (fstT b) (sndT b)
    (wordLength (fstT c) (sndT c)) (succ (fstT c)) B (sndT e)

theorem matrix_taylor_body_at (f : PTm 2) (q F R S d L P x h : PTm n) :
    Γ ⊢[PRAAx] inst2 (matrixTaylorBody f) h (tripleData q F R S d L P x) ≐
      taylorAt f q F R S (wordLength d L) (succ d) (networkForm q F R S d L P h) x := by
  ipra_eval [matrixTaylorBody,tripleData,subst_taylorAt,subst_wordLength,subst_networkForm]

theorem matrix_taylor_orders (f : PTm 2) (q F R S d L M x H : PTm n)
    (low : Γ ⊢[PRAAx] correctionOrder f q F x) :
    Γ ⊢[PRAAx] wordOrders (matrixTaylorBody f) q F d L (wordBlock d L * two) H
      (tripleData q F R S d L M x) := by
  unfold wordOrders
  ipra_enter [_hi] with [low] using [subst_wordLength,subst_wordBlock,subst_tripleData,subst_correctionOrder]
  ipra_rw [matrix_taylor_body_at] using [subst_jetSupport,subst_jetVanish]
  exact matrix_correction_order _ _ _ _ _ _ _ _ _ _ low

#print axioms matrix_taylor_body_at
#print axioms matrix_taylor_orders

end LeanProofs.IPRA.Algebra.FiniteSeries
