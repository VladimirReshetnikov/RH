import IPRADerivations.Algebra.QuadraticFrameColumns
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFrameBasis

/-! # The character mean and input bound for a linear change of frame

Evaluating the two-sided transformation on basis matrices gives a
single operator. Only the inverse test depends on the chosen input
coordinate. For a scaled diagonal operator the test is discharged
for every coordinate and every denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale recovered)
open LeanProofs.IPRA.QBody
  (frameColumns slotArgs uniformRow localDiagonal localSelector selectorArgs uniform_scaled)
open ModularArithmetic.PrimePowerCRT (uniform_parts)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputBound (F V : QBody) (L N T P C d E M j t z w : PTm n) (π : QT n) :=
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  linearSupport F V L N T P (P*(C*d*(M*M))) j z w η ⟶
    recovered (-ZT.ofNat T) (ZT.ofNat one) η (scale (ZT.ofNat E) (V.cell t j w)) d (M*M)

theorem uniform_bound (R F V : QBody) (L N T P C d E M l j t y z w : PTm n) (π : QT n)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] lt t N) (data : LevelData Γ T P M l π)
    (h : Γ ⊢[PRAAx] uniformRow R F (-ZT.ofNat T) (ZT.ofNat one) (ZT.ofNat C * ZT.ofNat E)
      (L*phi P) N t y z) :
    Γ ⊢[PRAAx] inputBound F V L N T P C d E M j t z w π :=
  .impI (linear_denominator R F V L N T P C d E M l j t y z w π hc.wk hd.wk ht.wk data.wk
    Prf.hyp0 (uniform_parts R F _ _ _ _ _ _ _ _ _ h.wk))

def diagonalLaw (V : QBody) (L T P C d M j t w r : PTm n) (π : QT n) :=
  let z := pairT (ZT.ofNat C).pos (ZT.ofNat C).neg
  linearEstimate localDiagonal V L (L*phi P) T P (C*d) M j z w r π ⋏
    (lt t (L*phi P) ⟶ inputBound localDiagonal V L (L*phi P) T P C d one M j t z w π)

theorem diagonal_law (V : QBody) (L T P C d M l j t w r : PTm n) (π : QT n)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] diagonalLaw V L T P C d M j t w r π := by
  let z := pairT (ZT.ofNat C).pos (ZT.ofNat C).neg
  refine .andI (linear_estimate _ _ _ _ _ _ _ _ l _ _ _ _ _ (Common.one_le_mul _ _ hc hd) data)
    (.impI (uniform_bound localSelector localDiagonal V L (L*phi P) T P C d one M l j t
      (selectorArgs (ZT.ofNat one) t) z w π hc.wk hd.wk Prf.hyp0 data.wk ?_))
  exact uniform_scaled _ _ (ZT.ofNat C) (ZT.ofNat one) _ _ Prf.hyp0

def basisLaw (R A X B W : QBody) (U V N T P C d E M j t x y w r : PTm n) (π : QT n) :=
  let F := frameColumns A X B
  let z := slotArgs T U V (phi P) x
  linearEstimate F W (U*V) N T P (C*d) M j z w r π ⋏
    (lt t N ⟶ inverseBasis R F (U*V) N T P (P*(C*d*(M*M))) C E t y z ⟶
      inputBound F W (U*V) N T P C d E M j t z w π)

theorem basis_law (R A X B W : QBody) (U V N T P C d E M l j t x y w r : PTm n) (π : QT n)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d) (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] basisLaw R A X B W U V N T P C d E M j t x y w r π := by
  let F := frameColumns A X B
  let z := slotArgs T U V (phi P) x
  refine .andI (linear_estimate F W _ _ _ _ _ _ l j z w r π (Common.one_le_mul _ _ hc hd) data) ?_
  ipra_enter_only [ht,hg,h]
  exact linear_denominator R F W (U*V) N T P C d E M l j t y z w π hc.wk.wk.wk hd.wk.wk.wk ht
    data.wk.wk.wk h hg

#print axioms uniform_bound
#print axioms diagonal_law
#print axioms basis_law

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
