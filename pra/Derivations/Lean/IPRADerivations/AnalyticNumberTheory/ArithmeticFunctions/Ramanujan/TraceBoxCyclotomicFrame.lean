import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrame
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxBasisEstimate

/-! # A character mean computed from cyclotomic coefficient arrays

The basis matrices are computed from P, U and V. The local frames
supply only their cleared polynomial entries. The common quotient
on support now applies to the direct three-matrix product. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (norm_square scale)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (target basisInput source frameArgs operator operatorArgs outputArgs direct evaluation evaluate)
open ModularArithmetic.PrimePowerCRT (primePart part_positive)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def directRecovery (A B W : QBody) (T P U V H D x r y p i j k : PTm n) (η : QT n) :=
  let f := QBody.blocks (operator A B) W
  let w := patchQuotient f.re f.im T P H D (outputArgs T P U V x r y) (i*V+j) k η
  QBody.congr (direct A B W T P U V x r y p i j k)
    (scale (ZT.ofNat H) (QT.mul (-ZT.ofNat T) (ZT.ofNat one) η w)) (primePart p (P*(H*D)))

theorem direct_quotient (A B W : QBody) (T P U V H M l x r y p i j k : PTm n) (π : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (data : LevelData Γ T P M l π)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j V) (hk : Γ ⊢[PRAAx] lt k (phi P))
    (hr : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] lt p (succ (P*(H*(M*M)))))
    (h : Γ ⊢[PRAAx] linearSupport (operator A B) W (U*V) (U*V*phi P) T P
      (P*(H*(M*M))) r (operatorArgs T P U V x) y (QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π)) :
    Γ ⊢[PRAAx] directRecovery A B W T P U V H (M*M) x r y p i j k
      (QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π) := by
  let K := P*(H*(M*M))
  let f := QBody.blocks (operator A B) W
  let z := outputArgs T P U V x r y
  have d := Common.one_le_mul _ _ data.positive data.positive
  have hn := norm_square _ _ _ _ data.norm_eq
  have g := (entry_support f.re f.im (U*V) T P (M*M) l K z _ data.conductor
    (data.modulus_positive hh) hn data.coprime data.annihilator).iffMpr h
  have v := local_quotient f.re f.im (U*V) T P H (M*M) z (i*V+j) k p _
    data.conductor hh d hn (Order.mul_add_lt_mul hi hj) hk hr hb g
  have e := evaluate A B W T P U V x r y p i j k data.conductor hj hk
  exact QBody.congr_trans (QBody.congr_symm (QBody.congr_of_eq (part_positive p K hr) e)) v

def cyclotomicLaw (R A B W : QBody) (T P U V C d E M x r y t z b p i j k : PTm n) (π : QT n) :=
  let K := P*(C*d*(M*M))
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  basisLaw R (target A) basisInput (source B) W U V (U*V*phi P) T P C d E M r t
    (frameArgs P U V x) z y b π ⋏
    ((lt i U ⋏ lt j V ⋏ lt k (phi P)) ⟶ evaluation A B W T P U V x r y p i j k ⋏
      ((prime p ⋏ lt p (succ K)) ⟶
        linearSupport (operator A B) W (U*V) (U*V*phi P) T P K r (operatorArgs T P U V x) y η ⟶
        directRecovery A B W T P U V (C*d) (M*M) x r y p i j k η))

theorem cyclotomic_law (R A B W : QBody) (T P U V C d E M l x r y t z b p i j k : PTm n)
    (π : QT n) (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d)
    (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] cyclotomicLaw R A B W T P U V C d E M x r y t z b p i j k π := by
  have h := basis_law R (target A) basisInput (source B) W U V (U*V*phi P) T P C d E M l
    r t (frameArgs P U V x) z y b π hc hd data
  refine .andI h ?_
  ipra_enter_only [indices]
  ipra_rcases indices as ⟨hi,hj,hk⟩
  refine .andI (evaluate A B W T P U V x r y p i j k data.conductor.wk hj hk) ?_
  ipra_enter_only [bounds,supp]
  exact direct_quotient A B W T P U V (C*d) M l x r y p i j k π
    (Common.one_le_mul _ _ hc hd).wk.wk.wk data.wk.wk.wk hi.wk2 hj.wk2 hk.wk2 bounds.andE₁ bounds.andE₂ supp

#print axioms direct_quotient
#print axioms cyclotomic_law

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
