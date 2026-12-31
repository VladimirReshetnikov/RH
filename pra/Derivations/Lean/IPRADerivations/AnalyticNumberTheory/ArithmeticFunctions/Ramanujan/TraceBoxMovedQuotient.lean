import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFrameDenominator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPrimeReindex

/-! # Denominators and the mean after a change of frame

The input is a rational matrix with numerator v in a chosen
coordinate and denominator P d. The factor C clears the forward
action and E clears an inverse row. On support the local product
has a common quotient, and d divides E v whenever the inverse row
recovers C E v at the required precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal
  (norm_square scale recovered integral_of_scale fraction_quotient)
open ModularArithmetic.PrimePowerCRT (patchMatrix)
open Totient (phi)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Further integral matrices on the two sides preserve the recovered level. -/
theorem moved_transport (A X B F G : QBody) (U V T P H D l x i j y z : PTm n) (η : QT n)
    (hp : Γ ⊢[PRAAx] le one P) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hc : Γ ⊢[PRAAx] gcd P D ≐ one) (ht : Γ ⊢[PRAAx] dvd P (pw T l))
    (h : Γ ⊢[PRAAx] movedSupport A X B U V T P (P*(H*D)) x η) :
    let f := QBody.slots A X B
    let Y : QBody := ⟨reindex (patchMatrix f.re),reindex (patchMatrix f.im)⟩
    let w := reindexArgs (phi P) V (pairT (P*(H*D)) (QBody.slotArgs T U V (phi P) x))
    let u := QBody.twoSided F Y G (-ZT.ofNat T) (ZT.ofNat one) (U*phi P) V i j y w z
    Γ ⊢[PRAAx] recovered (-ZT.ofNat T) (ZT.ofNat one) η u H D := by
  intro f Y w u
  have pos := Common.one_le_mul H D hh hd
  have t := moved_rows A X B U V T P D l _ x η hp (Common.one_le_mul _ _ hp pos) hn hc ht h
  have v := principal_reindex _ _ U V T P H D _ η hp hh hd t
  have r := QBody.two_sided_test F Y G _ _ η _ _ _ i j y w z pos v
  have e := fraction_quotient _ _ η u D H hd hh hn r
  exact .andI (integral_of_scale _ _ _ hh e) e

def movedLaw (A X B : QBody) (r s : ZB) (U V T P C d E M x y t i j k p : PTm n) (π v : QT n) :=
  let D := M*M
  let K := P*(C*d*D)
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  movedEstimate A X B U V T P (C*d) M x t π ⋏
    (movedSupport A X B U V T P K x η ⟶
      ((lt i U ⋏ lt j V ⋏ lt k (phi P) ⋏ prime p ⋏ lt p (succ K)) ⟶
        movedRecovery A X B U V T P (C*d) D x i j k p η) ⋏
      (inverseRow A X B r s U V T P C d E D x y v ⟶
        recovered (-ZT.ofNat T) (ZT.ofNat one) η (scale (ZT.ofNat E) v) d D))

theorem moved_law (A X B : QBody) (r s : ZB) (U V T P C d E M l x y t i j k p : PTm n)
    (π v : QT n) (hf : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d)
    (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] movedLaw A X B r s U V T P C d E M x y t i j k p π v := by
  have hh := Common.one_le_mul C d hf hd
  have hm := Common.one_le_mul _ _ data.positive data.positive
  have hn := norm_square _ _ _ _ data.norm_eq
  let η := QT.mul (-ZT.ofNat T) (ZT.ofNat one) π π
  refine .andI (moved_estimate A X B U V T P _ M l x t π hh data) (.impI (.andI ?_ ?_))
  · ipra_enter_only [b]
    ipra_rcases b as ⟨hi,hj,hk,hr,hp⟩
    exact moved_quotient A X B U V T P _ _ l x i j k p η data.conductor.wk2 hh.wk2 hm.wk2
      hn.wk2 data.coprime.wk2 data.annihilator.wk2 hi hj hk hr hp Prf.hyp1
  · exact .impI (moved_denominator A X B r s U V T P C d E _ l x y η v data.conductor.wk2
      hf.wk2 hd.wk2 hm.wk2 hn.wk2 data.coprime.wk2 data.annihilator.wk2 Prf.hyp1 Prf.hyp0)

#print axioms moved_transport
#print axioms moved_law

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
