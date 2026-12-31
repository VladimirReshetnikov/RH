import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicGramFrame
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPolynomialFrames

/-! # Trace support for a pair of cleared Hermitian frames

The point matrices have separate clearing factors L and H.
A signed Gram identity for each gives the same joint denominator
L H for the change of frame and its inverse. No reverse matrices
or inverse scales need to be supplied to the trace estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameArgs gramTests gram_frames operator operatorArgs targetField sourceField reverseFrame)
open LeanProofs.IPRA.QBody (signs subst_signs)
open ModularArithmetic.PrimePowerCRT (primePart part_positive)
open Primes (prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramParts (σ τ : ZB) (X Y : QBody) (T P U V L H x K : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    gramTests σ τ X Y (Syn.shift T) (Syn.shift P) (Syn.shift U) (Syn.shift V) (Syn.shift L)
      (Syn.shift H) (Syn.shift x) (primePart (var 0) (Syn.shift K)) (var 0))

theorem gram_parts (σ τ : ZB) (X Y : QBody) (T P U V L H x K : PTm n)
    (hs : Γ ⊢[PRAAx] signs σ U (frameArgs P U V x)) (ht : Γ ⊢[PRAAx] signs τ V (frameArgs P U V x))
    (g : Γ ⊢[PRAAx] gramParts σ τ X Y T P U V L H x K) :
    Γ ⊢[PRAAx] frameParts X (reverseFrame σ X targetField) Y (reverseFrame τ Y sourceField)
      (ZT.ofNat L * ZT.ofNat L) (ZT.ofNat H * ZT.ofNat H) T P U V (frameArgs P U V x) K := by
  unfold frameParts
  ipra_enter [_hb,hr] with [hs,ht] using [subst_signs,frameArgs,subst_pairT,liftZ,
    ZT.subst_mul,ZT.subst_ofNat]
  ipra_scope p sh Δ
  exact gram_frames σ τ X Y (sh T) (sh P) (sh U) (sh V) (sh L) (sh H) (sh x) _ p
    (part_positive p (sh K) hr) hs ht (.impE g.allImpOpen.wk hr)

theorem joint_scale (L H : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((ZT.ofNat L * ZT.ofNat L) * (ZT.ofNat H * ZT.ofNat H))
      (ZT.ofNat (L*H) * ZT.ofNat (L*H)) := by
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

def gramLaw (σ τ : ZB) (X Y W : QBody) (T P U V L H d M x r y b : PTm n) (π : QT n) :=
  let A := reverseFrame σ X targetField
  let z := frameArgs P U V x
  let C := L*H
  linearEstimate (operator A Y) W (U*V) (U*V*phi P) T P (C*d) M r (operatorArgs T P U V z) y b π ⋏
    (gramParts σ τ X Y T P U V L H x (P*(C*d*(M*M))) ⟶
      allBounds A Y W T P U V C d C M z r y π)

theorem gram_law (σ τ : ZB) (X Y W : QBody) (T P U V L H d M l x r y b : PTm n) (π : QT n)
    (hl : Γ ⊢[PRAAx] le one L) (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d)
    (hs : Γ ⊢[PRAAx] signs σ U (frameArgs P U V x)) (ht : Γ ⊢[PRAAx] signs τ V (frameArgs P U V x))
    (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] gramLaw σ τ X Y W T P U V L H d M x r y b π := by
  have a := polynomial_law X (reverseFrame σ X targetField) Y (reverseFrame τ Y sourceField)
    W (ZT.ofNat L * ZT.ofNat L) (ZT.ofNat H * ZT.ofNat H) T P U V (L*H) d (L*H) M l
    (frameArgs P U V x) r y b π (Common.one_le_mul _ _ hl hh) hd data
  have h := Prf.impE a.andE₂ (joint_scale _ _)
  exact .andI a.andE₁ (.impI (.impE h.wk
    (gram_parts σ τ X Y T P U V L H x _ hs.wk ht.wk Prf.hyp0)))

#print axioms gram_parts
#print axioms joint_scale
#print axioms gram_law

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
