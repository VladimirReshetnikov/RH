import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicFrameTests
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxCyclotomicFrame

/-! # Local polynomial inverses for the trace filter

The two products of cleared frames are tested on constant
vectors at each prime power. The same pair of identities works
for every input coordinate and every input column. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ liftQ)
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameTests subst_frameTests flat_inverse operator operatorArgs frameArgs)
open LeanProofs.IPRA.QBody (localRow localArgs slotArgs)
open ModularArithmetic.PrimePowerCRT (basisParts primePart subst_primePart part_positive)
open Primes (prime)
open Fermat (subst_prime)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameParts (R A B D : QBody) (e f : ZT n) (T P U V x K : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift K)) ⟶ prime (var 0) ⟶
    frameTests R A B D (liftZ e) (liftZ f) (Syn.shift T) (Syn.shift P) (Syn.shift U)
      (Syn.shift V) (Syn.shift x) (primePart (var 0) (Syn.shift K)) (var 0))

theorem polynomial_basis (R A B D : QBody) (e f : ZT n) (T P U V x K C E t : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (ht : Γ ⊢[PRAAx] lt t (U*V*phi P))
    (he : Γ ⊢[PRAAx] ZT.eq (e*f) (ZT.ofNat C * ZT.ofNat E))
    (g : Γ ⊢[PRAAx] frameParts R A B D e f T P U V x K) :
    let z := operatorArgs T P U V x
    Γ ⊢[PRAAx] inverseBasis (localRow (operator R D)) (operator A B)
      (U*V) (U*V*phi P) T P K C E t (localArgs t z) z := by
  intro z
  unfold inverseBasis basisParts
  ipra_enter [_hb,hr] with [hp,ht,he] using [z,operatorArgs,frameArgs,slotArgs,localArgs,
    subst_pairT,phi,liftZ,ZT.subst_eq,ZT.subst_neg,ZT.subst_ofNat,ZT.subst_mul]
  ipra_scope p sh Δ
  exact flat_inverse R A B D (liftZ e) (liftZ f) _ (sh T) (sh P) (sh U) (sh V) (sh x)
    _ p (sh t) hp (part_positive _ _ hr) ht he (.impE g.allImpOpen.wk hr)

ipra_subst frameParts [subst_frameTests,subst_primePart,subst_prime,liftZ,ZT.subst_up_shift]

theorem LevelData.shift {T P M l : PTm n} {π : QT n} (data : LevelData Γ T P M l π) :
    LevelData (Γ.map Fm.shift) (Syn.shift T) (Syn.shift P) (Syn.shift M) (Syn.shift l) (liftQ π) := by
  obtain ⟨hp,hm,hn,⟨A,B,hb⟩,⟨e,h,hd⟩,hc,ht⟩ := data
  refine ⟨Order.shift_one_le hp,Order.shift_one_le hm,?_,⟨liftZ A,liftZ B,?_⟩,
    ⟨liftZ e,liftZ h,?_⟩,?_,?_⟩
  · simpa [Fm.shift,Syn.shift,liftQ,liftZ,LeanProofs.IPRA.Algebra.HermitianForms.norm] using hn.shift
  · simpa [Fm.shift,liftQ,liftZ] using hb.shift
  · simpa [Fm.shift,Syn.shift,liftZ,LeanProofs.IPRA.Algebra.QuadraticPrimitive.inverse,
      LeanProofs.IPRA.Algebra.QuadraticPrimitive.disc,LeanProofs.IPRA.Algebra.TraceForm.disc]
      using hd.shift
  · simpa [Syn.shift] using Gcd.shift_coprime hc
  · simpa [Fm.shift,Syn.shift,dvd,rem,pw] using ht.shift

def allBounds (A B W : QBody) (T P U V C d E M x r y : PTm n) (π : QT n) :=
  let z := operatorArgs T P U V x
  Fm.all (lt (var 0) (Syn.shift (U*V*phi P)) ⟶
    inputBound (operator A B) W (Syn.shift (U*V)) (Syn.shift (U*V*phi P)) (Syn.shift T)
      (Syn.shift P) (Syn.shift C) (Syn.shift d) (Syn.shift E) (Syn.shift M) (Syn.shift r)
      (var 0) (Syn.shift z) (Syn.shift y) (liftQ π))

theorem polynomial_bounds (R A B D W : QBody) (e f : ZT n) (T P U V C d E M l x r y : PTm n)
    (π : QT n) (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d)
    (data : LevelData Γ T P M l π)
    (he : Γ ⊢[PRAAx] ZT.eq (e*f) (ZT.ofNat C * ZT.ofNat E))
    (g : Γ ⊢[PRAAx] frameParts R A B D e f T P U V x (P*(C*d*(M*M)))) :
    Γ ⊢[PRAAx] allBounds A B W T P U V C d E M x r y π := by
  unfold allBounds
  ipra_enter [ht] with [hc,hd,he,g] using [operatorArgs,frameArgs,slotArgs,subst_pairT,phi,
    subst_frameParts,ZT.subst_eq,ZT.subst_ofNat,ZT.subst_mul]
  ipra_scope t sh Δ
  have data' : LevelData Δ (sh T) (sh P) (sh M) (sh l) (liftQ π) := data.shift.wk
  have u := polynomial_basis R A B D (liftZ e) (liftZ f) (sh T) (sh P) (sh U) (sh V) (sh x)
    _ (sh C) (sh E) t data'.conductor ht he g
  refine .impI ?_
  exact linear_denominator (localRow (operator R D)) (operator A B) W _ _ _ _ _ _ _ _ (sh l)
    (sh r) t _ _ (sh y) (liftQ π) hc.wk hd.wk ht.wk data'.wk Prf.hyp0 u.wk

def polynomialLaw (R A B D W : QBody) (e f : ZT n) (T P U V C d E M x r y b : PTm n) (π : QT n) :=
  linearEstimate (operator A B) W (U*V) (U*V*phi P) T P (C*d) M r (operatorArgs T P U V x) y b π ⋏
    (ZT.eq (e*f) (ZT.ofNat C * ZT.ofNat E) ⟶
      frameParts R A B D e f T P U V x (P*(C*d*(M*M))) ⟶
      allBounds A B W T P U V C d E M x r y π)

theorem polynomial_law (R A B D W : QBody) (e f : ZT n) (T P U V C d E M l x r y b : PTm n)
    (π : QT n) (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one d)
    (data : LevelData Γ T P M l π) :
    Γ ⊢[PRAAx] polynomialLaw R A B D W e f T P U V C d E M x r y b π := by
  refine .andI (linear_estimate _ _ _ _ _ _ _ _ l _ _ _ _ _ (Common.one_le_mul _ _ hc hd) data) ?_
  ipra_enter_only [he,g]
  exact polynomial_bounds R A B D W e f T P U V C d E M l x r y π hc.wk2 hd.wk2 data.wk.wk he g

#print axioms polynomial_basis
#print axioms LevelData.shift
#print axioms polynomial_bounds
#print axioms polynomial_law

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
