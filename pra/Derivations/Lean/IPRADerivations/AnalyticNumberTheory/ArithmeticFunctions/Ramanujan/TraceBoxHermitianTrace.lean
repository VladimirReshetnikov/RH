import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPhase
import IPRADerivations.DiophantineNumberTheory.QuadraticHermitianTrace

/-! # Reading the signed bit directly from a Hermitian trace

Use the original coordinates of a pair of points. Sum the traces
against the signs before dividing out the discriminant and the
square of the conductor. The resulting digit agrees with the
binary character on the support of the trace box. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (pairDot)
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (trace)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
  (generator radical hermitian weightedTrace hermitian_trace)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder exact_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotTrace (f g : ZB) (N P T x y j : PTm n) :=
  weightedTrace T (hermitian traceKernel f g N P T (pairT j x) (pairT j y))

ipra_subst slotTrace [weightedTrace,trace,hermitian,generator,radical,QT.mul,QT.conj,QT.add,
  pairDot,ZB.subst_dot,ZB.subst_actionArgs,subst_pairT,ZT.subst_natLit,ZT.subst_ofNat,
  ZT.subst_add,ZT.subst_neg,ZT.subst_mul,two]

def traceColumn (f g : ZB) : ZB :=
  ZB.bundle (k := 4) (slotTrace f g (var 1) (var 2) (var 3) (var 4) (var 5) (var 0))

theorem trace_column_at (f g : ZB) (N P T x y j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((traceColumn f g).val j (exponentArgs N P T x y))
      (slotTrace f g N P T x y j) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (slotTrace f g (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)) j ![N,P,T,x,y]
  rw [subst_slotTrace] at h
  exact h

private theorem slot_multiple (f g : ZB) (N P T d x y j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one)
    (h : Γ ⊢[PRAAx] ZT.eq (slotNumerator f g N P T x y j)
      (ZT.ofNat (P*P) * (exponents f g).val j (exponentArgs N P T x y))) :
    Γ ⊢[PRAAx] ZT.eq ((traceColumn f g).val j (exponentArgs N P T x y))
      (-(ZT.ofNat (d*(P*P))) * (exponents f g).val j (exponentArgs N P T x y)) := by
  have e := hermitian_trace traceKernel f g N P T d (pairT j x) (pairT j y) (symmetric _ _ hp) disc
  ipra_zlc [slotNumerator,slotTrace] trace_column_at f g N P T x y j + e - 𝔞 d * h

theorem trace_multiple (f g : ZB) (L N P T d x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one)
    (h : Γ ⊢[PRAAx] exactExponents f g L N P T x y) :
    let a := exponentArgs N P T x y
    Γ ⊢[PRAAx] ZB.multiple (traceColumn f g) (exponents f g) L a a (-(ZT.ofNat (d*(P*P)))) := by
  intro a
  unfold ZB.multiple a
  ipra_enter [_hj] with [hp,disc] using [subst_exponentArgs,ZT.subst_neg,ZT.subst_ofNat,two]
  ipra_scope j sh Δ
  exact slot_multiple f g (sh N) (sh P) (sh T) (sh d) (sh x) (sh y) j hp disc h.allImpOpen

def traceDigit (f g w : ZB) (L N P T d x y z m : PTm n) :=
  let D := d*(P*P)
  quo (remainder (-(ZB.dot w (traceColumn f g) L z (exponentArgs N P T x y))) (D*m)) D

theorem trace_digit (f g w : ZB) (L N P T d x y z m : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d)
    (disc : Γ ⊢[PRAAx] two*two*T ≐ d+one) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] exactExponents f g L N P T x y) :
    Γ ⊢[PRAAx] traceDigit f g w L N P T d x y z m ≐
      remainder (ZB.dot w (exponents f g) L z (exponentArgs N P T x y)) m := by
  have e := ZB.dot_multiple _ _ w L _ _ z _ (trace_multiple f g L N P T d x y hp disc h)
  refine exact_digit _ m _ _ (Common.one_le_mul _ _ hd (Common.one_le_mul _ _ hp hp)) hm ?_
  ipra_zlc -e

#print axioms trace_column_at
#print axioms trace_multiple
#print axioms trace_digit

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
