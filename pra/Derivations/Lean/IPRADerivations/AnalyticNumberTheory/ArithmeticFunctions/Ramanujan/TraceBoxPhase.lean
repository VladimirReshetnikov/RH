import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxCharacter
import IPRADerivations.DiophantineNumberTheory.QuadraticTraceExact
import IPRADerivations.Foundations.SignedDotUnitWeights

/-! # Signed integral exponents for the trace box

The quadratic trace numerator on two occupied arrays is divisible by P²
in every slot. Sum the signed quotients with odd weights. Reducing this
sum modulo four retains the signs, and its parity is the character
already computed from the two arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Combinatorics.SignedBoxGrid (column)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (represents subst_represents)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (quotient remainder subst_quotient subst_remainder multiple_of_zero exact_digit rem_remainder_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing
  (numerator subst_numerator)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
  (numerator_zero_of_recovery)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root subst_root)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponentArgs (N P T x y : PTm n) :=
  pairT N (pairT P (pairT T (pairT x y)))

def slotNumerator (f g : ZB) (N P T x y j : PTm n) :=
  numerator traceKernel f g N P T (pairT j x) (pairT j y)

def exponents (f g : ZB) : ZB :=
  ZB.bundle (k := 4) (quotient
    (slotNumerator f g (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)) (var 2 * var 2))

def exactExponents (f g : ZB) (L N P T x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    ZT.eq (slotNumerator f g (Syn.shift N) (Syn.shift P) (Syn.shift T)
      (Syn.shift x) (Syn.shift y) (var 0))
      (ZT.ofNat (Syn.shift P * Syn.shift P) *
        (exponents f g).val (var 0)
          (exponentArgs (Syn.shift N) (Syn.shift P) (Syn.shift T) (Syn.shift x) (Syn.shift y))))

def quarterPhase (f g w : ZB) (L N P T x y z : PTm n) :=
  remainder (ZB.dot w (exponents f g) L z (exponentArgs N P T x y)) (two*two)

ipra_subst exponentArgs
ipra_subst slotNumerator [subst_numerator,subst_pairT]
ipra_subst exactExponents [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,
  subst_slotNumerator,subst_exponentArgs,Syn.subst_shift,Syn.shift_subst]
ipra_subst quarterPhase [subst_remainder,ZB.subst_dot,subst_exponentArgs,two]

theorem exponent_at (f g : ZB) (N P T x y j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((exponents f g).val j (exponentArgs N P T x y))
      (quotient (slotNumerator f g N P T x y j) (P*P)) := by
  have e := ZB.bundle_at (Γ := Γ) (k := 4) (quotient
    (slotNumerator f g (var 1) (var 2) (var 3) (var 4) (var 5) (var 0)) (var 2 * var 2))
    j ![N,P,T,x,y]
  rw [subst_quotient,subst_slotNumerator,PTm.subst_mul] at e
  exact e

private theorem exact_quotient {P : PTm n} {a q : ZT n} (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] remainder a (P*P) ≐ zero)
    (e : Γ ⊢[PRAAx] ZT.eq q (quotient a (P*P))) :
    Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat (P*P) * q) := by
  ipra_zlc multiple_of_zero (Common.one_le_mul P P hp hp) h - 𝔞 (P*P) * e

theorem exact_on_arrays (F f g : ZB) (L N P T k s w t v x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] dvd P (pw T k))
    (hx : Γ ⊢[PRAAx] le one (accepts L N P (root T k) s w))
    (hy : Γ ⊢[PRAAx] le one (accepts L N P (root T k) t v))
    (ex : Γ ⊢[PRAAx] represents F (L*N) x s w) (ey : Γ ⊢[PRAAx] represents F (L*N) y t v)
    (bx : Γ ⊢[PRAAx] layout F f g L N x) (by' : Γ ⊢[PRAAx] layout F f g L N y) :
    Γ ⊢[PRAAx] exactExponents f g L N P T x y := by
  unfold exactExponents
  ipra_enter [hj] with [hp,h,hx,hy,ex,ey] using
    [subst_accepts,subst_represents,subst_exponentArgs,subst_root,dvd,rem,pw,subst_ap2]
  ipra_scope j sh Δ
  have left := recover_at F f g _ _ _ _ _ _ _ j _ hp hj hx ex bx.allImpOpen
  have right := recover_at F f g _ _ _ _ _ _ _ j _ hp hj hy ey by'.allImpOpen
  have e := numerator_zero_of_recovery traceKernel (column false) (column true) f g
    (sh N) (sh P) (sh T) (sh k) _ _ (pairT j (sh x)) (pairT j (sh y)) hp h
    (symmetric _ _ hp) (passes_at _ _ _ _ _ _ _ hx hj) (passes_at _ _ _ _ _ _ _ hy hj) left right
  exact exact_quotient hp e (exponent_at f g (sh N) (sh P) (sh T) (sh x) (sh y) j)

theorem trace_digits (f g : ZB) (L N P T x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] exactExponents f g L N P T x y) :
    Γ ⊢[PRAAx] ZB.readsDigits (exponents f g) (traceTerm f g) L (exponentArgs N P T x y)
      (traceData N P T x y) two := by
  unfold ZB.readsDigits
  ipra_enter [_hj] with [hp] using [subst_traceData,two]
  ipra_scope j sh Δ
  have e := exact_digit _ two _ _ (Common.one_le_mul _ _ hp hp) Common.one_le_two h.allImpOpen
  exact e.eqSymm.eqTrans (traceTerm_at f g (sh N) (sh P) (sh T) (sh x) (sh y) j).eqSymm

theorem signed_character (f g w : ZB) (L N P T x y z : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hw : Γ ⊢[PRAAx] ZB.unitWeights w L z two)
    (h : Γ ⊢[PRAAx] exactExponents f g L N P T x y) :
    Γ ⊢[PRAAx] character f g L N P T x y ≐
      remainder (ZB.dot w (exponents f g) L z (exponentArgs N P T x y)) two :=
  (ZB.dot_mod_sum w (exponents f g) (traceTerm f g) L z _ _ two Common.one_le_two hw
    (trace_digits f g L N P T x y hp h)).eqSymm

theorem quarter_phase_parity (f g w : ZB) (L N P T x y z : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hw : Γ ⊢[PRAAx] ZB.unitWeights w L z two)
    (h : Γ ⊢[PRAAx] exactExponents f g L N P T x y) :
    Γ ⊢[PRAAx] character f g L N P T x y ≐ rem (quarterPhase f g w L N P T x y z) two :=
  (signed_character f g w L N P T x y z hp hw h).eqTrans
    (rem_remainder_mul _ two two Common.one_le_two Common.one_le_two).eqSymm

#print axioms exponent_at
#print axioms exact_on_arrays
#print axioms trace_digits
#print axioms signed_character
#print axioms quarter_phase_parity

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
