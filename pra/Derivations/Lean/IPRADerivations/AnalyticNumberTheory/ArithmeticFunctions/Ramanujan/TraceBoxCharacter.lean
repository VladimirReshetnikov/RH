import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxComponents

/-! # The binary character on independent integral coordinates

The column programs read the pair (slot, array parameter).
Their trace digits give a character on the original arrays
which agrees with the computation on two supported words. -/

set_option autoImplicit false
set_option maxHeartbeats 1940000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra


open LeanProofs.IPRA.Combinatorics.SignedBoxShell (represents subst_represents)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing (readDigit subst_readDigit)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root subst_root)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def layout (F f g : ZB) (L N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    presents F f g (Syn.shift L) (Syn.shift N) (Syn.shift x) (var 0) (pairT (var 0) (Syn.shift x)))

def witnesses (f g U V : ZB) (L N P r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    integral f g U V (Syn.shift N) (Syn.shift P) (Syn.shift r) (pairT (var 0) (Syn.shift x)))

theorem admissible_of_witnesses (F f g U V : ZB) (L N P r x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (e : Γ ⊢[PRAAx] layout F f g L N x)
    (h : Γ ⊢[PRAAx] witnesses f g U V L N P r x) :
    Γ ⊢[PRAAx] admissible F L N P r x := by
  unfold admissible
  ipra_enter [_hj] with [hp]
  exact row_of_integral F f g U V _ _ _ _ _ _ _ hp e.allImpOpen h.allImpOpen

def traceData (N P T x y : PTm n) :=
  pairT (pairT N P) (pairT T (pairT x y))

def traceTerm (f g : ZB) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  let z := sndT b
  readDigit traceKernel f g (fstT a) (sndT a) (sndT a) (fstT b) two
    (pairT (var 0) (fstT z)) (pairT (var 0) (sndT z))

def character (f g : ZB) (L N P T x y : PTm n) :=
  rem (ap2 (sumF (traceTerm f g)) L (traceData N P T x y)) two

ipra_subst traceData
ipra_subst character [rem,subst_ap2,subst_traceData,two]

theorem traceTerm_at (f g : ZB) (N P T x y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (traceTerm f g) j (traceData N P T x y) ≐
      readDigit traceKernel f g N P P T two (pairT j x) (pairT j y) := by
  ipra_eval [traceTerm,traceData,subst_readDigit,two]

theorem pairing_on_arrays (F f g : ZB) (L N P T k s w t v x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (h : Γ ⊢[PRAAx] dvd P (pw T k))
    (even : Γ ⊢[PRAAx] dvd two T)
    (hx : Γ ⊢[PRAAx] le one (accepts L N P (root T k) s w))
    (hy : Γ ⊢[PRAAx] le one (accepts L N P (root T k) t v))
    (ex : Γ ⊢[PRAAx] represents F (L*N) x s w) (ey : Γ ⊢[PRAAx] represents F (L*N) y t v)
    (bx : Γ ⊢[PRAAx] layout F f g L N x) (by' : Γ ⊢[PRAAx] layout F f g L N y) :
    Γ ⊢[PRAAx] pairing L N P (root T k) s w t v ≐ character f g L N P T x y := by
  refine congrAp2 remF (sum_congr_bounded term (traceTerm f g) _ _ L ?_) (.eqRefl _)
  ipra_enter [hj] with [hp,h,even,hx,hy,ex,ey] using
    [subst_accepts,subst_represents,subst_query,subst_traceData,subst_root,dvd,rem,pw,subst_ap2,two]
  exact (trace_on_input F f g _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp h even hx hy hj ex ey
    bx.allImpOpen by'.allImpOpen).eqTrans (traceTerm_at f g _ _ _ _ _ _).eqSymm

#print axioms admissible_of_witnesses
#print axioms traceTerm_at
#print axioms pairing_on_arrays

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
