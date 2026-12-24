import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonParityDelta
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiEulerFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitProductReflection

/-! # The parity component of the unit floor sum

Pair a with N−a before any character evaluation. This is an integral
combination of two unit sums. Comparing it modulo m with the difference
of the two floor functions on each individual lift is a separate step. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign subst_sign)
open NewtonUnitMatrix (action_linear parityDelta parity_delta_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p s v : PTm n}

def paired (N m c e a p : PTm n) :=
  ZT.ofNat (unitSum N m c e a p) - sign e * ZT.ofNat (unitSum N m c e (monus N a) p)
ipra_subst paired [ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_unitSum,subst_sign]

def pairedFloors : ZB := ZB.bundle (k := 4)
  (paired (var 1) (var 2) (var 3) (var 4) (var 0) (var 5))

theorem paired_at (N m c e p a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (pairedFloors.val a (unitData N m c e p)) (paired N m c e a p) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (paired (var 1) (var 2) (var 3) (var 4) (var 0) (var 5)) a ![N,m,c,e,p]
  rw [subst_paired] at h
  exact h

private theorem pair_term (m c e p : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * unitFloors.val (rem (s*v) N) (unitData N m c e p))
      (ZT.ofNat one * pairedFloors.val (rem (s*v) N) (unitData N m c e p) +
        sign e * unitFloors.val (rem (s*monus N v) N) (unitData N m c e p)) := by
  have flip := ZB.toZ_val_congr unitFloors (UnitReflection.product_right hn hv uv us)
    (.eqRefl (unitData N m c e p))
  ipra_lc [paired] ZT.toZ_eq (unitFloors_at (Γ := Γ) N m c e p (rem (s*v) N)) -
    ZT.toZ_eq (paired_at (Γ := Γ) N m c e p (rem (s*v) N)) -
    ZT.toZ Γ (sign e) * (flip + ZT.toZ_eq (unitFloors_at (Γ := Γ) N m c e p (monus N (rem (s*v) N))))

theorem translate_paired (m c e p : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (translate pairedFloors N e v (unitData N m c e p))
      (translate unitFloors N e v (unitData N m c e p) -
        sign e * translate unitFloors N e (monus N v) (unitData N m c e p)) := by
  have h := action_linear (Γ := Γ) unitFloors pairedFloors unitFloors N e v v (monus N v)
    (unitData N m c e p) (unitData N m c e p) (unitData N m c e p)
    (ZT.ofNat one) (ZT.ofNat one) (sign e) (by
      ipra_enter [_hs,us] with [hn,hv,uv] using [↓Gcd.subst_gcd,subst_unitData,ZT.subst_ofNat,subst_sign]
      exact pair_term _ _ _ _ hn hv uv us)
  ipra_zlc [translate] -𝔞 (cofactor N e) * h

theorem shifted_delta_reflect (e : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (up : Γ ⊢[PRAAx] gcd p N ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (shiftedDelta N e p (monus N v)) (-(sign e * shiftedDelta N e p v)) := by
  have h := parity_delta_reflect e (le_of_lt (Euler.rem_lt hn (p*v)))
  have flip : Γ ⊢[PRAAx] ZT.eq (parityDelta N e (rem (p*monus N v) N))
      (-(sign e * parityDelta N e (rem (p*v) N))) := by
    ipra_rw [UnitReflection.product_right hn hv uv up] using
      [NewtonUnitMatrix.subst_parityDelta,ZT.subst_eq]
    exact h
  ipra_zlc [shiftedDelta] flip - 𝔞 (pw p e) * parity_delta_reflect e (le_of_lt hv)

#print axioms subst_paired
#print axioms paired_at
#print axioms translate_paired
#print axioms shifted_delta_reflect

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
