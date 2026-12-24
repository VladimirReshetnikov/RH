import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorSum

/-! # Translated floor sums at the full modulus

A translation acts on the argument of the floor difference alone.
The power and the coefficient are evaluated at the original index.
The filter removes multiples of p. If y is supported on units modulo
N and m is a positive power of p, only units modulo Nm contribute. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderTerm (y : ZB) (t N m c e p z u : PTm n) :=
  ZT.ofNat (keepBit p u * pw u e) * floorGap (N*m) c (rem (t*u) (N*m)) * y.val (rem u N) z
ipra_subst orderTerm [ZT.subst_ofNat,ZT.subst_mul,subst_keepBit,subst_floorGap,
  ZB.subst_val,pw,rem,subst_ap2]

def orderData (t N m c e p z : PTm n) := pairT t (flatData N m c e p z)
ipra_subst orderData [subst_pairT,subst_flatData]

def orderRows (y : ZB) : ZB := ZB.bundle (k := 6)
  (orderTerm y (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 0))

theorem order_at (y : ZB) (t N m c e p z u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((orderRows y).val u (orderData t N m c e p z))
      (orderTerm y t N m c e p z u) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 6)
    (orderTerm y (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 0))
    u ![t,N,m,c,e,p,z]
  rw [subst_orderTerm] at h
  exact h

def orderSum (y : ZB) (t N m c e p z : PTm n) :=
  (orderRows y).sum (N*m) (orderData t N m c e p z)
ipra_subst orderSum [ZB.subst_sum,subst_orderData]

#print axioms subst_orderTerm
#print axioms subst_orderData
#print axioms order_at
#print axioms subst_orderSum

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
