import IPRADerivations.DiophantineNumberTheory.QuadraticGeneratorProjection

/-! # Reconstructing a quadratic residue from its two evaluations

For P dividing r^k, the first k powers of 2r sum to the inverse
of 1−2r modulo P. Interpolation at r and 1−r therefore works for
composite P and also when P is even. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
  (series subst_series telescoping)
open SignedEuclidean (remainder same_residue quotient zero_of_multiple multiple_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slope (r k : PTm n) (u v : ZT n) := ZT.ofNat (series (r*two) k) * (v-u)
def intercept (r k : PTm n) (u v : ZT n) := u - ZT.ofNat r * slope r k u v

ipra_subst slope [ZT.subst_mul,ZT.subst_sub,ZT.subst_ofNat,subst_series,two]
ipra_subst intercept [ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_slope]

theorem interpolate_left (r k : PTm n) (u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (intercept r k u v + ZT.ofNat r * slope r k u v) u := by
  ipra_lc [intercept]

theorem interpolate_right (P r k : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] dvd P (pw r k)) :
    Γ ⊢[PRAAx] remainder (project r (intercept r k u v) (slope r k u v)) P ≐ remainder v P := by
  have d := dvd_congr (pw_mul_bases r two k).eqSymm (dvd_mul_all (pw two k) hr)
  refine same_residue P _ _ (ZT.ofNat (quo (pw (r*two) k) P) * (u-v)) hp ?_
  ipra_lc [project,intercept,slope] ZT.toZ Γ (u-v) * natEq (telescoping (r*two) k) +
    ZT.toZ Γ (u-v) * natEq (factor_of_dvd d)

theorem interpolate_zero (P r k : PTm n) (u v : ZT n)
    (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] dvd P (pw r k)) :
    Γ ⊢[PRAAx] Fm.iff ((remainder (intercept r k u v) P ≐ zero) ⋏
      (remainder (slope r k u v) P ≐ zero)) ((remainder u P ≐ zero) ⋏ (remainder v P ≐ zero)) := by
  let a := intercept r k u v
  let b := slope r k u v
  refine .iffI ?_ ?_
  · ipra_enter_only [h]
    have x := multiple_of_zero hp.wk h.andE₁
    have y := multiple_of_zero hp.wk h.andE₂
    refine .andI (zero_of_multiple (quotient a P + ZT.ofNat r * quotient b P) hp.wk ?_)
      ((interpolate_right P r k u v hp.wk hr.wk).eqSymm.eqTrans
        (zero_of_multiple (quotient a P - (ZT.ofNat r - ZT.ofNat one) * quotient b P) hp.wk ?_))
    · ipra_zlc x + 𝔞 r * y - interpolate_left r k u v
    · ipra_zlc [project] x - (𝔞 r - 1) * y
  · ipra_enter_only [h]
    have z := zero_of_multiple (ZT.ofNat (series (r*two) k) * (quotient v P - quotient u P))
      hp.wk (z := b) (by
        ipra_zlc [b,slope] 𝔞 (series (r*two) k) *
          (multiple_of_zero hp.wk h.andE₂ - multiple_of_zero hp.wk h.andE₁))
    refine .andI (zero_of_multiple (quotient u P - ZT.ofNat r * quotient b P) hp.wk ?_) z
    ipra_zlc [intercept,b] multiple_of_zero hp.wk h.andE₁ - 𝔞 r * multiple_of_zero hp.wk z

#print axioms interpolate_left
#print axioms interpolate_right
#print axioms interpolate_zero

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator
