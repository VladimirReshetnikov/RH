import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMomentAnnihilator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistBound
import IPRADerivations.DiophantineNumberTheory.Divisibility.Signed

/-! # From a commutator congruence to the positive twist factor

The two relations give u + 2x ≡ 0. Subtract the known multiple of u
after scaling, retaining the factor two even at the prime two. The
Newton term includes one further factor φ(N). -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_neg zabs_scale zabs_tri)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_zabs_add)
open NewtonUnitMatrix (term)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m N e : PTm n} {x y u : ZT n}

private theorem add_multiple {a b : ZT n}
    (ha : Γ ⊢[PRAAx] dvd m (zabs a)) (hb : Γ ⊢[PRAAx] dvd m (zabs b)) :
    Γ ⊢[PRAAx] dvd m (zabs (a+b)) := by
  ipra_cases (zero_or_succ m) as [zeroM,pos] with [ha,hb]
  · have za := (factor_of_dvd ha).eqTrans (mul_eq_zero_of_left zeroM)
    have zb := (factor_of_dvd hb).eqTrans (mul_eq_zero_of_left zeroM)
    have small := le_congr (.eqRefl _) ((congrAdd za zb).eqTrans (add_zero zero))
      (zabs_tri (ZT.toZ_add a b))
    exact dvd_of_multiple ((le_antisymm small (zero_le _)).eqTrans (mul_zero m).eqSymm)
  · exact dvd_zabs_add pos ha hb

private theorem scale_multiple (A : PTm n) {v : ZT n} (h : Γ ⊢[PRAAx] dvd m (zabs v)) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat A * v)) :=
  dvd_congr (zabs_scale _ _).eqSymm (dvd_congr (mul_comm _ _) (dvd_mul_all A h))

theorem commutator_twice {A : PTm n}
    (hu : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat A * u)))
    (diff : Γ ⊢[PRAAx] dvd m (zabs (u - (y-x))))
    (odd : Γ ⊢[PRAAx] dvd m (zabs (y+x))) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (two*A) * x)) := by
  refine dvd_congr (zabs_congr ?_) (add_multiple (scale_multiple A (add_multiple diff odd))
    (dvd_congr (zabs_neg _).eqSymm hu))
  ipra_lc

theorem term_factor (N e : PTm n) :
    Γ ⊢[PRAAx] term N e ≐ phi N * (two * annihilator N e) := by
  unfold term annihilator
  exact (congrMul (.eqRefl _) (Common.pw_two _)).eqTrans (by ipra_ring)

theorem commutator
    (hu : Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (annihilator N e) * u)))
    (diff : Γ ⊢[PRAAx] dvd m (zabs (u - (y-x))))
    (odd : Γ ⊢[PRAAx] dvd m (zabs (y+x))) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (term N e) * x)) := by
  refine dvd_congr (zabs_congr ?_) (scale_multiple (phi N) (commutator_twice hu diff odd))
  ipra_lc -ZT.toZ Γ x * natEq (term_factor (Γ := Γ) N e)

#print axioms commutator_twice
#print axioms term_factor
#print axioms commutator

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
