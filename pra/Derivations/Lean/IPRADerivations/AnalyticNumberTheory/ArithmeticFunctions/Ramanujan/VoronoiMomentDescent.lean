import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiMomentRecurrence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedResidueDescent

/-! # Eliminating the lower level by finite descent

The recurrence is on the same N indices at each stage. Work to
precision k, the exponent of the modulus, so the shifted term
disappears even if the orbit has length greater than k. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zabs_congr subst_zabs)
open SignedUnitPermutation (supported subst_supported residue_descent)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c e p k : PTm n}

theorem coprime_vanishing (y : ZB) (z : PTm n)
    (support : Γ ⊢[PRAAx] supported y N z)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le two p) (cop : Γ ⊢[PRAAx] gcd N p ≐ one)
    (hm : Γ ⊢[PRAAx] le one m) (power : Γ ⊢[PRAAx] p*m ≐ pw p k)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (high : Γ ⊢[PRAAx] gcd c (p*m) ≐ one)
    (low : Γ ⊢[PRAAx] gcd c m ≐ one)
    (h : Γ ⊢[PRAAx] vanishes y N (p*m) c e p z) :
    Γ ⊢[PRAAx] dvd (p*m) (zabs (ZT.ofNat (amplitude N c e) * test y N e z)) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have hp' := le_trans Common.one_le_two hp
  have all := residue_descent (tests y) (testData N e z (amplitude N c e)) p k
    (le_trans Common.one_le_two hn) hp he (by
      ipra_enter [_hr] with [support,large,he,hp',cop,hm,power,hc,pos,high,low,h]
        using [subst_testData,subst_amplitude,subst_supported,subst_vanishes,
          ↓Gcd.subst_gcd,rem,pw,subst_ap2]
      exact dvd_congr_left power (recurrence y _ _ support large he hp' cop hm hc pos high low h))
  refine dvd_congr_left power.eqSymm (dvd_congr
    (zabs_congr (ZT.toZ_eq (tests_one y e z (amplitude N c e) hn))) ?_)
  ipra_specialize all at one as step using [ZB.subst_val,subst_zabs,dvd,pw,rem,subst_ap2]
  exact step.impE hn

#print axioms coprime_vanishing

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
