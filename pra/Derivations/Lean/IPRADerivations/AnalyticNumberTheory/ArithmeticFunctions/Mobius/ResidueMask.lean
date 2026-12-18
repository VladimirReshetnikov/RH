import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.CoprimeMask
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler

/-! # Möbius expansion on residues including zero

The endpoint P of a positive complete interval can be replaced
by zero in the divisor sums and in the coprimality indicator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.CoprimeMask

open_ipra exports
open LeanProofs.IPRA.Signum (sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P v : PTm n}

theorem gcd_of_multiple (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) (h : Γ ⊢[PRAAx] dvd P v) :
    Γ ⊢[PRAAx] gcd v P ≐ P := by
  have hg := Euler.gcd_positive_of_right (a := v) hp
  exact le_antisymm (dvd_le' hg (gcd_dvd_at hg).andE₂ hp)
    (dvd_le' hp (gcd_greatest' hp h (dvd_self' hp)) hg)

theorem endpoint (f : PTm 2) (P d : PTm n) :
    Γ ⊢[PRAAx] inst2 (divisorBody f) d (pairT P zero) ≐ inst2 (divisorBody f) d (pairT P P) := by
  refine (divisor_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (divisor_at _ _ _ _).eqSymm)
  unfold coefficient
  ipra_cases (zero_or_succ d) as [z,pos]
  · ipra_rw! [(Common.congrSg z).eqTrans sg_zero]
  have dz := dvd_of_eq' pos (w := zero) (mul_zero _).eqSymm
  ipra_cases (eq_or_ne (rem P d) zero) as [eq,ne] with [dz]
  · ipra_rw! [eqb_of_eq dz,eqb_of_eq eq]
  ipra_rw! [eqb_of_ne ne]

theorem endpoint_sum (f : PTm 2) (P : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (divisorBody f)) (succ P) (pairT P zero) ≐
      ap2 (sumF (divisorBody f)) (succ P) (pairT P P) := by
  apply sum_congr_bounded
  ipra_enter [_hd]
  exact endpoint _ _ _

theorem residue (v : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] ap2 (sumF (divisorBody positiveMobius)) (succ P) (pairT P v) ≐
      ap2 (sumF (divisorBody negativeMobius)) (succ P) (pairT P v)+eqb (gcd v P) one := by
  ipra_cases (zero_or_succ v) as [z,pos] with [hp]
  · have h := Common.pos_of_one_le hp
    have zeroDiv := dvd_of_eq' h (w := zero) (z.eqTrans (mul_zero _).eqSymm)
    have same := (gcd_of_multiple h (dvd_self' h)).eqTrans (gcd_of_multiple h zeroDiv).eqSymm
    have e := congrPairT (.eqRefl P) z
    refine (congrAp2 _ (.eqRefl _) e).eqTrans ((endpoint_sum _ _).eqTrans ?_)
    exact (mask_expansion P P hp hp).eqTrans
      (congrAdd (((congrAp2 _ (.eqRefl _) e).eqTrans (endpoint_sum _ _)).eqSymm)
        (Common.congrEqb same (.eqRefl _)))
  exact mask_expansion _ _ hp (Common.one_le_of_pos pos)

#print axioms residue

end LeanProofs.IPRA.AnalyticNumberTheory.CoprimeMask
