import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.LogWeightValuation

/-! # A joint bound for two logarithmic denominators

For I = p² − 1 and ℓ = r+s ≥ 1 the p-part of
(p+rI)(p+1+ℓI) divides p^ℓ, with one extra factor allowed
when s = 1. The exception is needed already at r = 0, s = 1.
If both factors are divisible by p their difference 1+sI
forces s = 1 or s ≥ 3, precisely the two growth estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.LogWeight

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open Primes (prime)
open Valuation (val)
open ValuationMul (p_pos val_zero_of_not_dvd val_mul not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem gap_cases (p s : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] dvd p (one + s * pred (pw p two))) :
    Γ ⊢[PRAAx] (s ≐ one) ⋎ le (succ two) s := by
  ipra_cases (zero_or_succ s) as [z,pos] with [hp,h]
  · ipra_rw [z] at h using [dvd,rem,pw]
    exact .botE _ ((not_dvd_one hp).impE (dvd_congr (by ipra_ring) h))
  have d : ((s ≐ succ (pred s)) :: Γ) ⊢[PRAAx] dvd p (pred s) := by
    refine dvd_sub' (p_pos hp) (dvd_of_eq' (p_pos hp) (w := p*s) ?_) h
    ipra_lc -natEq pos + Groth.ι (Q.mk _ s) * natEq (period_succ p hp)
  ipra_cases (zero_or_succ (pred s)) as [z,high] with [hp,d,pos]
  · exact .orI₁ (pos.eqTrans (congrSucc z))
  · exact .orI₂ (le_congr (.eqRefl _) pos.eqSymm (Common.succ_le_succ
      (le_trans hp (dvd_le' (p_pos hp) d high))))

private theorem first_lt (p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt ((p + zero * pred (pw p two)) * (one + one * pred p))
      (pw p (succ (succ one))) := by
  refine lt_congr ?_ (.eqRefl _) (WeightedMangoldt.pw_lt_exp hp (le_refl (succ two)))
  refine (Common.pw_two p).eqTrans (congrMul (by ipra_ring) ?_)
  exact (p_pos hp).eqTrans (by ipra_ring)

private theorem both_lt (p r s l : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hl : Γ ⊢[PRAAx] r+s ≐ l)
    (dk : Γ ⊢[PRAAx] dvd p (p + r * pred (pw p two)))
    (dj : Γ ⊢[PRAAx] dvd p (succ p + l * pred (pw p two))) :
    Γ ⊢[PRAAx] lt ((p + r * pred (pw p two)) * (one + l * pred p))
      (pw p (succ (l + eqb s one))) := by
  have hp := le_of_lt h3
  have es := gap_cases p s hp (dvd_sub' (p_pos hp) (dvd_congr
    ((congrAdd (.eqRefl _) (congrMul hl.eqSymm (.eqRefl _))).eqTrans (by ipra_ring)) dj) dk)
  have el := gap_cases p l hp (dvd_sub' (p_pos hp) (dvd_congr (by ipra_ring) dj)
    (dvd_self' (p_pos hp)))
  ipra_cases es as [one',wide] with [h3,hp,hl,el]
  · have e := (succ_eq_add_one r).eqTrans ((congrAdd (.eqRefl _) one'.eqSymm).eqTrans hl)
    ipra_rw [eqb_of_eq one',(succ_eq_add_one l).eqSymm] using [pw,subst_eqb]
    ipra_cases el as [low,high] with [hp,h3,e]
    · have z := succ_inj (e.eqTrans low)
      ipra_rw [z,low] using [pw]
      exact first_lt p hp
    · exact adjacent_lt p r l h3 high e
  · refine lt_of_lt_of_le (separated_lt p r l h3 ?_) (pw_le_pw_exp
      (le_trans Common.one_le_two hp) (Common.succ_le_succ (le_add_right _ _)))
    exact le_congr (by ipra_ring) hl (add_le_add_left r wide)

theorem log_weight_val (p r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hl : Γ ⊢[PRAAx] le one (r+s)) :
    let I := pred (pw p two)
    let k := p + r*I
    let j := succ p + (r+s)*I
    Γ ⊢[PRAAx] le (val p (k*j)) ((r+s) + eqb s one) := by
  intro I k j
  have h2 := hp.andE₁
  have hk : Γ ⊢[PRAAx] le one k := le_trans (le_trans Common.one_le_two h2) (le_add_right _ _)
  have hj : Γ ⊢[PRAAx] le one j := le_trans (Common.one_le_succ _) (le_add_right _ _)
  have ha : Γ ⊢[PRAAx] le one (one + (r+s) * pred p) := le_add_right _ _
  have split := val_mul hp (Common.pos_of_one_le hk) (Common.pos_of_one_le hj)
  have out := outer_val p (r+s) hp
  have fin := le_add_right (Γ := Γ) (r+s) (eqb s one)
  ipra_cases (eq_or_ne (rem k p) zero) as [dk,nk] with [hp,h2,h3,hk,hj,ha,hl,split,out,fin]
  · ipra_cases (eq_or_ne (rem j p) zero) as [dj,nj] with [hp,h2,h3,hk,hj,ha,hl,split,out,fin,dk]
    · have prod := val_mul hp (Common.pos_of_one_le hk) (Common.pos_of_one_le ha)
      refine le_congr (split.eqTrans ((congrAdd (.eqRefl _) out).eqTrans prod.eqSymm)).eqSymm
        (.eqRefl _) ?_
      exact val_le_of_small _ _ _ h2 (Common.one_le_mul _ _ hk ha) (both_lt p r s _ h3 (.eqRefl _) dk dj)
    · have z := val_zero_of_not_dvd h2 (Common.pos_of_one_le hj) nj
      refine le_congr (split.eqTrans ((congrAdd (.eqRefl _) z).eqTrans (add_zero _))).eqSymm
        (.eqRefl _) ?_
      exact le_trans (inner_val_le p r _ h3 (le_add_right _ _) hl) fin
  · have z := val_zero_of_not_dvd h2 (Common.pos_of_one_le hk) nk
    refine le_congr (split.eqTrans ((congrAdd z out).eqTrans (zero_add _))).eqSymm
      (.eqRefl _) ?_
    exact le_trans (val_le_of_small _ _ _ h2 ha (outer_lt _ _ h2 hl)) fin

theorem log_weight_gcd (p h r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hl : Γ ⊢[PRAAx] le one (r+s)) :
    let I := pred (pw p two)
    let k := p + r*I
    let j := succ p + (r+s)*I
    Γ ⊢[PRAAx] dvd (gcd (k*j) (pw p h)) (pw p ((r+s) + eqb s one)) := by
  refine gcd_power_dvd_of_val p h _ _ hp ?_ (log_weight_val p r s hp h3 hl)
  exact Common.one_le_mul _ _ (le_trans (le_trans Common.one_le_two hp.andE₁) (le_add_right _ _))
    (le_trans (Common.one_le_succ _) (le_add_right _ _))

#print axioms log_weight_val
#print axioms log_weight_gcd

end LeanProofs.IPRA.AnalyticNumberTheory.LogWeight
