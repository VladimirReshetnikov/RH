import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.RamifiedLogGrowth

/-! # Ramified logarithmic denominators

For P = p − 1 the two successive integrations have indices
k = 1 + rP and j = 2 + (r+s)P. In a uniformizer of ramification
index two their product costs 2vₚ(kj) powers. If both are divisible
by p then their difference forces s = 1 or s ≥ p + 1.
One extra power at s = 1 suffices away from (r,s) = (1,0), (1,1). -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.LogWeight

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open Primes (prime)
open Valuation (val)
open ValuationMul (p_pos val_zero_of_not_dvd val_mul not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ramified_gap (p s : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (h : Γ ⊢[PRAAx] dvd p (one + s * pred p)) :
    Γ ⊢[PRAAx] (s ≐ one) ⋎ le (succ (succ two)) s := by
  have hp := le_of_lt h3
  ipra_cases (zero_or_succ s) as [z,pos] with [hp,h,h3]
  · ipra_rw [z] at h using [dvd,rem]
    exact .botE _ ((not_dvd_one hp).impE (dvd_congr (by ipra_ring) h))
  have d : ((s ≐ succ (pred s)) :: Γ) ⊢[PRAAx] dvd p (pred s) := by
    refine dvd_sub' (p_pos hp) (dvd_of_eq' (p_pos hp) (w := s) ?_) h
    ipra_lc -natEq pos - Groth.ι (Q.mk _ s) * natEq (p_pos hp)
  ipra_cases (zero_or_succ (pred s)) as [z,high] with [hp,h3,d,pos]
  · exact .orI₁ (pos.eqTrans (congrSucc z))
  · exact .orI₂ (le_congr (.eqRefl _) pos.eqSymm (Common.succ_le_succ
      (le_trans h3 (dvd_le' (p_pos hp) d high))))

theorem ramified_outer_val (p l : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (two * val p (two + l * pred p)) l := by
  let j := two + l * pred p
  have hp := le_of_lt h3
  have pos := Common.pos_of_one_le (show Γ ⊢[PRAAx] le one j from
    le_trans Common.one_le_two (le_add_right _ _))
  ipra_cases (lt_or_le one (val p j)) as [hi,lo] with [hp,h3,pos]
  · ipra_le! with [ramified_outer_high p l h3 hi]
  ipra_cases (lt_or_le one l) as [big,small] with [hp,h3,pos,lo]
  · ipra_le! with [big,lo]
  have unit : (le l one :: le (val p j) one :: Γ) ⊢[PRAAx] neg (dvd p j) := by
    refine .impI ?_
    have d := (Prf.hyp0 : (dvd p j :: le l one :: le (val p j) one :: Γ) ⊢[PRAAx] dvd p j)
    ipra_cases (lt_or_eq_of_le small.wk) as [z,eq] with [d]
    · have hz := le_antisymm (Common.le_of_lt_succ z) (zero_le l)
      have h := dvd_le' (p_pos hp.wk.wk) d pos.wk.wk
      refine le_lt_absurd _ h ?_
      change _ ⊢[PRAAx] lt (two + l * pred p) p
      ipra_rw [hz]
      ipra_le! with [h3.wk.wk]
    · refine (not_dvd_one hp.wk.wk).impE (dvd_sub' (p_pos hp.wk.wk)
        (dvd_congr ?_ d) (dvd_self' (p_pos hp.wk.wk)))
      change _ ⊢[PRAAx] two + l * pred p ≐ one + p
      ipra_rw [eq]
      ipra_lc -natEq (p_pos hp.wk.wk)
  ipra_le! with [val_zero_of_not_dvd hp pos unit]

private theorem pair_small (r s u v b : PTm n)
    (hu : Γ ⊢[PRAAx] le (two*u) (succ r))
    (hv : Γ ⊢[PRAAx] le v one)
    (high : Γ ⊢[PRAAx] le (two*u) (r+b) ⋎ le two s)
    (gap : Γ ⊢[PRAAx] (s ≐ one) ⋎ le (succ (succ two)) s) :
    Γ ⊢[PRAAx] le (two*(u+v)) (r+s+eqb s one+b) := by
  ipra_cases gap as [one',wide] with [hu,hv,high]
  · ipra_cases high as [enough,large] with [hv,one']
    · ipra_le! with [enough,hv,one',eqb_of_eq one']
    · exact le_lt_absurd _ large (lt_congr one'.eqSymm (.eqRefl _) (le_refl two))
  · ipra_le! with [wide,hu,hv]

private theorem pair_large (p r s : PTm n) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hv : Γ ⊢[PRAAx] le two (val p (two + (r+s)*pred p))) :
    Γ ⊢[PRAAx] le (two*(val p (one + r*pred p) + val p (two + (r+s)*pred p))) (r+s) := by
  ipra_cases (lt_or_le (val p (two + (r+s)*pred p)) (val p (one + r*pred p)))
    as [more,less] with [h3,hv]
  · ipra_le! with [ramified_inner_high p r h3 (le_trans (Common.succ_le_succ hv) more),more]
  · ipra_le! with [ramified_outer_high p _ h3 hv,less]

private theorem pair_bound (p r s b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (high : Γ ⊢[PRAAx] le (two * val p (one + r*pred p)) (r+b) ⋎ le two s) :
    Γ ⊢[PRAAx] le (two * val p ((one + r*pred p) * (two + (r+s)*pred p)))
      (r+s+eqb s one+b) := by
  let k := one + r*pred p
  let j := two + (r+s)*pred p
  have hk : Γ ⊢[PRAAx] le one k := le_add_right _ _
  have hj : Γ ⊢[PRAAx] le one j := le_trans Common.one_le_two (le_add_right _ _)
  have h2 := hp.andE₁
  have hu := ramified_inner_val p r h3
  refine le_congr (congrMul (.eqRefl _) (val_mul hp (Common.pos_of_one_le hk)
    (Common.pos_of_one_le hj))).eqSymm (.eqRefl _) ?_
  ipra_cases (lt_or_le one (val p j)) as [big,small] with [h2,h3,hk,hj,hu,high]
  · ipra_le! with [pair_large p r s h3 big]
  ipra_cases (eq_or_ne (rem k p) zero) as [dk,nk] with [h2,h3,hk,hj,hu,high,small]
  · ipra_cases (eq_or_ne (rem j p) zero) as [dj,nj] with [h2,h3,hj,hu,high,small,dk]
    · exact pair_small _ _ _ _ _ hu small high
        (ramified_gap p s h3 (dvd_sub' (p_pos h2) (dvd_congr (by unfold j k; ipra_ring) dj) dk))
    · have zv := val_zero_of_not_dvd h2 (Common.pos_of_one_le hj) nj
      ipra_cases high as [enough,large] with [zv,hu]
      · ipra_le! with [enough,zv]
      · ipra_le! with [large,hu,zv]
  · ipra_le! with [val_zero_of_not_dvd h2 (Common.pos_of_one_le hk) nk,ramified_outer_val p (r+s) h3]

theorem ramified_log_val_all (p r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] le (two * val p ((one + r*pred p) * (two + (r+s)*pred p)))
      (succ (r+s+eqb s one)) :=
  le_congr (.eqRefl _) (succ_eq_add_one _).eqSymm (pair_bound p r s one hp h3
    (.orI₁ (le_congr (.eqRefl _) (succ_eq_add_one _) (ramified_inner_val p r h3))))

theorem ramified_log_val (p r s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (high : Γ ⊢[PRAAx] (r ≐ zero) ⋎ (le two r ⋎ le two s)) :
    Γ ⊢[PRAAx] le (two * val p ((one + r*pred p) * (two + (r+s)*pred p)))
      (r+s+eqb s one) := by
  refine le_congr (.eqRefl _) (add_zero _) (pair_bound p r s zero hp h3 ?_)
  ipra_cases high as [z,pos] with [h3]
  · refine .orI₁ ?_
    ipra_le! with [ramified_inner_zero p r (le_of_lt h3) z]
  ipra_cases pos as [hr,hs] with [h3]
  · exact .orI₁ (le_congr (.eqRefl _) (add_zero _).eqSymm (ramified_inner_strong p r h3 hr))
  · exact .orI₂ hs

#print axioms ramified_outer_val
#print axioms ramified_log_val_all
#print axioms ramified_log_val

end LeanProofs.IPRA.AnalyticNumberTheory.LogWeight
