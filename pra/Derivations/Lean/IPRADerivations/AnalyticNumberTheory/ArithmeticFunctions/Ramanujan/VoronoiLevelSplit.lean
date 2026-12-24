import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFilter
import IPRADerivations.Foundations.SingleColumnChange

/-! # Removing the p-multiples between adjacent levels

Take the higher residue to be pb mod N. At every block its deleted
digit contributes p^e times the lower-level term at b. No inverse of
p modulo N occurs in the resulting identity. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.NaturalParameterSum (pack data subst_data)
open LeanProofs.IPRA.Foundations.BlockedSum (blockBody change_at sum_changes)
open DeletedDigit (digit_lt digit_eq selected_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m b p : PTm n}

private theorem block (c e i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] lt b N)
    (unit : Γ ⊢[PRAAx] gcd N p ≐ one) :
    Γ ⊢[PRAAx] inst2 (blockBody (pack linearBody)) i (pairT p (data N (p*m) c e (rem (p*b) N))) ≐
      inst2 (blockBody filterBody) i (pairT p (filterData N (p*m) c e (rem (p*b) N) p)) +
        pw p e * inst2 (pack linearBody) i (data N m c e b) := by
  refine change_at _ _ _ _ _ _ (digit_lt hp hb) ?_ ?_
  · refine (linear_at _ _ _ _ _ _).eqTrans ((descend c e i hp hm hb).eqTrans ?_)
    exact ((congrAdd (delete (p*m) c e (selected_dvd p i hb))
      (congrMul (.eqRefl _) (linear_at _ _ _ _ _ _))).eqTrans (zero_add _)).eqSymm
  · ipra_enter [hd,ne] with [hb,unit] using
      [↓Gcd.subst_gcd,subst_data,subst_filterData,rem,quo,subst_ap2]
    refine keep _ _ _ (.impI ?_)
    exact ne.wk.impE (digit_eq (Syn.shift i) hb.wk unit.wk hd.wk Prf.hyp0)

theorem level_split (c e : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] lt b N)
    (unit : Γ ⊢[PRAAx] gcd N p ≐ one) :
    Γ ⊢[PRAAx] linearSum N (p*m) c e (rem (p*b) N) (p*m) ≐
      unitSum N (p*m) c e (rem (p*b) N) p + pw p e * linearSum N m c e b m := by
  refine sum_changes (pack linearBody) filterBody (pack linearBody) p m
    (data N (p*m) c e (rem (p*b) N)) (filterData N (p*m) c e (rem (p*b) N) p)
    (data N m c e b) (pw p e) ?_
  ipra_enter [_hi] with [hp,hm,hb,unit] using
    [↓Gcd.subst_gcd,subst_data,subst_filterData,subst_pairT,rem,pw,subst_ap2]
  exact block _ _ _ hp hm hb unit

#print axioms level_split

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
