import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsFinite
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCeilingStep

/-! Accumulate separate signed logarithmic bounds on the factors. Only
the comparison of natural products with a rational ceiling is iterated.
The scale K is arbitrary and absorbs the unit charged for each ceiling. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalLiftSigned (subst_under subst_top subst_bottom)
open TerminalRateCeiling (under top bottom fits)
open TerminalRateProduct (change_scale)
open private advance_ratio from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftCeilingStep
open private reader cap_step from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsFinite

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorPrices (r : ZB) (U V y D m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  under (entry (Syn.shift U) (var 0)) (entry (Syn.shift V) (var 0)) (Syn.shift D)
    (r.val (var 0) (Syn.shift y)))
ipra_subst factorPrices [Syn.subst_shift,Syn.shift_subst]

def prefixPrice (r : ZB) (y K m : PTm n) := ZT.ofNat K*r.sum m y+ZT.ofNat m
ipra_subst prefixPrice

def priced (r : ZB) (U V y D K m : PTm n) :=
  let b := prefixPrice r y K m
  le (capProduct U m*bottom (K*D) b) (top (K*D) b*capProduct V m)
ipra_subst priced

private theorem base (r : ZB) (U V y D K : PTm n) (hd : Γ ⊢[PRAAx] le one (K*D)) :
    Γ ⊢[PRAAx] priced r U V y D K zero := by
  let a := ZT.ofNat (zero : PTm n)
  have p := TerminalRateProduct.power zero hd (TerminalRateCeiling.paid (K*D) a hd)
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat zero*(a+ZT.ofNat one)*ZT.ofNat (K*D))
      (prefixPrice r y K zero*ZT.ofNat (K*D)) := by
    apply ZT.derive
    simp only [prefixPrice,ZT.toZ_mul,ZT.toZ_add,ZB.toZ_sum_zero,ZT.toZ_ofNat]
    ipra_simps
    ring
  have first := fits _ _ _ _ hd (change_scale hd hd p e)
  exact le_congr (congrMul ((pw_zero _).eqTrans (prod_zero reader U).eqSymm) (.eqRefl _))
    (congrMul (.eqRefl _) ((pw_zero _).eqTrans (prod_zero reader V).eqSymm)) first

private theorem increment (r : ZB) (U V y D K i : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le one K)
    (prev : Γ ⊢[PRAAx] priced r U V y D K i)
    (hr : Γ ⊢[PRAAx] under (entry U i) (entry V i) D (r.val i y)) :
    Γ ⊢[PRAAx] priced r U V y D K (succ i) := by
  have h := Common.one_le_mul _ _ hk hd
  have p := TerminalRateCeiling.paid (K*D) (prefixPrice r y K i) h
  have localRate : Γ ⊢[PRAAx] under (entry U i) (entry V i) (K*D) (ZT.ofNat K*r.val i y) := by
    refine change_scale hd h hr (ZT.derive ?_)
    ipra_close
  have both := TerminalRateProduct.product h p localRate
  have e : Γ ⊢[PRAAx] ZT.eq ((prefixPrice r y K i+ZT.ofNat one+ZT.ofNat K*r.val i y)*ZT.ofNat (K*D))
      (prefixPrice r y K (succ i)*ZT.ofNat (K*D)) := by
    apply ZT.derive
    simp only [prefixPrice,ZT.toZ_mul,ZT.toZ_add,ZB.toZ_sum_succ,ZT.toZ_ofNat]
    ipra_simps
    ring
  have cmp := fits _ _ _ _ h (change_scale h h both e)
  dsimp only [priced]
  ipra_rw [cap_step U i,cap_step V i]
  exact advance_ratio _ _ _ _ _ _ _ _ p.andE₁.andE₂ prev cmp

theorem priced_of_factors (r : ZB) (U V y D K m : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] factorPrices r U V y D m) :
    Γ ⊢[PRAAx] priced r U V y D K m := by
  ipra_induct_upto m (le_QF _ _) using [subst_priced]
  · exact base _ _ _ _ _ _ (Common.one_le_mul _ _ hk hd)
  · ipra_step [ih,hi] with [hd,hk] using [subst_priced]
    exact increment _ _ _ _ _ _ _ hd hk ih (hr.allOpen.wk.wk.impE hi)

#print axioms priced_of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
