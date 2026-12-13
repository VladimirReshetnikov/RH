import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Foundations.SignedSums

/-! Divisibility by a common positive modulus for arbitrary signed sums.
Every term may vanish, and cancellation in the sum needs no extra premise. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility

open_ipra exports
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dvd_natural_sum (c : PTm 2) (D m y : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      dvd (Syn.shift D) (inst2 c (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] dvd D (ap2 (sumF c) m y) := by
  have pos := Common.pos_of_one_le hd
  refine dvd_congr_left pos.eqSymm (Fermat.dvd_sum c ?_)
  ipra_enter [hi] with [pos]
  exact dvd_congr_left pos (h.allOpen.wk.impE hi)

private def sumMultiple (c : ZB) (D m y : PTm n) := dvd D (zabs (c.sum m y))
ipra_subst sumMultiple [dvd,subst_zabs,ZT.subst,ZB.sum]

private theorem first (c : ZB) (D y : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] sumMultiple c D zero y := by
  have e : ZT.toZ Γ (c.sum zero y) = ZT.toZ Γ (ZT.ofNat zero) := by
    rw [ZB.toZ_sum_zero,ZT.toZ_ofNat,Q.mk_zero,map_zero]
  exact dvd_congr ((zabs_congr e).eqTrans (zabs_ofNat zero)).eqSymm
    (dvd_congr_left (Common.pos_of_one_le hd).eqSymm (dvd_zero _))

private theorem extend (c : ZB) (D i y : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (ih : Γ ⊢[PRAAx] sumMultiple c D i y)
    (hi : Γ ⊢[PRAAx] dvd D (zabs (c.val i y))) :
    Γ ⊢[PRAAx] sumMultiple c D (succ i) y := by
  have e : ZT.toZ Γ (c.sum (succ i) y) = ZT.toZ Γ (c.sum i y+c.val i y) := by
    rw [ZB.toZ_sum_succ,ZT.toZ_add]
  exact dvd_congr (zabs_congr e).eqSymm (dvd_zabs_add (Common.pos_of_one_le hd) ih hi)

theorem dvd_signed_sum (c : ZB) (D m y : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      dvd (Syn.shift D) (zabs (c.val (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] dvd D (zabs (c.sum m y)) := by
  change Γ ⊢[PRAAx] sumMultiple c D m y
  ipra_induct_upto m using [subst_sumMultiple]
  · exact first _ _ _ hd
  · ipra_step [ih,hi] with [hd] using [subst_sumMultiple]
    exact extend _ _ _ _ hd ih (h.allOpen.wk.wk.impE hi)

theorem dvd_signed_mul (D : PTm n) (a b : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] dvd D (zabs a)) :
    Γ ⊢[PRAAx] dvd D (zabs (a*b)) :=
  dvd_congr (Foundations.GapDecision.zabs_mul a b).eqSymm (dvd_mul' (Common.pos_of_one_le hd) (zabs b) ha)

#print axioms dvd_natural_sum
#print axioms dvd_signed_sum
#print axioms dvd_signed_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility
