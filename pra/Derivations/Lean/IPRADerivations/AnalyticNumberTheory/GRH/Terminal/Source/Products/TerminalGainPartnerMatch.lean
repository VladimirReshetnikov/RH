import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPartnerClass
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGainSum

/-! Each original selected target place has a unique partner
preimage and supplies exactly the intended class-one mask. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPartnerMatch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (res res_spec res_unique)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open TerminalOriginalPrimeGain (partnerAt)
open TerminalGainPartnerUnit (factor factor_unit)
open TerminalGainPartnerClass (class_one_iff)
open TerminalOriginalPrimeGainSum (unitMask classOneMask)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def preimage (Q j r : PTm n) := res (factor Q j) Q r

theorem preimage_range (Q j r : PTm n) (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx] lt (preimage Q j r) Q := LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue.res_lt hQ

theorem hit (Q j τ r : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (ht : Γ ⊢[PRAAx] lt τ Q) (hr : Γ ⊢[PRAAx] lt r Q) :
    Γ ⊢[PRAAx] eqb (partnerAt Q j τ) r ≐ eqb τ (preimage Q j r) := by
  let m := factor Q j
  let P := preimage Q j r
  have unit := factor_unit Q j hQ
  have rRead := (Division.div_mod_of_lt (Common.pos_of_two_le hQ) hr).andE₂
  have commute : Γ ⊢[PRAAx] rem (m*τ) Q ≐ partnerAt Q j τ :=
    congrAp2 remF (mul_comm m τ) (.eqRefl Q)
  refine Permutation.eqb_swap (.impI (.impI ?_)) (.impI ?_)
  · let Δ := (τ ≐ P)::neg (partnerAt Q j τ ≐ r)::Γ
    have raw : Δ ⊢[PRAAx] rem (m*τ) Q ≐ r :=
      (congrAp2 remF (congrMul (.eqRefl m) Prf.hyp0) (.eqRefl Q)).eqTrans
      ((res_spec hQ.wk.wk unit.wk.wk).eqTrans rRead.wk.wk)
    exact Prf.hyp1.impE (commute.wk.wk.eqSymm.eqTrans raw)
  · exact res_unique hQ.wk unit.wk ht.wk
      (commute.wk.eqTrans (Prf.hyp0.eqTrans rRead.wk.eqSymm))

theorem marked_hit (q Q j τ r : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hQ : Γ ⊢[PRAAx] le two Q)
    (div : Γ ⊢[PRAAx] dvd q Q) (ht : Γ ⊢[PRAAx] lt τ Q) (hr : Γ ⊢[PRAAx] lt r Q)
    (unitLift : Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one)
    (unit : Γ ⊢[PRAAx] gcd r Q ≐ one) (minus : Γ ⊢[PRAAx] rem (r+one) q ≐ zero) :
    Γ ⊢[PRAAx] (unitMask Q τ*classOneMask q τ)*eqb (partnerAt Q j τ) r ≐
      classOneMask q j*eqb τ (preimage Q j r) := by
  let P := partnerAt Q j τ
  refine Prf.eqTrans ?_ (congrMul (.eqRefl (classOneMask q j)) (hit Q j τ r hQ ht hr))
  refine .orE (eq_or_ne P r) ?_ ?_
  · ipra_branch same with [hq,hQ,div,ht,unitLift,unit,minus]
    have targetUnit := (congrGcd same (.eqRefl Q)).eqTrans unit
    have sourceUnit := qc_unit_left (x := τ) (y := factor Q j) (Common.pos_of_two_le hQ) targetUnit
    have targetMinus := (congrAp2 remF (congrAdd same (.eqRefl one)) (.eqRefl q)).eqTrans minus
    have classes := class_one_iff q Q j τ hq hQ div ht unitLift targetMinus
    have both : (P ≐ r)::Γ ⊢[PRAAx] classOneMask q τ ≐ classOneMask q j :=
      Permutation.eqb_swap (.impI (.impI (.impE Prf.hyp1 (.impE classes.andE₂.wk.wk Prf.hyp0)))) classes.andE₁
    have mask : (P ≐ r)::Γ ⊢[PRAAx] unitMask Q τ ≐ one := eqb_of_eq sourceUnit
    ipra_rw [mask,both]
    ipra_ring
  · ipra_branch other
    have vanish := eqb_of_ne other
    exact (mul_eq_zero_of_right vanish).eqTrans (mul_eq_zero_of_right vanish).eqSymm

#print axioms marked_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPartnerMatch
