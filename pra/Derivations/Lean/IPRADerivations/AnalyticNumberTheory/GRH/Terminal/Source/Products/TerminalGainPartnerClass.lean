import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPartnerUnit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.Core.BinderTactics

/-! A selected class-minus-one partner contributes to the class-one
family exactly at prime powers congruent to one at the base modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPartnerClass

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans' dvd_mul' dvd_of_eq' eq_of_dvd')
open TerminalOriginalPrimeGain (partnerAt)
open TerminalGainPartnerUnit (factor partner_readback factor_at_nonunit opposite)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem balanced (q a : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] dvd q (a+monus q (rem a q)) := by
  let r := rem a q
  let s := monus q r
  let k := quo a q
  have div := div_mod_at (x := a) hq
  have split := (eq_add_of_le (le_of_lt div.andE₂)).eqSymm
  have e := (congrAdd div.andE₁ (.eqRefl s)).eqTrans
    ((add_assoc (q*k) r s).eqTrans (congrAdd (.eqRefl _) split))
  exact dvd_of_eq' hq (w := succ k) (e.eqTrans (by ipra_ring))

private theorem cancel_add (q x y a : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (same : Γ ⊢[PRAAx] rem (x+a) q ≐ rem (y+a) q) :
    Γ ⊢[PRAAx] rem x q ≐ rem y q := by
  let s := monus q (rem a q)
  have z := (balanced q a hq).eqTrans (rem_zero q).eqSymm
  have read (v : PTm n) : Γ ⊢[PRAAx] rem ((v+a)+s) q ≐ rem v q :=
    (congrAp2 remF (add_assoc v a s) (.eqRefl q)).eqTrans
      ((rem_add_congr hq (.eqRefl (rem v q)) z).eqTrans (congrAp2 remF (add_zero v) (.eqRefl q)))
  exact (read x).eqSymm.eqTrans ((rem_add_congr hq same (.eqRefl (rem s q))).eqTrans (read y))

private theorem product_class (q Q j τ : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (div : Γ ⊢[PRAAx] dvd q Q) (unit : Γ ⊢[PRAAx] gcd j Q ≐ one)
    (minus : Γ ⊢[PRAAx] rem (partnerAt Q j τ+one) q ≐ zero) :
    Γ ⊢[PRAAx] rem (τ*j) q ≐ rem one q := by
  let P := partnerAt Q j τ
  let m := factor Q j
  have fromQ : Γ ⊢[PRAAx] dvd Q (j+m) := opposite Q j (Common.one_le_of_pos hQ) unit
  have fromq := dvd_trans' hq hQ div fromQ
  have divisible := dvd_mul' hq τ fromq
  have swap : Γ ⊢[PRAAx] (j+m)*τ ≐ τ*j+τ*m := by ipra_ring
  have sumZero := dvd_congr swap divisible
  have projection : Γ ⊢[PRAAx] rem P q ≐ rem (τ*m) q :=
    Division.rem_rem_of_mul (x := τ*m) hq hQ (eq_of_dvd' hq div)
  have left := (rem_add_congr hq (.eqRefl (rem (τ*j) q)) projection).eqTrans sumZero
  have right := (congrAp2 remF (add_comm one P) (.eqRefl q)).eqTrans minus
  exact cancel_add q (τ*j) one P hq (left.eqTrans right.eqSymm)

/-- Read the base class of a source point whose literal partner is
in the selected class. The unit lift holds for the computed conductor
because its extra prime factors already divide the base modulus. -/
theorem class_one_iff (q Q j τ : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hQ : Γ ⊢[PRAAx] le two Q)
    (div : Γ ⊢[PRAAx] dvd q Q) (range : Γ ⊢[PRAAx] lt τ Q)
    (unitLift : Γ ⊢[PRAAx] (rem j q ≐ rem one q) ⟶ gcd j Q ≐ one)
    (minus : Γ ⊢[PRAAx] rem (partnerAt Q j τ+one) q ≐ zero) :
    Γ ⊢[PRAAx] ((rem τ q ≐ rem one q) ⟶ (rem j q ≐ rem one q)) ⋏
      ((rem j q ≐ rem one q) ⟶ (rem τ q ≐ rem one q)) := by
  have qTwo : Γ ⊢[PRAAx] le two q := le_trans (le_succ_self two) hq
  have positive := Common.pos_of_two_le qTwo
  have positiveQ := Common.pos_of_two_le hQ
  refine .orE (eq_or_ne (gcd j Q) one) ?_ ?_
  · ipra_branch unit with [positive,positiveQ,div,minus]
    have product := product_class q Q j τ positive positiveQ div unit minus
    refine .andI (.impI ?_) (.impI ?_)
    · have replaced := rem_mul_congr (x := τ) (x' := one) positive.wk Prf.hyp0 (.eqRefl (rem j q))
      exact ((congrAp2 remF (one_mul j).eqSymm (.eqRefl q)).eqTrans replaced.eqSymm).eqTrans product.wk
    · have replaced := rem_mul_congr (y := j) (y' := one) positive.wk (.eqRefl (rem τ q)) Prf.hyp0
      exact ((congrAp2 remF (Common.mul_one_right τ).eqSymm (.eqRefl q)).eqTrans replaced.eqSymm).eqTrans product.wk
  · ipra_branch nonunit with [hq,positive,positiveQ,range,unitLift,minus]
    let P := partnerAt Q j τ
    have same : (neg (gcd j Q ≐ one))::Γ ⊢[PRAAx] P ≐ τ :=
      (congrAp2 remF ((congrMul (.eqRefl τ) (factor_at_nonunit Q j nonunit)).eqTrans (Common.mul_one_right τ))
        (.eqRefl Q)).eqTrans (Division.div_mod_of_lt positiveQ range).andE₂
    refine .andI (.impI ?_) (.impI ?_)
    · have impossible := (rem_add_congr (x := τ) (x' := one) positive.wk Prf.hyp0 (.eqRefl (rem one q))).eqSymm.eqTrans
        ((congrAp2 remF (congrAdd same.wk.eqSymm (.eqRefl one)) (.eqRefl q)).eqTrans minus.wk)
      have twoRead := (congrAp2 remF (succ_eq_add_one one) (.eqRefl q)).eqTrans impossible
      exact succ_ne_zero' _ ((Division.div_mod_of_lt positive.wk hq.wk).andE₂.eqSymm.eqTrans twoRead)
    · exact .botE _ (nonunit.wk.impE (unitLift.wk.impE Prf.hyp0))

#print axioms class_one_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPartnerClass
