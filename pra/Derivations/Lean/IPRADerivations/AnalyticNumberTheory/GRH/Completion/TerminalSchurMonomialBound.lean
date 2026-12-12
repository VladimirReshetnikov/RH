import IPRADerivations.DiophantineNumberTheory.KroneckerBinomialTail
import IPRADerivations.Combinatorics.BinomialIdentities
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SumTactics

/-! The monomial in the Schur growth bound is bounded by one
multinomial term of the exponential series of the total squared mass. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurMonomialBound

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open LeanProofs.IPRA.DiophantineNumberTheory.KroneckerBinomialTail (binom_term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two-factor inequality after clearing the binomial denominator. -/
theorem pair (X Y k l : PTm n) :
    Γ ⊢[PRAAx] le (fact (k+l)*pw X k*pw Y l) (fact k*fact l*pw (X+Y) (k+l)) := by
  have hk : Γ ⊢[PRAAx] le k (k+l) := le_add_right _ _
  have rem : Γ ⊢[PRAAx] monus (k+l) k ≐ l :=
    (congrMonus (add_comm k l) (zero_add k).eqSymm).eqTrans
      ((monus_add_add l zero k).eqTrans (monus_zero _))
  have coeff : Γ ⊢[PRAAx] gb (k+l) k ≐ binom (k+l) k :=
    (congrMul (LeanProofs.IPRA.Combinatorics.Stirling.gle_of_le hk) (.eqRefl _)).eqTrans (one_mul _)
  have split : Γ ⊢[PRAAx] fact (k+l) ≐ (fact k*fact l)*gb (k+l) k := by
    refine (binom_eq hk).eqTrans (congrMul ?_ coeff.eqSymm)
    exact congrMul (.eqRefl _) (congrAp2 factF rem (.eqRefl _))
  refine le_congr ?_ (.eqRefl _) (mul_le_mul_left (fact k*fact l) (binom_term X Y hk))
  have right := congrMul (Prf.eqRefl (Γ := Γ) (fact k*fact l*(gb (k+l) k*pw X k)))
    (congrAp2 powF rem (.eqRefl Y))
  ipra_lc natEq right -natEq (congrMul split (Prf.eqRefl (Γ := Γ) (pw X k*pw Y l)))

private theorem append (P F X Y k l : PTm n) (old : Γ ⊢[PRAAx] le (P*fact k) (F*pw X k)) :
    Γ ⊢[PRAAx] le (P*pw Y l*fact (k+l)) (F*fact l*pw (X+Y) (k+l)) := by
  let H := pw X k
  let A := P*pw Y l*fact (k+l)
  let B := F*fact l*pw (X+Y) (k+l)
  refine .orE (eq_or_ne H zero) ?_ ?_
  · ipra_branch isZero with [old]
    have small := le_congr (.eqRefl _) (mul_eq_zero_of_right (a := F) isZero) old
    have pos : ((H ≐ zero)::Γ) ⊢[PRAAx] le one (fact k) := OrderTactics.factF_one_le _ _
    have p0 := le_trans (le_congr (Common.mul_one_right P) (.eqRefl _) (mul_le_mul_left P pos)) small
    have zeroP : _ ⊢[PRAAx] P ≐ zero := (le_antisymm p0 (zero_le _))
    have zeroA : _ ⊢[PRAAx] A ≐ zero := mul_eq_zero_of_left (mul_eq_zero_of_left zeroP)
    exact le_congr zeroA.eqSymm (.eqRefl _) (zero_le B)
  · ipra_branch nonzero with [old]
    have cap := mul_le_mul_left P (pair (Γ := neg (H ≐ zero)::Γ) X Y k l)
    have paid := mul_le_mul_right (fact l*pw (X+Y) (k+l)) old
    apply Common.mul_cancel_le (OrderTactics.one_le_of_ne_zero nonzero)
    ipra_le! with [cap,paid] using [H,A,B]

def powers (f d : PTm 2) : PTm 2 := pw f d
def factorials (d : PTm 2) : PTm 2 := fact d

/-- The entire product of powers is one cleared multinomial term of
`(∑ fᵢ)^(∑ dᵢ)`, including zero rows and the empty product. -/
theorem finite (f d : PTm 2) (N x : PTm n) :
    let D := ap2 (sumF d) N x
    let S := ap2 (sumF f) N x
    Γ ⊢[PRAAx] le (ap2 (prodF (powers f d)) N x*fact D)
      (ap2 (prodF (factorials d)) N x*pw S D) := by
  intro D S
  dsimp only [D,S]
  ipra_induct_upto N using [fact,pw,subst_ap2]
  · have ld := (congrAp2 factF (sum_zero (Γ := Γ) d x) (.eqRefl zero)).eqTrans (fact_zero zero)
    have power : Γ ⊢[PRAAx] pw (ap2 (sumF f) zero x) (ap2 (sumF d) zero x) ≐ one :=
      (congrAp2 powF (sum_zero d x) (.eqRefl _)).eqTrans (pw_zero _)
    have left := (congrMul (prod_zero (powers f d) x) ld).eqTrans (one_mul one)
    have right := (congrMul (prod_zero (factorials d) x) power).eqTrans (one_mul one)
    exact le_congr left.eqSymm right.eqSymm (le_refl one)
  ·
    let j : PTm (n+1) := var 0
    let y := Syn.shift x
    let k := ap2 (sumF d) j y
    let X := ap2 (sumF f) j y
    let l := inst2 d j y
    let Y := inst2 f j y
    let P := ap2 (prodF (powers f d)) j y
    let F := ap2 (prodF (factorials d)) j y
    let Δ := lt j (Syn.shift N) :: le (P*fact k) (F*pw X k) :: Γ.map Fm.shift
    have step := append P F X Y k l (Prf.hyp1 : Δ ⊢[PRAAx] le (P*fact k) (F*pw X k))
    have p : Δ ⊢[PRAAx] inst2 (powers f d) j y ≐ pw Y l := by
      simp only [powers,inst2,pw,subst_ap2,Y,l]
      exact .eqRefl _
    have q : Δ ⊢[PRAAx] inst2 (factorials d) j y ≐ fact l := by
      simp only [factorials,inst2,fact,subst_ap2,PTm.subst_zero,l]
      exact .eqRefl _
    have sumD := sum_succ (Γ := Δ) d j y
    have sumX := sum_succ (Γ := Δ) f j y
    exact le_congr (congrMul ((prod_succ _ j y).eqTrans (congrMul (.eqRefl P) p))
      (congrAp2 factF sumD (.eqRefl _))).eqSymm
      (congrMul ((prod_succ _ j y).eqTrans (congrMul (.eqRefl F) q))
        (congrAp2 powF sumD sumX)).eqSymm step

#print axioms finite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurMonomialBound
