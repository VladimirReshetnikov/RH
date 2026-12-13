import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexStatic

/-! Extract the actual p^w charge from the polynomial comparison. The
remaining comparison has zero charge and the unscaled direction matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open Primes (prime)
open RationalPrimeValuation (ratio subst_ratio)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem charge_factor (p D d r w U : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (power (ratio p one zero) w) (scale p D d r zero U) ≐
      scale p D d r w U := by
  unfold scale
  refine (multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr ?_ (.eqRefl _))
  refine (multiply_congr (TerminalIndexSplit.ratio_power _ _ _ hp) (.eqRefl _)).eqTrans ?_
  refine (TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_
  ipra_rw [Common.mul_one_right w,add_zero (quo (d+r) D),zero_add (zero : PTm n),add_comm w _]
    using [subst_ratio]

variable (A B : PTm 2) (a b M M' v : PTm 1) (V : ZB) (Q : PTm 2)

private theorem subst_valueZ {l : ℕ} (σ : Fin n → PTm l) (W : ZB) (i y : PTm n) :
    (W.val i y).subst σ = W.val (Syn.subst σ i) (Syn.subst σ y) := by
  simp only [ZT.subst,ZB.val,subst_inst2]

ipra_subst singleCharge [subst_valueZ,Syn.subst_shift,Syn.shift_subst]

theorem compare_charged (C p D d r w U N J y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] inst1 b y ≐ succ (PTm.pred (inst1 b y)))
    (h : Γ ⊢[PRAAx] charged (inst1 M y) (inst1 M' y) C (inst1 b y)
      (ratio p one zero) (inst1 a y*inst1 b y))
    (hc : Γ ⊢[PRAAx] singleCharge A a V C N y w)
    (old : Γ ⊢[PRAAx] comparePolynomial A B a b M v V Q d N J y (scale p D d r zero U)) :
    Γ ⊢[PRAAx] comparePolynomial A B a b M' v V Q d N J y (scale p D d r w U) := by
  have eq := charge_factor p D d r w U hp
  unfold comparePolynomial
  ipra_enter [hj,hg] with [eq,hb,h,hc] using [subst_inst1,subst_charged,subst_power,subst_ratio,
    PTm.subst_pred,subst_singleCharge,subst_multiply,subst_scale]
  refine (transpose_charge A B a b M M' v V _ _ _ _ _ _ hb h hc).eqTrans ?_
  have o := (old.allOpen.wk.wk.impE hj).impE hg
  simp only [Syn.shift,subst_scale,PTm.subst_zero] at o
  refine (multiply_congr (.eqRefl _) o).eqTrans ?_
  exact (multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr eq (.eqRefl _))

#print axioms charge_factor
#print axioms compare_charged

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
