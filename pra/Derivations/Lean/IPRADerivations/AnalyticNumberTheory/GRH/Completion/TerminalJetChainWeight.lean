import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainFinite

/-! Charge each direction row by a power of the same scalar. The
factor on a table is the scalar to its weighted sum of entries. -/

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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarPowerGaussianEmbedding (power power_zero subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charged (M M' C b c t : PTm n) := Fm.all (lt (var 0) (Syn.shift t) ⟶
  entry (Syn.shift M') (var 0) ≐
    multiply (power (Syn.shift c) (entry (Syn.shift C) (quo (var 0) (Syn.shift b))))
      (entry (Syn.shift M) (var 0)))
ipra_subst charged [Syn.subst_shift,Syn.shift_subst]

def exponent (C b v w k : PTm n) := entry C (quo k b)*digit v w k
ipra_subst exponent
private def rawExp : PTm 5 := exponent (var 1) (var 2) (var 3) (var 4) (var 0)
def expBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 3 (var 1))) rawExp

theorem exp_at (C b v w k : PTm n) :
    Γ ⊢[PRAAx] inst2 expBody k (pairT C (data b v w)) ≐ exponent C b v w k := by
  refine (subst_pairVector_eq (k := 3) rawExp k ![C,b,v,w]).eqTrans ?_
  unfold rawExp
  rw [subst_exponent]
  simp only [Syn.subst_var]
  exact .eqRefl _

def cellSum (C b v w t : PTm n) := ap2 (sumF expBody) t (pairT C (data b v w))
ipra_subst cellSum

theorem cell_step (C b v w t : PTm n) :
    Γ ⊢[PRAAx] cellSum C b v w (succ t) ≐ cellSum C b v w t + exponent C b v w t :=
  (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) (exp_at _ _ _ _ _))

private theorem exp_congr (c : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] power c x ≐ power c y := congrAp2 _ h (.eqRefl c)

private theorem change_entry (x x' c i j : PTm n) (h : Γ ⊢[PRAAx] x' ≐ multiply (power c i) x) :
    Γ ⊢[PRAAx] dividedPower x' j ≐ multiply (power c (i*j)) (dividedPower x j) :=
  (multiply_congr (congrAp2 _ (.eqRefl j) h) (.eqRefl _)).eqTrans (divided_scale _ _ _ _)

theorem weight_charge (M M' C b c v w t : PTm n)
    (h : Γ ⊢[PRAAx] charged M M' C b c t) :
    Γ ⊢[PRAAx] weight M' v w t ≐ multiply (power c (cellSum C b v w t)) (weight M v w t) := by
  ipra_induct_upto t using [subst_weight,subst_multiply,subst_power,subst_cellSum]
  · refine (weight_zero _ _ _).eqTrans (one_squared.eqSymm.eqTrans ?_)
    exact (multiply_congr ((exp_congr _ (sum_zero _ _)).eqTrans (power_zero _))
      (weight_zero _ _ _)).eqSymm
  · ipra_step [ih,hi] using [subst_weight,subst_multiply,subst_power,subst_cellSum]
    have e := h.allOpen.wk.wk.impE hi
    refine (weight_succ _ _ _ _).eqTrans ?_
    refine (multiply_congr ih (change_entry _ _ _ _ _ e)).eqTrans ?_
    refine (shuffle _ _ _ _).eqTrans ?_
    exact (multiply_congr ((exp_congr _ (cell_step _ _ _ _ _)).eqTrans (joined _ _ _))
      (weight_succ _ _ _ _)).eqSymm

#print axioms exp_at
#print axioms cell_step
#print axioms weight_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
