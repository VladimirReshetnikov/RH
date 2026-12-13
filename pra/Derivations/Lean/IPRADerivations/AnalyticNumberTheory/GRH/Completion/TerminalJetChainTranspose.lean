import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainScaling

/-! A polynomial supported on one charge has an exact scaling law
under the transpose substitution of a row-scaled matrix. -/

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
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalSumLinearity (scaled_term sum_homogeneous)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open GaussianRationalFubini (column_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (A B : PTm 2) (a b M M' v : PTm 1) (V : ZB)

def singleCharge (C N y w : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  ZT.eq (V.val (var 0) (Syn.shift y)) (ZT.ofNat zero) ⋎
    charge (Syn.shift C) (inst2 A (var 0) (Syn.shift y)) (inst1 a (Syn.shift y)) ≐ Syn.shift w)

theorem transpose_term (C c i j y w : PTm n)
    (hb : Γ ⊢[PRAAx] inst1 b y ≐ succ (PTm.pred (inst1 b y)))
    (h : Γ ⊢[PRAAx] charged (inst1 M y) (inst1 M' y) C (inst1 b y) c (inst1 a y*inst1 b y))
    (hc : Γ ⊢[PRAAx] ZT.eq (V.val i y) (ZT.ofNat zero) ⋎
      charge C (inst2 A i y) (inst1 a y) ≐ w) :
    Γ ⊢[PRAAx] inst3 (first (polynomial A a V) (transfer A B a b M' v)) i j y ≐
      multiply (power c w) (inst3 (first (polynomial A a V) (transfer A B a b M v)) i j y) := by
  rw [first_at,first_at,transfer_at,transfer_at]
  ipra_cases hc as [z,e] with [hb,h]
  · have l := polynomial_zero A a V _ _ z
    refine (multiply_congr l (.eqRefl _)).eqTrans ((multiply_zero_left _).eqTrans ?_)
    exact ((multiply_congr (.eqRefl _) ((multiply_congr l (.eqRefl _)).eqTrans
      (multiply_zero_left _))).eqTrans (multiply_zero_right _)).eqSymm
  · refine (multiply_congr (.eqRefl _) (kernel_scale _ _ _ _ _ _ _ _ _ hb h)).eqTrans ?_
    refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
    refine (multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans ?_
    exact (multiply_associative _ _ _).eqTrans
      (multiply_congr (congrAp2 _ e (.eqRefl _)) (.eqRefl _))

theorem transpose_charge (C c N j y w : PTm n)
    (hb : Γ ⊢[PRAAx] inst1 b y ≐ succ (PTm.pred (inst1 b y)))
    (h : Γ ⊢[PRAAx] charged (inst1 M y) (inst1 M' y) C (inst1 b y) c (inst1 a y*inst1 b y))
    (hc : Γ ⊢[PRAAx] singleCharge A a V C N y w) :
    Γ ⊢[PRAAx] column (first (polynomial A a V) (transfer A B a b M' v)) j N y ≐
      multiply (power c w) (column (first (polynomial A a V) (transfer A B a b M v)) j N y) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] with [hb,h] using [subst_charged,subst_inst1,subst_pairT,subst_power,PTm.subst_pred]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  refine (transpose_term A B a b M M' v V _ _ _ _ _ _ hb h (hc.allOpen.wk.impE hi)).eqTrans ?_
  exact (multiply_congr (.eqRefl _) (column_entry _ _ _ _).eqSymm).eqTrans
    (scaled_term _ _ _ _).eqSymm

#print axioms transpose_term
#print axioms transpose_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
