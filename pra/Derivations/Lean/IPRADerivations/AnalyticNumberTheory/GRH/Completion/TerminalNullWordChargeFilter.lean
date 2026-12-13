import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordChargeRecord

/-! Retain a rational term only within the degree bound and at its
specified output index. Either failed test gives the encoded zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalArithmetic (select subst_select select_zero select_one)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

def onTarget (d k j i z : PTm n) :=
  select (eqb (monus k d) zero * eqb i j) scalarZero z
ipra_subst onTarget [subst_select,subst_eqb,subst_scalarZero]

theorem onTarget_hit (d k j i z : PTm n)
    (hle : Γ ⊢[PRAAx] le k d) (heq : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] onTarget d k j i z ≐ z :=
  select_one _ _ _ ((congrMul (eqb_of_eq hle) (eqb_of_eq heq)).eqTrans (one_mul _))

theorem onTarget_degree_miss (d k j i z : PTm n) (h : Γ ⊢[PRAAx] neg (le k d)) :
    Γ ⊢[PRAAx] onTarget d k j i z ≐ scalarZero :=
  select_zero _ _ _ (mul_eq_zero_of_left (eqb_of_ne h))

theorem onTarget_index_miss (d k j i z : PTm n) (h : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] onTarget d k j i z ≐ scalarZero :=
  select_zero _ _ _ ((congrMul (.eqRefl _) (eqb_of_ne h)).eqTrans (mul_zero _))

#print axioms onTarget_hit
#print axioms onTarget_degree_miss
#print axioms onTarget_index_miss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
