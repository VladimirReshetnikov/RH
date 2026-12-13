import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetImage

/-! A padded source table may be wider than the range of distinct
radix words. Remove zero kernel weights before transposing the matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalAlgebra (multiply_congr add_congr)
open TerminalJetExponential (multiply_zero_left add_zero_right)
open TerminalJetChain (multiply_at)
open RationalFiniteSum (sum sum_succ sum_well_formed subst_sum)
open RationalSumSegments (sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vanishesAfter (R : PTm 2) (K J x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ le (Syn.shift K) (var 0) ⟶
    inst2 R (var 0) (Syn.shift x) ≐ scalarZero)
ipra_subst vanishesAfter [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_scalarZero]

theorem vanish_term (R : PTm 2) (K J x j : PTm n) (h : Γ ⊢[PRAAx] vanishesAfter R K J x)
    (hj : Γ ⊢[PRAAx] lt j J) (hk : Γ ⊢[PRAAx] le K j) :
    Γ ⊢[PRAAx] inst2 R j x ≐ scalarZero := by
  ipra_elim h at j with [hj,hk] using [vanishesAfter,subst_inst2,subst_scalarZero]

theorem trim_pairing_prefix (R F : PTm 2) (K J x t : PTm n)
    (h : Γ ⊢[PRAAx] vanishesAfter R K J x) (ht : Γ ⊢[PRAAx] le (K+t) J) :
    Γ ⊢[PRAAx] TerminalJetChain.pairing R F (K+t) x ≐ TerminalJetChain.pairing R F K x := by
  unfold TerminalJetChain.pairing
  ipra_induct_upto t using [subst_sum]
  · exact sum_congr _ (add_zero _) (.eqRefl _)
  · ipra_step [ih,hi] with [h,ht] using [subst_sum,subst_vanishesAfter]
    refine (sum_congr _ (add_succ _ _) (.eqRefl _)).eqTrans ?_
    refine (RationalFiniteSum.sum_succ _ _ _).eqTrans ?_
    refine (RationalAlgebra.add_congr (.eqRefl _) ?_).eqTrans ((TerminalJetExponential.add_zero_right _ (sum_well_formed _ _ _)).eqTrans ih)
    change _ ⊢[PRAAx] inst2 (RationalArithmetic.multiply R F) _ _ ≐ _
    rw [TerminalJetChain.multiply_at]
    refine (multiply_congr (vanish_term R _ _ _ _ h ?_ (le_add_right _ _))
      (.eqRefl _)).eqTrans (multiply_zero_left _)
    ipra_le sl hi + sl ht

theorem trim_pairing (R F : PTm 2) (K J x : PTm n)
    (h : Γ ⊢[PRAAx] vanishesAfter R K J x) (hk : Γ ⊢[PRAAx] le K J) :
    Γ ⊢[PRAAx] TerminalJetChain.pairing R F J x ≐ TerminalJetChain.pairing R F K x :=
  (sum_congr _ (eq_add_of_le hk) (.eqRefl _)).eqTrans
    (trim_pairing_prefix _ _ _ _ _ _ h (le_congr (eq_add_of_le hk) (.eqRefl _) (le_refl _)))

#print axioms vanish_term
#print axioms trim_pairing_prefix
#print axioms trim_pairing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
