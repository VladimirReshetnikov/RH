import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPeriodLattice

/-! At equal exponents the computed cyclotomic coefficient is
the product of p^e(p−1) over the local data. This gives the
expected diagonal for comparison with the input width. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open SourceCoefficientReductionSignedScalar (signed_one)

variable (P E : PTm 2)

def degree (k x : PTm n) := ap2 (prodF (pw P E*pred P)) k x

ipra_subst degree

theorem degree_step (k x : PTm n) :
    Γ ⊢[PRAAx] degree P E (succ k) x ≐ degree P E k x * (pw (inst2 P k x) (inst2 E k x) * pred (inst2 P k x)) := by
  refine (prod_succ _ _ _).eqTrans ?_
  simp only [inst2,pw,subst_ap2,PTm.subst_mul,PTm.subst_pred]
  exact .eqRefl _

theorem ramanujan_self (i e : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] ramanujanFactor p e i i ≐ signed (pw p e * pred p) zero := by
  unfold ramanujanFactor
  dsimp only
  ipra_rw [eqb_of_eq (.eqRefl (rem i (pw p (succ e)))),eqb_of_eq (.eqRefl (rem i (pw p e))),pw_succ]
    using [subst_signed]
  exact signed_congr (by ipra_lc 𝔞 (pw p e)*natEq (Common.pos_of_two_le hp))

theorem diagonal_value (k x i : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶ le two (inst2 P (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ramanujan P E k x i i ≐ signed (degree P E k x) zero := by
  ipra_binduct_upto k using [subst_ramanujan,subst_degree,subst_signed]
  · refine (ramanujan_zero _ _ _ _ _).eqTrans
      (signed_one.eqSymm.eqTrans (signed_congr_parts (prod_zero _ _).eqSymm (.eqRefl _)))
  · ipra_step [ih,ht] using [subst_ramanujan,subst_degree,subst_signed]
    have hp := h.allOpen.wk2.impE ht
    refine (ramanujan_succ _ _ _ _ _ _ hp).eqTrans ((qmul_congr ih (ramanujan_self _ _ hp)).eqTrans
      ((SpreadNeighborDeterminantScaling.natural_mul _ _).eqTrans ?_))
    exact signed_congr_parts (degree_step P E _ _).eqSymm (.eqRefl _)

#print axioms diagonal_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
