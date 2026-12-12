import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPeriodMetric

/-! Read any integer exponent pair before the final restriction.
The local signed pattern checks equality modulo pt and equality
modulo t. A merged observation multiplies the two factors. -/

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

open GaussianRationalSyntheticDivision (qone)
open SpreadNeighborKronecker (inner dyadic diagonal)

def observe (z i j : PTm n) := cell (form z) (rem i (period z)) (rem j (period z))

def weight (p t i j : PTm n) :=
  signed (p*t*eqb (rem i (t*p)) (rem j (t*p))) (t*eqb (rem i t) (rem j t))

ipra_subst observe [subst_cell,subst_period,subst_form]
ipra_subst weight [subst_signed]

theorem at_store (w h C X i j : PTm n) :
    Γ ⊢[PRAAx] observe (store w h C X) i j ≐ cell C (rem i w) (rem j w) := by
  unfold observe
  ipra_rw [form_at,period_at] using [subst_cell]

theorem seed_entry (i j : PTm n) : Γ ⊢[PRAAx] observe seed i j ≐ qone := by
  have g : Γ ⊢[PRAAx] rem i one ≐ rem j one := le_antisymm
    (le_trans (Common.le_of_lt_succ (inner i (le_refl one))) (zero_le _))
    (le_trans (Common.le_of_lt_succ (inner j (le_refl one))) (zero_le _))
  exact (at_store _ _ _ _ _ _).eqTrans
    ((diagonal (inner i (le_refl one)) (inner j (le_refl one))).eqTrans
      ((sel_one (eqb_of_eq g)).eqTrans GaussianRationalNaturalScale.natural_point_one))

theorem local_entry (i j : PTm n) (hp : Γ ⊢[PRAAx] le one p) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] observe (localData p t) i j ≐ weight p t i j := by
  have h : Γ ⊢[PRAAx] le one (t*p) :=
    le_trans hp (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ ht))
  refine (at_store _ _ _ _ _ _).eqTrans ((periodic_at ht (inner i h) (inner j h)).eqTrans ?_)
  have e (x : PTm n) : Γ ⊢[PRAAx] rem (rem x (t*p)) t ≐ rem x t :=
    Division.rem_rem_of_mul (Common.pos_of_one_le ht) (Common.pos_of_one_le h) (.eqRefl _)
  unfold weight
  ipra_rw [e i,e j] using [subst_signed]

theorem merge_entry (x y : PTm n) (hi : Γ ⊢[PRAAx] lt i t) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (form (merge x y t)) i j ≐ qmul (observe x i j) (observe y i j) := by
  unfold merge
  ipra_rw [form_at] using [subst_cell]
  exact combined_at _ _ _ _ hi hj

theorem attach_entry {x : PTm n} (a b i j : PTm n) (u : Γ ⊢[PRAAx] valid x) :
    Γ ⊢[PRAAx] observe (attach x a b) i j ≐ qmul (observe x i j) (weight (succ a) (succ b) i j) := by
  let M := period x*(succ b*succ a)
  have z : Γ ⊢[PRAAx] period (attach x a b) ≐ M := period_at _ _ _ _
  have h := le_congr (.eqRefl _) z (attach_valid a b u).andE₁
  have l (r : PTm n) : Γ ⊢[PRAAx] rem (rem r M) (period x) ≐ rem r (period x) :=
    Division.rem_rem_of_mul (Common.pos_of_one_le u.andE₁) (Common.pos_of_one_le h) (.eqRefl _)
  have v := local_valid (Γ := Γ) (Common.one_le_succ a) (Common.one_le_succ b)
  have d : Γ ⊢[PRAAx] period (localData (succ a) (succ b)) ≐ succ b*succ a := period_at _ _ _ _
  have r (s : PTm n) : Γ ⊢[PRAAx] rem (rem s M) (period (localData (succ a) (succ b))) ≐
      rem s (period (localData (succ a) (succ b))) :=
    Division.rem_rem_of_mul (Common.pos_of_one_le v.andE₁) (Common.pos_of_one_le h)
      ((mul_comm _ _).eqTrans (congrMul d.eqSymm (.eqRefl _)))
  unfold observe
  ipra_rw [z] using [subst_cell]
  refine (merge_entry x (localData (succ a) (succ b)) (inner i h) (inner j h)).eqTrans
    (Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (local_entry _ _ (Common.one_le_succ _) (Common.one_le_succ _))))
  unfold observe
  ipra_rw [l i,l j,r i,r j] using [subst_qmul,subst_cell]

#print axioms seed_entry
#print axioms local_entry
#print axioms attach_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
