import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReciprocalScale

/-! Append one fixed trace summand to a scaled leading form.
The two off-diagonal rectangles are zero. Canonically reading
the last block permits comparison between any two complements. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAssembledForm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical recode_congr subst_recode)
open GaussianScalarDeterminantLastRowProduct (cell_congr)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborPadding (flag_off block subst_mixed agree)
open SpreadNeighborTraceScale (scaled)
open SpreadNeighborRepeatedTrace (lastBlock)
open SpreadNeighborIdentity (normal subst_normal)
open SpreadNeighborSplitForm (compatible)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y C M N m i j s : PTm n}

def data (X C s M : PTm n) := pairT X (pairT C (pairT s M))

def value (X C s M i j : PTm n) :=
  let a := eqb (monus (succ i) M) zero
  let b := eqb (monus (succ j) M) zero
  sel a (sel b (qmul s (cell X i j)) qzero)
    (sel b qzero (recode (cell C (monus i M) (monus j M))))

def body : PTm 2 :=
  let z := sndT (var 1)
  let w := sndT (sndT z)
  value (fstT z) (fstT (sndT z)) (fstT w) (sndT w) (fstT (var 1)) (var 0)

def append (X C s M N : PTm n) := table body N (data X C s M)

ipra_subst data
ipra_subst value [sel,subst_recode,subst_cell,subst_qmul,subst_qzero]
ipra_subst append [subst_data,subst_table]

theorem read (X C s M : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (append X C s M N) i j ≐ value X C s M i j := by
  refine (at_cell body _ hi hj).eqTrans ?_
  ipra_eval [body,data,subst_value]

theorem leading (X C s : PTm n) (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] scaled (append X C s M N) X s M := by
  ipra_enter [hi,hj] with [h] using [subst_append,subst_cell,subst_qmul]
  exact (read _ _ _ _ (le_trans hi h) (le_trans hj h)).eqTrans
    ((sel_one (eqb_of_eq hi)).eqTrans (sel_one (eqb_of_eq hj)))

theorem blocks (X C s : PTm n) (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] block (append X C s M N) (append X C s M N) M N := by
  refine .andI ?_ ?_
  · ipra_enter [hi,hj] using [subst_append,subst_cell]
    exact .eqRefl _
  · ipra_enter [hi,hj,e] with [h] using [subst_append,subst_mixed]
    have a := le_trans hi h
    exact .andI ((read _ _ _ _ a hj).eqTrans
      ((sel_one (eqb_of_eq hi)).eqTrans (sel_zero (flag_off e))))
      ((read _ _ _ _ hj a).eqTrans ((sel_zero (flag_off e)).eqTrans (sel_one (eqb_of_eq hi))))

theorem last (X C s : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (a : Γ ⊢[PRAAx] le M i) (b : Γ ⊢[PRAAx] le M j) :
    Γ ⊢[PRAAx] cell (append X C s M N) i j ≐ recode (cell C (monus i M) (monus j M)) :=
  (read _ _ _ _ hi hj).eqTrans ((sel_zero (flag_off a)).eqTrans (sel_zero (flag_off b)))

private theorem offset (e : Γ ⊢[PRAAx] N ≐ M+m) (h : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (M+i) N := lt_congr (.eqRefl _) e.eqSymm (by ipra_le sl h)

theorem tail (X s : PTm n) (e : Γ ⊢[PRAAx] N ≐ M+m) (hc : Γ ⊢[PRAAx] normal C m) :
    Γ ⊢[PRAAx] lastBlock (append X C s M N) C M m := by
  ipra_enter [hi,hj] with [e,hc] using [subst_append,subst_normal,subst_cell]
  have a := offset e hi
  have b := offset e hj
  exact (last _ _ _ a b (le_add_right _ _) (le_add_right _ _)).eqTrans
    ((recode_congr (cell_congr (.eqRefl _) (Common.monus_of_eq (.eqRefl _))
      (Common.monus_of_eq (.eqRefl _)))).eqTrans (SpreadNeighborIdentity.entry hc hi hj))

theorem layout (X Y C s : PTm n) (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] compatible X Y (append X C s M N) (append Y C s M N) s M N := by
  refine .andI (blocks _ _ _ h) (.andI (blocks _ _ _ h)
    (.andI ?_ (.andI (leading _ _ _ h) (leading _ _ _ h))))
  ipra_enter [hi,a,hj,b] using [subst_append,subst_cell,subst_recode]
  exact (recode_congr (last _ _ _ hi hj a b)).eqTrans ((recode_eq _ (recode_canonical _)).eqTrans
    (last _ _ _ hi hj a b).eqSymm)

#print axioms layout
#print axioms tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAssembledForm
