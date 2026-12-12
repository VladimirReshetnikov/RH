import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPeriodEntry

/-! The actual entry of the folded table is the finite product of
the local signed terms. The identity uses no assumptions about
the list and includes the empty product. -/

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

open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ product_canonical)
open GaussianReciprocalHorner (qmul_one_right)

variable (U V : PTm 2)

def factorBody : PTm 2 :=
  let x := fstT (var 1)
  let ij := sndT (var 1)
  weight (succ (inst2 U (var 0) x)) (succ (inst2 V (var 0) x)) (fstT ij) (sndT ij)

def coefficients (k x i j : PTm n) :=
  qprod (factorBody U V) k (pairT x (pairT i j))

ipra_subst coefficients [subst_qprod]

theorem factor_at (k x i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (factorBody U V) k (pairT x (pairT i j)) ≐
      weight (succ (inst2 U k x)) (succ (inst2 V k x)) i j := by
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT x (pairT i j)] (factorBody U V) ≐ _
  simp only [factorBody,subst_weight,PTm.subst_succ,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_weight]

theorem scan_entry (k x i j : PTm n) :
    Γ ⊢[PRAAx] observe (scan U V k x) i j ≐ coefficients U V k x i j := by
  ipra_binduct k using [subst_scan,subst_observe,subst_coefficients]
  · ipra_rw [scan_zero] using [subst_observe]
    exact (seed_entry i j).eqTrans (product_zero _ _).eqSymm
  · ipra_step [ih] using [subst_scan,subst_observe,subst_coefficients]
    ipra_rw [scan_step] using [subst_observe]
    exact (attach_entry _ _ _ _ (scan_valid U V _ _)).eqTrans
      ((qmul_congr ih (factor_at _ _ _ _ _ _).eqSymm).eqTrans (product_succ _ _ _).eqSymm)

theorem product_entry (k x : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (form (restrict U V k x m)) i j ≐ coefficients U V k x i j :=
  (merge_entry _ _ hi hj).eqTrans ((qmul_congr (scan_entry U V k x i j) (seed_entry i j)).eqTrans
    (qmul_one_right _ (product_canonical _ _ _)))

theorem matrix_at (length f : PTm 1) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i (inst1 f x))
    (hj : Γ ⊢[PRAAx] lt j (inst1 f x)) :
    Γ ⊢[PRAAx] cell (inst1 (form (program U V length f)) x) i j ≐
      coefficients U V (inst1 length x) x i j := by
  simp only [program,inst1,subst_form,subst_restrict,Syn.subst_var,Matrix.cons_val_zero]
  exact product_entry U V _ _ hi hj

#print axioms factor_at
#print axioms matrix_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
