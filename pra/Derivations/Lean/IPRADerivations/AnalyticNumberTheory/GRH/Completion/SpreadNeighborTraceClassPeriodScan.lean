import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPeriodData

/-! Fold an internal number of periodic factors. The proof
inducts on validity of the entire state, including both bounded
matrix properties, not on a Lean list of factors. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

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

/-- The lists store p−1 and t−1. For a prime power p^(e+1),
the second input is p^e−1. -/
def attach (x a b : PTm n) :=
  merge x (localData (succ a) (succ b)) (period x*(succ b*succ a))

ipra_subst attach [subst_merge,subst_localData,subst_period]

theorem attach_valid {x : PTm n} (a b : PTm n) (h : Γ ⊢[PRAAx] valid x) :
    Γ ⊢[PRAAx] valid (attach x a b) := by
  refine merge_valid h (local_valid (Common.one_le_succ _) (Common.one_le_succ _)) ?_
  have hz := h.andE₁
  ipra_le! with [hz]

variable (U V : PTm 2)

def combineBody : PTm 3 :=
  attach (var 1) (inst2 U (var 0) (var 2)) (inst2 V (var 0) (var 2))

def scan (k x : PTm n) := ap2 (rec2 seed (combineBody U V)) k x

ipra_subst scan

theorem scan_zero (x : PTm n) : Γ ⊢[PRAAx] scan U V zero x ≐ seed := by
  refine (rec2_zero seed (combineBody U V) x).eqTrans ?_
  simp only [subst_seed]
  exact .eqRefl _

theorem scan_step (k x : PTm n) :
    Γ ⊢[PRAAx] scan U V (succ k) x ≐ attach (scan U V k x) (inst2 U k x) (inst2 V k x) := by
  refine (rec2_succ seed (combineBody U V) k x).eqTrans ?_
  simp only [combineBody,subst_attach,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact .eqRefl _

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)

private def validSyntax (x : PTm n) : BFm n :=
  let w := period x
  let g := gram (frame x) (height x) w
  let c := cell (Syn.shift (Syn.shift (form x))) (Syn.shift (var 0)) (var 0)
  let u := GaussianTranslatedNonconstant.recode c
  let z := fstT (fstT u)
  .and (.le one w) (.and
    (.all w (.all (Syn.shift w) (.eq u (signed (fstT z) (sndT z)))))
    (.all w (.all (Syn.shift w) (.eq c (cell (Syn.shift (Syn.shift g)) (Syn.shift (var 0)) (var 0))))))

theorem scan_valid (k x : PTm n) : Γ ⊢[PRAAx] valid (scan U V k x) := by
  ipra_binduct k (validSyntax (scan U V (var 0) (Syn.shift x))) using [subst_valid,subst_scan]
  · ipra_rw [scan_zero] using [subst_valid]
    exact seed_valid
  · ipra_step [ih] using [subst_valid,subst_scan]
    ipra_rw [scan_step] using [subst_valid]
    exact attach_valid _ _ ih

#print axioms scan_step
#print axioms scan_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
