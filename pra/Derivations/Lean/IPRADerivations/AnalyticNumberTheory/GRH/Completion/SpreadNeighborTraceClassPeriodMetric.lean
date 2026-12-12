import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPeriodScan

/-! Specialize the accumulated period to the width requested by
the ordinary dimension estimate. The final factor is the one
by one identity, so this also handles the empty list. -/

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

open SpreadNeighborIntegral (integral subst_integral)
variable (U V : PTm 2)

def restrict (k x f : PTm n) := merge (scan U V k x) seed f

ipra_subst restrict [subst_merge,subst_scan,subst_seed]

theorem metric (k x : PTm n) (hf : Γ ⊢[PRAAx] le one m) :
    let z := restrict U V k x m
    Γ ⊢[PRAAx] integral (form z) m ⋏
      same (form z) (gram (frame z) (height z) m) m m := by
  intro z
  have g : Γ ⊢[PRAAx] period z ≐ m := period_at _ _ _ _
  have h : Γ ⊢[PRAAx] valid z := merge_valid (scan_valid _ _ _ _) seed_valid hf
  unfold valid at h
  ipra_rw [g] at h using [subst_integral,subst_same,subst_gram]
  exact h.andE₂

def program (length f : PTm 1) := restrict U V length (var 0) f

theorem at_input (length f : PTm 1) (x : PTm n)
    (hf : Γ ⊢[PRAAx] le one (inst1 f x)) :
    let z := program U V length f
    let F := inst1 f x
    Γ ⊢[PRAAx] integral (inst1 (form z) x) F ⋏
      same (inst1 (form z) x) (gram (inst1 (frame z) x) (inst1 (height z) x) F) F F := by
  dsimp only [program]
  simp only [inst1,subst_form,subst_frame,subst_height,subst_restrict,Syn.subst_var,Matrix.cons_val_zero]
  exact metric U V (inst1 length x) x hf

#print axioms at_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
