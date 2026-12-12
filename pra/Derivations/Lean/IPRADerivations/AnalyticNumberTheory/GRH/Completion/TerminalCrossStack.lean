import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortNorm

/-! A single rational polynomial row in each block, with the one by
one identity as filling map. The left table conjugates its observations
before stacking, so that its adjoint reads the original polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point subst_point point_canonical point_congr point_involution_canonical)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalHorner (qmul canonical horner_canonical)
open GaussianRationalMatrixFiniteSums (scalar_dot_zero scalar_dot_succ)
open GaussianRationalMonicReduction (singleton singleton_lookup subst_singleton)
open GaussianRationalNaturalScale (natural_point_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_one_right qadd_commutative qadd_zero_right)
open TerminalCrossPolynomial (value subst_value)
open TerminalRowWeightedGram (weightedAdjoint weighted_adjoint_at subst_weightedAdjoint)
open TerminalSourceShortNorm (stackedRows stacked_row_at subst_stackedRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def identity : PTm n := singleton (singleton qone)
def wrapBody : PTm 2 := singleton (entry (var 1) (var 0))
def wrap (X h : PTm n) := sequence wrapBody h X

def adjust (left : Bool) (q : PTm n) := if left then point q else q

def body (left : Bool) : PTm 3 :=
  let x := var 2
  adjust left (value (cell (fstT x) (var 0) (var 1)) (fstT (sndT x)) (sndT (sndT x)))

def rows (left : Bool) (P d h k z : PTm n) := table (body left) h k (pairT P (pairT d z))
def block (left : Bool) (P d h k z : PTm n) := wrap (rows left P d h k z) h
def stack (left : Bool) (P d h k z : PTm n) := stackedRows identity (block left P d h k z) h one one k
def adjoint (P d h k z : PTm n) :=
  weightedAdjoint (one : PTm 2) (stack true P d h k z) (one*h) k zero

ipra_subst identity [subst_singleton,GaussianRationalSyntheticDivision.subst_qone]
ipra_subst wrap [Foundations.MasterCertificate.subst_sequence]
ipra_subst rows [subst_table]
ipra_subst block [subst_wrap,subst_rows]
ipra_subst stack [subst_stackedRows,subst_identity,subst_block]
ipra_subst adjoint [subst_weightedAdjoint,subst_stack]

theorem wrap_at (X h t : PTm n) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] entry (entry (wrap X h) t) zero ≐ entry X t := by
  have read : Γ ⊢[PRAAx] entry (wrap X h) t ≐ singleton (entry X t) := by
    simpa only [wrap,wrapBody,inst2,subst_singleton,subst_entry,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one] using sequence_decode (x := X) wrapBody ht
  exact (entry_congr read (.eqRefl _)).eqTrans (singleton_lookup _)

private theorem left_one (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul qone x ≐ x :=
  (qmul_commutative _ _).eqTrans (qmul_one_right _ hx)

theorem unwrap (X h k t j : PTm n) (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j k)
    (hx : Γ ⊢[PRAAx] canonical (cell X t j)) :
    Γ ⊢[PRAAx] cell (stackedRows identity (wrap X h) h one one k) t j ≐ cell X t j := by
  have unit : Γ ⊢[PRAAx] cell identity zero zero ≐ qone :=
    (entry_congr (singleton_lookup _) (.eqRefl _)).eqTrans (singleton_lookup _)
  have row := stacked_row_at identity (wrap X h) h one one k t zero j (le_refl one) ht (le_refl one) hj
  refine (GaussianScalarColumnSelection.cell_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)).eqTrans (row.eqTrans ?_)
  refine (right_map_cell identity (entry (wrap X h) t) one one k zero j (le_refl one) hj).eqTrans
    ((scalar_dot_succ _ _ zero _ _).eqTrans ?_)
  have read := entry_congr (wrap_at X h t ht) (.eqRefl j)
  exact (qadd_congr (scalar_dot_zero _ _ _ _) ((qmul_congr unit read).eqTrans (left_one _ hx))).eqTrans
    ((qadd_commutative _ _).eqTrans (qadd_zero_right _ hx))

theorem subst_adjust (left : Bool) {m : ℕ} (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (adjust left q) = adjust left (Syn.subst σ q) := by
  cases left
  · rfl
  · exact subst_point _ _

theorem at_row (left : Bool) (P d h k z t j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (rows left P d h k z) t j ≐ adjust left (value (cell P t j) d z) := by
  refine (table_lookup (body left) h k (pairT P (pairT d z)) t j ht hj).eqTrans ?_
  have p := snd_pair (Γ := Γ) P (pairT d z)
  ipra_congr (adjust left (value (cell (var 0) (var 1) (var 2)) (var 3) (var 4)) : PTm 5)
    with [fst_pair P (pairT d z),.eqRefl t,.eqRefl j,p.fstE,p.sndE] using [body,subst_adjust,subst_value,subst_cell]

theorem at_stack (left : Bool) (P d h k z t j : PTm n)
    (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (stack left P d h k z) t j ≐ adjust left (value (cell P t j) d z) := by
  have row := at_row left P d h k z t j ht hj
  refine (unwrap (rows left P d h k z) h k t j ht hj (GaussianRationalHorner.canonical_congr row ?_)).eqTrans row
  cases left
  · exact horner_canonical _ _ _
  · exact point_canonical _

theorem at_adjoint (P d h k z i t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] cell (adjoint P d h k z) i t ≐ value (cell P t i) d z := by
  have active := lt_congr (.eqRefl _) (one_mul h).eqSymm ht
  refine (weighted_adjoint_at (one : PTm 2) (stack true P d h k z) _ _ zero hi active).eqTrans ?_
  have canon : Γ ⊢[PRAAx] canonical (value (cell P t i) d z) := horner_canonical _ _ _
  have r := (point_congr (at_stack true P d h k z t i ht hi)).eqTrans (point_involution_canonical _ canon)
  have scale : Γ ⊢[PRAAx] GaussianRationalNaturalScale.naturalPoint (inst2 (one : PTm 2) t zero) ≐ qone := by
    simp only [inst2,PTm.subst_zero,PTm.subst_succ]
    exact natural_point_one
  exact (qmul_congr scale r).eqTrans (left_one _ canon)

#print axioms at_stack
#print axioms at_adjoint

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossStack
