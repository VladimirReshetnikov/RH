import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendRecord

/-! Flatten a rectangular family of power records, retaining exact
rational equality and reconstructing both indices from a single address. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (subst_sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero select_one)
open RationalFiniteFubini (rowFirst row_sum_at)
open GaussianRationalFubini (row_body_at row_entry)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def recordRectangle (f : PTm 3) (r H x : PTm n) :=
  sequence (rectangleBody f) (r*H) (pairT H x)
ipra_subst recordRectangle

theorem rectangle_record_at (f : PTm 3) (r H x u : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (r*H)) :
    Γ ⊢[PRAAx] entry (recordRectangle f r H x) u ≐ inst3 f (quo u H) (rem u H) x :=
  (sequence_decode _ hu).eqTrans (rectangle_body_at _ _ _ _)

def termMatrix (f : PTm 3) : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  powerTerm (fstT a) (sndT a) (fstT b) (inst3 f (var 0) (var 1) (sndT b))

theorem term_matrix_at (f : PTm 3) (p R D x i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (termMatrix f) i j (powerData p R D x) ≐
      powerTerm p R D (inst3 f i j x) := by
  unfold termMatrix powerData
  rw [inst3]
  simp only [subst_powerTerm,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair] using [subst_powerTerm,subst_inst3]

theorem record_rectangle_sum (f : PTm 3) (p R D r H x : PTm n) :
    Γ ⊢[PRAAx] powerSum p R D (recordRectangle f r H x) (r*H) ≐
      rowFirst (termMatrix f) r H (powerData p R D x) := by
  refine Prf.eqTrans ?_ (rectangle_sum _ _ _ _)
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [hu] using [subst_pairT,subst_powerData,subst_recordRectangle]
  refine (power_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((rectangle_body_at _ _ _ _).eqTrans (term_matrix_at _ _ _ _ _ _ _)).eqSymm)
  ipra_rw [rectangle_record_at f _ _ _ _ hu] using [subst_powerTerm]

#print axioms rectangle_record_at
#print axioms term_matrix_at
#print axioms record_rectangle_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
