import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingBlock

/-! Shorten a rectangular block to any prefix whose omitted entries vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul_canonical canonical canonical_congr subst_qzero)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot sum_delta_canonical delta_body_at)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms sum_split)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
local notation "chunk" => GaussianRationalBlockSums.blockBody
open GaussianRationalBlockSums (blockTotal)
open GaussianRationalHorner (subst_qadd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def zeroAfter (f : PTm 2) (N x h : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift h) (var 0) ⟶ inst2 f (var 0) (Syn.shift x) ≐ qzero)
ipra_subst zeroAfter [subst_qzero,Syn.shift_subst,Syn.subst_shift]

theorem zero_suffix (f : PTm 2) (N x h : PTm n) (hh : Γ ⊢[PRAAx] le h N)
    (z : Γ ⊢[PRAAx] zeroAfter f N x h) :
    Γ ⊢[PRAAx] sum f N x ≐ sum f h x := by
  have eq := eq_add_of_le hh
  refine (sum_index_congr f eq (.eqRefl x)).eqTrans ((GaussianRationalMatrixFiniteSums.sum_split f h (monus N h) x).eqTrans ?_)
  refine Prf.eqTrans ?_ (qadd_zero_right _ (sum_canonical _ _ _))
  refine qadd_congr (.eqRefl _) (sum_zero_of_terms _ _ _ ?_)
  ipra_enter [hi] with [eq,z] using [subst_pairT,subst_zeroAfter]
  refine (offset_at _ _ _ _).eqTrans ?_
  ipra_scope i sh Δ shifting [N,h,x]
  have lo : Δ ⊢[PRAAx] le h' (h'+i) := le_add_right _ _
  have hi' : Δ ⊢[PRAAx] lt i (monus N' h') := hi
  have mid : Δ ⊢[PRAAx] lt (h'+i) (h'+monus N' h') := by ipra_le sl hi'
  have up := lt_congr (.eqRefl _) eq.eqSymm mid
  unfold zeroAfter at z
  have test := z.allE (h'+i)
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_le,subst_inst2,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero,subst_qzero] at test
  exact (test.impE up).impE lo

#print axioms zero_suffix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
