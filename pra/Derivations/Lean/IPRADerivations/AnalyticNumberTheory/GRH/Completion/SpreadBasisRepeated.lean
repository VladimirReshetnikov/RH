import IPRADerivations.Foundations.RepeatedTables
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedInputs

/-! # Repetition of class data and local tests

All four input tables use the same block projection. In particular the local
test is constant on each block, even when the index inside the block changes. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RepeatedTables (repeatEach subst_repeatEach repeat_at repeat_eq)
open LeanProofs.IPRA.Analysis.RationalLocalLattice (subst_rowBasis)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S q c A X C T m N J B L i j : PTm n}

theorem repeated_inputs (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] listInputs p S q c A X C T m N J B) :
    Γ ⊢[PRAAx] listInputs p S q c (repeatEach A L B) (repeatEach X L B)
      (repeatEach C L B) (repeatEach T L B) m N J (L*B) := by
  unfold listInputs
  ipra_enter [hj] with [hL,h] using [subst_listInputs,subst_classInputs,subst_repeatEach,subst_entry]
  ipra_scope j sh Δ shifting [A,X,C,T]
  ipra_rw [repeat_at A' hj,repeat_at X' hj,repeat_at C' hj,repeat_at T' hj] using [subst_classInputs]
  exact list_inputs_at h (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hL) hj)

theorem testList_congr_at (p D d m N : PTm n) {C' T' r s : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (eC : Γ ⊢[PRAAx] entry C i ≐ entry C' j) (eT : Γ ⊢[PRAAx] entry T i ≐ entry T' j) :
    Γ ⊢[PRAAx] entry (testList p D d C T m N r) i ≐ entry (testList p D d C' T' m N s) j := by
  ipra_rw [testList_at p D d C T m N hi,testList_at p D d C' T' m N hj,eC,eT]
    using [subst_rowBasis,subst_twistedTest]

theorem repeated_test_at (p D d C T m N : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hj : Γ ⊢[PRAAx] lt j (L*B)) :
    Γ ⊢[PRAAx] entry (testList p D d (repeatEach C L B) (repeatEach T L B) m N (L*B)) j ≐
      entry (testList p D d C T m N B) (quo j L) :=
  testList_congr_at p D d m N hj (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hL) hj)
    (repeat_at C hj) (repeat_at T hj)

theorem repeated_test_eq (p D d C T m N : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (L*B)) (hj : Γ ⊢[PRAAx] lt j (L*B))
    (e : Γ ⊢[PRAAx] quo i L ≐ quo j L) :
    let Y := testList p D d (repeatEach C L B) (repeatEach T L B) m N (L*B)
    Γ ⊢[PRAAx] entry Y i ≐ entry Y j :=
  testList_congr_at p D d m N hi hj (repeat_eq C hi hj e) (repeat_eq T hi hj e)

#print axioms repeated_inputs
#print axioms repeated_test_at
#print axioms repeated_test_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
