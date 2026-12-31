import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingUnitary
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadGramCompression

/-! # Row Gram matrices of the Gaussian filling action

A change of the input matrices that preserves all row Gram entries
also preserves the row Gram matrix on the increasing fillings. This
works directly with the transformed matrices, without a code for the
coordinate change. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRightMapCode (right_map_congr)
open RationalMatrixAlgebra (scalarCellsEqual_of_code)
open SpreadMatrixCompression (rowGram subst_rowGram)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D A B d k : PTm n}

def rowGrams (D A d : PTm n) := composition D A (adjoints D A d) d

ipra_subst rowGrams

theorem rowGrams_at (D A : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] entry (rowGrams D A d) k ≐ rowGram (entry A k) m m :=
  (composition_at _ _ _ hk).eqTrans (right_map_congr _ _ _ (.eqRefl _) (adjoints_at D A hk))

theorem operator_row_gram (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] operator D (rowGrams D A d) d ≐ rowGram (operator D A d) b b :=
  (operator_mul_code A (adjoints D A d) hd).eqTrans
    (right_map_congr _ _ _ (.eqRefl _) (operator_adjoint A hd))

theorem operator_row_gram_eq (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] sameValues D (rowGrams D A d) (rowGrams D B d) d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] rowGram (operator D A d) b b ≐ rowGram (operator D B d) b b :=
  ipra_chain [← operator_row_gram A hd, operator_equal_code hd h, operator_row_gram B hd]

def sameRowGrams (D A B d : PTm n) := Fm.all
  (lt (var 0) (Syn.shift d) ⟶
    let m := dimension (entry (Syn.shift D) (var 0))
    rowGram (entry (Syn.shift A) (var 0)) m m ≐ rowGram (entry (Syn.shift B) (var 0)) m m)

ipra_subst sameRowGrams

theorem same_row_gram_at (h : Γ ⊢[PRAAx] sameRowGrams D A B d) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := dimension (entry D k)
    Γ ⊢[PRAAx] rowGram (entry A k) m m ≐ rowGram (entry B k) m m := by
  dsimp only
  ipra_elim h at k with [hk] using [sameRowGrams,subst_rowGram,subst_entry,subst_dimension]

theorem operator_row_gram_of_inputs (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] sameRowGrams D A B d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] rowGram (operator D A d) b b ≐ rowGram (operator D B d) b b := by
  apply operator_row_gram_eq hd
  unfold sameValues
  ipra_enter [hk] with [h] using [subst_rowGrams,subst_sameRowGrams]
  ipra_scope k sh Δ shifting [D,A,B]
  exact scalarCellsEqual_of_code _
    (ipra_chain [rowGrams_at D' A' hk, same_row_gram_at h hk, ← rowGrams_at D' B' hk])

#print axioms subst_rowGrams
#print axioms rowGrams_at
#print axioms operator_row_gram
#print axioms operator_row_gram_eq
#print axioms subst_sameRowGrams
#print axioms same_row_gram_at
#print axioms operator_row_gram_of_inputs

end LeanProofs.IPRA.Analysis.GaussianFillingAction
