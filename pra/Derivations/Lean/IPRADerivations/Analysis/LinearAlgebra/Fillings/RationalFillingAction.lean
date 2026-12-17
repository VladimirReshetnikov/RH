import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingInverse
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingReal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianProjection

/-! The rational action on increasing fillings. Compute the inverse of
each input separately, then lift these smaller inverses. No inverse
or rank test on the larger table of minors is needed as input. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)
open GaussianFillingAction (operator subst_operator realInputs subst_realInputs operator_real
  identities subst_identities composition subst_composition composeAt composition_at operator_inverse)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalFullRankSolver (fullColumns subst_fullColumns leftInverse subst_leftInverse
  left_inverse embedded_identity)
open RationalGaussianProduct (matrix_real project subst_project embeds embed_project project_full)
open TerminalRealPivotRows (subst_realMatrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (D k : PTm n) := dimension (entry D k)
ipra_subst size

def independent (D A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    fullColumns (entry (Syn.shift A) (var 0)) (size (Syn.shift D) (var 0)) (size (Syn.shift D) (var 0)))

ipra_subst independent [Syn.subst_shift,Syn.shift_subst,subst_fullColumns,subst_size,subst_entry]

theorem independent_at {D A d k : PTm n} (h : Γ ⊢[PRAAx] independent D A d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] fullColumns (entry A k) (size D k) (size D k) := by
  ipra_elim h at k with [hk] using [independent,subst_fullColumns,subst_size,subst_entry]

private def matrixBody : PTm 2 :=
  let b := size (fstT (var 1)) (var 0)
  matrix (entry (sndT (var 1)) (var 0)) b b

private def inverseBody : PTm 2 :=
  let b := size (fstT (var 1)) (var 0)
  leftInverse (entry (sndT (var 1)) (var 0)) b b

def lift (D A d : PTm n) := sequence matrixBody d (pairT D A)
def inverse (D A d : PTm n) := sequence inverseBody d (pairT D A)
def action (D A d : PTm n) :=
  let b := retainedFillingCount D d
  project (operator D (lift D A d) d) b b

ipra_subst lift
ipra_subst inverse
ipra_subst action

theorem lift_at (D A : PTm n) {d k : PTm n} (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (lift D A d) k ≐ matrix (entry A k) (size D k) (size D k) := by
  refine (sequence_decode matrixBody (x := pairT D A) hk).eqTrans ?_
  ipra_eval [matrixBody,subst_matrix,subst_size,subst_entry]

theorem inverse_at (D A : PTm n) {d k : PTm n} (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (inverse D A d) k ≐ leftInverse (entry A k) (size D k) (size D k) := by
  refine (sequence_decode inverseBody (x := pairT D A) hk).eqTrans ?_
  ipra_eval [inverseBody,subst_leftInverse,subst_size,subst_entry]

theorem real_lift (D A d : PTm n) : Γ ⊢[PRAAx] realInputs D (lift D A d) d := by
  unfold realInputs
  ipra_enter [hk] using [subst_realMatrix,subst_dimension,subst_entry,subst_lift]
  ipra_rw [lift_at (Syn.shift D) (Syn.shift A) hk]
  exact matrix_real _ _ _

theorem action_embeds (D A d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] embeds (action D A d) (operator D (lift D A d) d) b b :=
  embed_project (operator_real _ _ _ hd (real_lift D A d))

theorem inverse_columns (D A d : PTm n) (h : Γ ⊢[PRAAx] independent D A d) :
    Γ ⊢[PRAAx] identities D (composition D (lift D (inverse D A d) d) (lift D A d) d) d := by
  unfold identities
  ipra_enter [hk] with [h] using [subst_independent,subst_entry,subst_dimension,
    subst_identityCells,subst_composition,subst_lift,subst_inverse]
  ipra_scope k sh Δ shifting [D,A,d]
  ipra_rw [composition_at D' (lift D' (inverse D' A' d') d') (lift D' A' d') hk]
  dsimp only [composeAt]
  ipra_rw [lift_at D' (inverse D' A' d') (d := d') hk, lift_at D' A' (d := d') hk,
    inverse_at D' A' (d := d') hk]
  exact embedded_identity (left_inverse _ _ _ (independent_at h hk))

theorem action_full (D A d : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] independent D A d) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] fullColumns (action D A d) b b :=
  project_full (operator_real D _ d hd (real_lift D A d))
    (operator_real D _ d hd (real_lift D (inverse D A d) d))
    (operator_inverse _ _ _ _ hd (inverse_columns D A d h))

#print axioms action_embeds
#print axioms inverse_columns
#print axioms action_full

end LeanProofs.IPRA.Analysis.RationalFillingAction
