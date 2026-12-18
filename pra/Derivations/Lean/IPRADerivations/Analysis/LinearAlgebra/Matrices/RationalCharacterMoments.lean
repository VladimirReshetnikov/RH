import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedCharacters

/-! # Comparing powers via a common multiplication table

Suppose that A and B have a common expression in two lists of operators.
For each list entry, right multiplication by A or B has the same expansion
in the respective list. The projected characters then determine every
projected moment. The lists need not be bases. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalCyclicAction (power subst_power power_zero power_succ projectedTrace sameProjectedTraces
  subst_projectedTrace)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {U V c d : PTm 2} {N P Q m b x y w z A B i : PTm n}

/-- Row i of the common multiplication table is evaluated with data (i,w). -/
def transition (U d : PTm 2) (A N m x w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (matMul (inst2 U (var 0) (Syn.shift x)) (Syn.shift A)
      (Syn.shift m) (Syn.shift m) (Syn.shift m))
      (weighted d U (Syn.shift N) (pairT (var 0) (Syn.shift w)) (Syn.shift x) (Syn.shift m))
      (Syn.shift m) (Syn.shift m))

def moment (A P m j : PTm n) := matMul (power A m j) P m m m
ipra_subst transition [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_matMul,
  subst_weighted,subst_inst2,subst_pairT]
ipra_subst moment [subst_matMul,subst_power]

theorem transition_at (h : Γ ⊢[PRAAx] transition U d A N m x w) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (matMul (inst2 U i x) A m m m)
      (weighted d U N (pairT i w) x m) m m := by
  ipra_elim h at i with [hi] using [transition,subst_matEq,subst_matMul,subst_weighted,subst_inst2,subst_pairT]

theorem moment_zero (A P m : PTm n) : Γ ⊢[PRAAx] matEq (moment A P m zero) P m m := by
  unfold moment
  ipra_rw [power_zero] using [subst_matEq,subst_matMul]
  exact matMul_id_left _ _ _

theorem moment_succ (A P m j : PTm n) :
    Γ ⊢[PRAAx] matEq (moment A P m (succ j)) (matMul A (moment A P m j) m m m) m m := by
  unfold moment
  ipra_rw [power_succ] using [subst_matEq,subst_matMul]
  exact matMul_assoc _ _ _ _ _ _ _

private theorem moved (P j : PTm n) (t : Γ ⊢[PRAAx] transition U d A N m x w)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matTrace (matMul (inst2 U i x) (moment A P m (succ j)) m m m) m ≐
      matTrace (matMul (weighted d U N (pairT i w) x m) (moment A P m j) m m m) m :=
  matTrace_congr_matEq (matEq_trans (matMul_congr_right _ _ _ _ (moment_succ _ _ _ _))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matMul_congr_left _ _ _ _ (transition_at t hi))))

private theorem character_step (j : PTm n)
    (ih : Γ ⊢[PRAAx] characters U V N (moment A P m j) (moment B Q b j) m b x y)
    (t : Γ ⊢[PRAAx] transition U d A N m x w) (s : Γ ⊢[PRAAx] transition V d B N b y w) :
    Γ ⊢[PRAAx] characters U V N (moment A P m (succ j)) (moment B Q b (succ j)) m b x y := by
  unfold characters
  ipra_enter [hi] with [t,s,ih] using [subst_characters,subst_transition,subst_moment,
    subst_matMul,subst_matTrace,subst_rationalEq,subst_inst2]
  exact rationalEq_congr (moved _ _ t hi).eqSymm (moved _ _ s hi).eqSymm
    (weighted_characters d _ ih)

theorem moment_characters (j : PTm n) (h : Γ ⊢[PRAAx] characters U V N P Q m b x y)
    (t : Γ ⊢[PRAAx] transition U d A N m x w) (s : Γ ⊢[PRAAx] transition V d B N b y w) :
    Γ ⊢[PRAAx] characters U V N (moment A P m j) (moment B Q b j) m b x y := by
  ipra_binduct j using [subst_characters,subst_moment]
  · unfold characters
    ipra_enter [hi] with [h] using [subst_characters,subst_moment,subst_matMul,subst_matTrace,
      subst_rationalEq,subst_inst2]
    exact rationalEq_congr
      (matTrace_congr_matEq (matMul_congr_right _ _ _ _ (moment_zero _ _ _))).eqSymm
      (matTrace_congr_matEq (matMul_congr_right _ _ _ _ (moment_zero _ _ _))).eqSymm (character_at h hi)
  · ipra_step [ih] with [t,s] using [subst_characters,subst_moment,subst_transition]
    exact character_step _ ih t s

private theorem advance (P j : PTm n) (a : Γ ⊢[PRAAx] matEq A (weighted c U N z x m) m m) :
    Γ ⊢[PRAAx] projectedTrace A P m (succ j) ≐
      matTrace (matMul (weighted c U N z x m) (moment A P m j) m m m) m :=
  matTrace_congr_matEq (matEq_trans (moment_succ _ _ _ _) (matMul_congr_left _ _ _ _ a))

theorem projected_moments (k : PTm n) (h : Γ ⊢[PRAAx] characters U V N P Q m b x y)
    (t : Γ ⊢[PRAAx] transition U d A N m x w) (s : Γ ⊢[PRAAx] transition V d B N b y w)
    (a : Γ ⊢[PRAAx] matEq A (weighted c U N z x m) m m)
    (e : Γ ⊢[PRAAx] matEq B (weighted c V N z y b) b b) :
    Γ ⊢[PRAAx] sameProjectedTraces A P m B Q b k := by
  unfold sameProjectedTraces
  ipra_enter [_hi] with [h,t,s,a,e] using [subst_characters,subst_transition,subst_matEq,
    subst_weighted,subst_rationalEq,subst_projectedTrace]
  exact rationalEq_congr (advance _ _ a).eqSymm (advance _ _ e).eqSymm
    (weighted_characters c _ (moment_characters _ h t s))

#print axioms transition_at
#print axioms moment_characters
#print axioms projected_moments

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
