import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseCyclicMoves
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightWitness

/-! # Cyclic phase actions from the original list

Check a shift at the original discarded terms sent to the given
row. A single such term suffices for each live sample. At its
translate, compare the class and its individual scalar weights.
No equality of collected sums is an input. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCyclicShift (advance subst_advance forward backward cyclic_step)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixFamilies (widths subst_widths weightAt subst_weightAt)
open RationalMatrixFamilies.WeightRepresentatives (collected contributes subst_contributes
  contributor_spec preserves subst_preserves collected_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B key count W G X Y T i L D : PTm 2} {N K k b h m z x u j a : PTm n}

def atSample (A B key count W G X Y T i L D : PTm 2) (N K k b h m z x u j : PTm n) :=
  Fm.all (contributes A B key count W (Syn.shift K) (Syn.shift k) (Syn.shift j) (Syn.shift z) (var 0) ⟶
    preserves A B key W (Syn.shift K) (Syn.shift k) (Syn.shift j)
      (advance (Syn.shift N) (inst2 D zero (Syn.shift u)) (Syn.shift j)) (Syn.shift z) ⋏
    phaseMove G X Y T i (forward L D) (Syn.shift b) (Syn.shift h) (Syn.shift m)
      (Syn.shift x) (Syn.shift u) (Syn.shift j))

ipra_subst atSample [Syn.shift_subst,Syn.subst_shift,subst_contributes,subst_preserves,
  subst_advance,subst_inst2,subst_phaseMove]

def classMoves (A B key count W G X Y T i L D : PTm 2) (N K k b h m z x u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    atSample A B key count W G X Y T i L D (Syn.shift N) (Syn.shift K) (Syn.shift k)
      (Syn.shift b) (Syn.shift h) (Syn.shift m) (Syn.shift z) (Syn.shift x) (Syn.shift u) (var 0))

ipra_subst classMoves [Syn.shift_subst,Syn.subst_shift,subst_atSample]

theorem sample_step (counts : Γ ⊢[PRAAx] widths count N z K)
    (hj : Γ ⊢[PRAAx] lt j N)
    (law : Γ ⊢[PRAAx] atSample A B key count W G X Y T i L D N K k b h m z x u j)
    (nz : Γ ⊢[PRAAx] neg (rationalEq (weightAt (collected A B key count W) k j z) scalarZero)) :
    let V := collected A B key count W
    let r := advance N (inst2 D zero u) j
    Γ ⊢[PRAAx] rationalEq (weightAt V k r z) (weightAt V k j z) ⋏
      phaseMove G X Y T i (forward L D) b h m x u j := by
  intro V r
  have size : Γ ⊢[PRAAx] inst2 count j z ≐ K := by ipra_elim counts at j with [hj] using [widths]
  have hr : Γ ⊢[PRAAx] lt r N := (cyclic_step _ hj).andE₁
  have size' : Γ ⊢[PRAAx] inst2 count r z ≐ K := by ipra_elim counts at r with [hr] using [widths]
  have src := contributor_spec size nz
  ipra_specialize law at (RationalMatrixFamilies.WeightRepresentatives.contributor A B key count W K k j z)
    as step with [src] using [atSample,subst_contributes,subst_preserves,subst_advance,subst_phaseMove,subst_inst2]
  exact .andI (rationalEq_of_eq (collected_same step.andE₁ size size')) step.andE₂

theorem moves_of_classes (size : Γ ⊢[PRAAx] inst2 L zero u ≐ N)
    (counts : Γ ⊢[PRAAx] widths count N z K)
    (law : Γ ⊢[PRAAx] classMoves A B key count W G X Y T i L D N K k b h m z x u) :
    Γ ⊢[PRAAx] movesOnSupport (collected A B key count W) G X Y T i
      (forward L D) (backward L D) N k b h m z x u := by
  have rows := law.allOpen
  refine moves_of_cyclic size (.eqRefl _) ?_ ?_
  · unfold constantOnShift
    ipra_enter [hj,nz] with [counts] using [subst_widths,neg,subst_weightAt,subst_rationalEq,
      subst_scalarZero,subst_advance,subst_inst2]
    exact (sample_step counts hj (rows.wk.wk.impE hj) nz).andE₁
  ipra_enter [hj,nz] with [counts] using [subst_widths,neg,subst_weightAt,subst_rationalEq,
    subst_scalarZero,subst_phaseMove]
  exact (sample_step counts hj (rows.wk.wk.impE hj) nz).andE₂

#print axioms sample_step
#print axioms moves_of_classes

end LeanProofs.IPRA.Analysis.RationalNegacyclic
