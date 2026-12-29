import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularUnitAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceAverage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceOccupancy

/-! # Regular actions on occupied shear pieces

Every shear label gives a change of basis at the refined modulus.
An operator commuting with tuple translations therefore works for
all the labels. This includes the table of any function on ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle
open RationalCyclicAction (commutes subst_commutes)
open RationalProjectedEnergy (preserves subst_preserves preserves_at)
open RationalTranslatedRank (tupleAction tupleTable tuple_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m d y z W T O G H : PTm n}

theorem residueProgram_commutes (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (b : Γ ⊢[PRAAx] basisChange p m G H)
    (o : let N := Tuple.total p m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args p m one))) :
    Γ ⊢[PRAAx] commutes O (inst2 residueProgram G (pairT p m)) (Tuple.total p m one) := by
  have h := frameTuple_read_modular hp hm b.andE₁ (frameTest_of b.andE₂.andE₁ b.andE₂.andE₂)
  ipra_rw [residueProgram_at,tupleReads.acts_modular hp hm h] using [subst_commutes]
  exact preserves_at o h.andE₁

theorem pieceActs_of_tuple_preserves (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] pieceOccupied F p a m d y z W T ≐ one)
    (o : let Q := pieceModulus p a
      let N := Tuple.total Q m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args Q m one))) :
    let Q := pieceModulus p a
    Γ ⊢[PRAAx] pieceActs residueProgram p a m z W T O (Tuple.total Q m one) (pairT Q m) := by
  have w := pieceOccupied_hit h
  have q := pieceModulus_ge_two a hp
  dsimp only [pieceActs] at o ⊢
  ipra_enter [_hr] with [hp,hm,w,q,o] using [Fermat.subst_prime,subst_pieceClass,subst_preserves,
    subst_pieceModulus,Tuple.subst_total,Tuple.subst_args,subst_pairT]
  have b := pieceClass.basis (var 0) hp w
  exact .andI (residueProgram_actsByUnit q hm b) (residueProgram_commutes q hm b o)

theorem pieceActs_tupleTable (c : PTm 2) (x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] pieceOccupied F p a m d y z W T ≐ one) :
    let Q := pieceModulus p a
    Γ ⊢[PRAAx] pieceActs residueProgram p a m z W T (tupleTable c Q m one x)
      (Tuple.total Q m one) (pairT Q m) :=
  pieceActs_of_tuple_preserves hp hm h (tuple_preserves c m one x (pieceModulus_ge_two a hp))

#print axioms residueProgram_commutes
#print axioms pieceActs_of_tuple_preserves
#print axioms pieceActs_tupleTable

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
