import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTuplePieceAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueFactor

/-! # Residue records with the regular action at the refined modulus

The modulus determines the number of tuple ranks and the parameters
of the action. An integral polynomial and a commuting operator give
a valid record, including when the selected piece is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (pieceModulus subst_pieceModulus pieceModulus_ge_two pieceOccupied
  subst_pieceOccupied pieceActs subst_pieceActs)
open PrimaryFamily (residueRecord subst_residueRecord residueValid)
open RationalMatrixHorner (coefficientsIntegral subst_coefficientsIntegral)
open RationalProjectedEnergy (preserves)
open RationalTranslatedRank (tupleAction tupleTable tuple_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V : PTm 2} {p a m d y z W T O s u : PTm n}

theorem residueRecord_valid (C : PTm n) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] pieceOccupied F p a m d y z W T ≐ one ⟶ pieceActs V p a m z W T O s u) :
    Γ ⊢[PRAAx] residueValid F V p m (residueRecord a d y z W T O s u C) := by
  dsimp only [residueValid,residueRecord]
  ipra_rw* [fst_pair,snd_pair] using [subst_coefficientsIntegral,subst_pieceOccupied,subst_pieceActs,
    subst_fstT,subst_sndT]
  exact .andI hf h

def tupleRecord (p a m d y z W T O C : PTm n) :=
  let Q := pieceModulus p a
  residueRecord a d y z W T O (Tuple.total Q m one) (pairT Q m) C

ipra_subst tupleRecord [subst_residueRecord,Tuple.subst_total,subst_pieceModulus,subst_pairT]

theorem tupleRecord_valid (C : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (o : let Q := pieceModulus p a
      let N := Tuple.total Q m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args Q m one))) :
    Γ ⊢[PRAAx] residueValid F residueProgram p m (tupleRecord p a m d y z W T O C) := by
  apply residueRecord_valid C hf
  exact .impI (pieceActs_of_tuple_preserves hp.wk hm.wk .hyp0 o.wk)

theorem tupleRecord_table_valid (c : PTm 2) (x C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) :
    let O := tupleTable c (pieceModulus p a) m one x
    Γ ⊢[PRAAx] residueValid F residueProgram p m (tupleRecord p a m d y z W T O C) :=
  tupleRecord_valid C hp hm hf (tuple_preserves c m one x (pieceModulus_ge_two a hp))

#print axioms residueRecord_valid
#print axioms tupleRecord_valid
#print axioms tupleRecord_table_valid

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
