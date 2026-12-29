import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTuplePieceMass

/-! # Scalar records for residue contributions

A record stores a mask (a,d,y,z,W,T), a parameter x for a central
function, and an outside scalar C. Its value uses only finite sums
and scalar arithmetic. A regular table realizes the same value
as one of the matrix records in the row criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 1340000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (pieceModulus subst_pieceModulus)
open PrimaryFamily (residueValid weightedPoint)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalMatrixHorner (coefficientsIntegral subst_coefficientsIntegral)
open RationalTranslatedRank (central subst_central tupleTable subst_tupleTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F c : PTm 2} {p m e : PTm n}

def massRecord (a d y z W T x C : PTm n) :=
  pairT (pairT (pairT a d) (pairT y z)) (pairT (pairT W T) (pairT x C))

def massValid (F c : PTm 2) (p m e : PTm n) :=
  let l := fstT e
  let Q := pieceModulus p (fstT (fstT l))
  coefficientsIntegral F p (sndT (fstT l)) (fstT (sndT l)) ⋏
    central c (Tuple.total Q m one) (Tuple.args Q m one) (fstT (sndT (sndT e)))

def massPoint (F c : PTm 2) (p m X e : PTm n) :=
  let l := fstT e
  let h := fstT (sndT e)
  let r := sndT (sndT e)
  multiply (sndT r) (pieceMass F c p (fstT (fstT l)) m (sndT (fstT l))
    (fstT (sndT l)) (sndT (sndT l)) (fstT h) (sndT h) X (fstT r))

def massLift (c : PTm 2) (p m e : PTm n) :=
  let l := fstT e
  let h := fstT (sndT e)
  let r := sndT (sndT e)
  let a := fstT (fstT l)
  let O := tupleTable c (pieceModulus p a) m one (fstT r)
  tupleRecord p a m (sndT (fstT l)) (fstT (sndT l)) (sndT (sndT l)) (fstT h) (sndT h) O (sndT r)

ipra_subst massRecord
ipra_subst massValid [subst_coefficientsIntegral,subst_central,Tuple.subst_total,Tuple.subst_args,
  subst_pieceModulus,subst_fstT,subst_sndT]
ipra_subst massPoint [subst_multiply,subst_pieceMass,subst_fstT,subst_sndT]
ipra_subst massLift [subst_tupleRecord,subst_tupleTable,subst_pieceModulus,subst_fstT,subst_sndT]

theorem massValid_record {a d y x : PTm n} (z W T C : PTm n)
    (hi : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hc : let Q := pieceModulus p a
      Γ ⊢[PRAAx] central c (Tuple.total Q m one) (Tuple.args Q m one) x) :
    Γ ⊢[PRAAx] massValid F c p m (massRecord a d y z W T x C) := by
  dsimp only [massValid,massRecord]
  ipra_rw* [fst_pair,snd_pair] using [subst_coefficientsIntegral,subst_central,Tuple.subst_total,
    Tuple.subst_args,subst_pieceModulus,subst_fstT,subst_sndT]
  exact .andI hi hc

theorem massLift_valid (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] massValid F c p m e) :
    Γ ⊢[PRAAx] residueValid F residueProgram p m (massLift c p m e) :=
  tupleRecord_table_valid c _ _ hp hm h.andE₁

theorem massLift_point (X : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] massValid F c p m e) :
    Γ ⊢[PRAAx] weightedPoint F residueProgram p m X (massLift c p m e) ≐ massPoint F c p m X e :=
  weightedPoint_pieceMass F _ _ _ _ _ X _ hp hm h.andE₂

#print axioms massValid_record
#print axioms massLift_valid
#print axioms massLift_point

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
