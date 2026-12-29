import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnMatchedCells

/-! # A single lattice comparison for every coarse target

Use the same empirical weights on every lattice. Each record and
each deep code costs one factor in the sufficient precision.
The comparison has no variable for a coarse residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open PackedRectangle (pieceModulus subst_pieceModulus pieceLimit subst_pieceLimit size subst_size
  standardWeights orbitArgs subst_orbitArgs orbitWeight standardArgs subst_standardArgs)
open RationalFiniteSum (subst_near)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B K W : PTm 2} {p a m L x N y w T : PTm n}

def recordPrecision (p a m L T : PTm n) := succ (L * pieceLimit p a m) * T

def cellPrecision (p a m L T : PTm n) :=
  succ (size (pieceModulus p a) m m) * recordPrecision p a m L T

ipra_subst recordPrecision [subst_pieceLimit]
ipra_subst cellPrecision [subst_size,subst_pieceModulus,subst_recordPrecision]

def latticeComparison (F G B K W : PTm 2) (p a m L x N y w T : PTm n) :=
  let b := pieceLimit (Syn.shift p) (Syn.shift a) (Syn.shift m)
  Fm.all (lt (var 0) (Syn.shift L * b) ⟶
    matchedCells F G B K W (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift L)
      (Syn.shift x) (Syn.shift N) (Syn.shift y) (Syn.shift w)
      (quo (var 0) b) (rem (var 0) b) (Syn.shift T))

ipra_subst latticeComparison [Syn.shift_subst,Syn.subst_shift,subst_pieceLimit,
  subst_matchedCells,subst_ap2]

theorem recordPrecision_pos (p a m L : PTm n) (ht : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le one (recordPrecision p a m L T) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) ht

theorem latticeComparison.error (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] le one T)
    (e : Γ ⊢[PRAAx] latticeComparison F G B K W p a m L x N y w (cellPrecision p a m L T)) :
    Γ ⊢[PRAAx] chartError F (orbitWeight (standardWeights K W)) G B K W p a m L x N y w
      (orbitArgs (pieceModulus p a) m (standardArgs p a m N y w)) scalarOne X
      (recordPrecision p a m L T) := by
  have big := recordPrecision_pos p a m L ht
  unfold chartError
  ipra_enter [hv] with [hp,big] using [Fermat.subst_prime,subst_recordPrecision,subst_pieceLimit,
    subst_near,subst_chartMass,subst_chartValue,subst_orbitArgs,subst_pieceModulus,
    subst_standardArgs,subst_scalarOne]
  have h := e.allOpen.wk.impE hv
  simp only [Syn.shift,subst_cellPrecision] at h
  exact cellError.record hp big (matchedCells.error _ h)

#print axioms recordPrecision_pos
#print axioms latticeComparison.error

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
