import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSampleCells

/-! # A sufficient accuracy at each selected matrix code

For each record, approximate the sample mass only at cells that
pass its test. The same table of values is used for every record.
The number of samples does not enter the precision loss. -/

set_option autoImplicit false
set_option maxHeartbeats 1290000
set_option maxRecDepth 27300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open PackedRectangle (pieceLimit subst_pieceLimit pieceModulus subst_pieceModulus size subst_size
  chartBit_cases chartBit_iff chartHit subst_chartHit cellMass subst_cellMass)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (near subst_near uniformError)
open RationalMatrixAlgebra (near_mask)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F D G B K W : PTm 2}
  {p a m L x N y w u C X T i r j : PTm n}

def cellError (F D G B K W : PTm 2) (p a m L x N y w u C X i r T : PTm n) :=
  Fm.all (lt (var 0) (size (pieceModulus (Syn.shift p) (Syn.shift a)) (Syn.shift m) (Syn.shift m)) ⟶
    chartHit F G B (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift L) (Syn.shift x)
      (Syn.shift X) (Syn.shift i) (Syn.shift r) (var 0) ⟶
    near (cellMass K W (Syn.shift p) (Syn.shift a) (Syn.shift m) (fstT (Syn.shift r))
        (Syn.shift N) (Syn.shift y) (Syn.shift w) (var 0))
      (multiply (Syn.shift C) (inst2 D (var 0) (Syn.shift u))) (Syn.shift T))

ipra_subst cellError [Syn.shift_subst,Syn.subst_shift,subst_size,subst_pieceModulus,subst_chartHit,
  subst_near,subst_cellMass,subst_fstT,subst_multiply,subst_inst2]

theorem cellError.atIndex (e : Γ ⊢[PRAAx] cellError F D G B K W p a m L x N y w u C X i r T)
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m))
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i r j) :
    Γ ⊢[PRAAx] near (cellMass K W p a m (fstT r) N y w j) (multiply C (inst2 D j u)) T := by
  ipra_elim e at j with [hj,hit] using [cellError,subst_size,subst_pieceModulus,subst_chartHit,
    subst_near,subst_cellMass,subst_fstT,subst_multiply,subst_inst2]

theorem cellError.terms (ht : Γ ⊢[PRAAx] le one T)
    (e : Γ ⊢[PRAAx] cellError F D G B K W p a m L x N y w u C X i r T) :
    Γ ⊢[PRAAx] uniformError (cellTerms F G B K W) (chartTerms F D G B) (size (pieceModulus p a) m m)
      (pairT N (chartArgs p a m L x y w X i r)) (chartArgs p a m L x u C X i r) T := by
  unfold uniformError
  ipra_enter [hj] with [ht,e] using [subst_cellError,subst_size,subst_pieceModulus,subst_near,
    subst_inst2,subst_pairT,subst_chartArgs]
  ipra_scope j _ _ shifting [p,a,m,L,x,N,y,w,u,C,X,i,r]
  refine near.congr (cellTerms_at F G B K W p' a' m' L' x' N' y' w' X' i' r' j).eqSymm
    (chartTerms_at F D G B p' a' m' L' x' u' C' X' i' r' j).eqSymm ?_
  refine near_mask ht (chartBit_cases F G B _ _ _ _ _ _ _ _ _) ?_
  ipra_enter [on] with [e,hj]
  exact cellError.atIndex e hj ((chartBit_iff F G B _ _ _ _ _ _ _ _ _).iffMp on)

theorem cellError.record {v : PTm n} (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (e : Γ ⊢[PRAAx] cellError F D G B K W p a m L x N y w u C X (quo v (pieceLimit p a m))
      (rem v (pieceLimit p a m)) (succ (size (pieceModulus p a) m m) * T)) :
    Γ ⊢[PRAAx] near (chartMass F G B K W p a m L x N y w X v)
      (chartValue F D G B p a m L x u C X v) T := by
  have big := Common.one_le_mul _ _ (Common.one_le_succ (size (pieceModulus p a) m m)) ht
  exact near.congr (chartMass_cells F G B K W a m L x N y w X v hp).eqSymm (.eqRefl _)
    (uniformError.bound ht (cellError.terms big e))

#print axioms cellError.atIndex
#print axioms cellError.terms
#print axioms cellError.record

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
