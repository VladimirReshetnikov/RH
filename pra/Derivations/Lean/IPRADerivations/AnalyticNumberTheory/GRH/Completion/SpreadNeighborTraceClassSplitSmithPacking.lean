import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithGrid

/-! Pack all entries of an integral square matrix into a bounded
word. Within the prescribed box decoding recovers every cell. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadCodedKroneckerDeterminant (integerCells integerCells_at subst_integerCells)
open SpreadMatrixTrace (same row read subst_same)
open SpreadNeighborBox (edge base subst_base)
open SourceCoefficientReductionSignedScalar (signed_congr_parts)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt ev_curry_of_lt pair_fst
  pair_snd pair_lt)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N R A B i j u v : PTm n}

ipra_subst magnitude [subst_cell,subst_zabs,subst_numeratorOf]

def packBody : PTm 2 :=
  let N := fstT (sndT (var 1))
  indexOf (fstT (var 1)) (cell (sndT (sndT (var 1))) (quo (var 0) N) (rem (var 0) N))

def pack (R N A : PTm n) := code packBody (N*N) (base R) (pairT R (pairT N A))

ipra_subst pack [Foundations.FiniteSetExponential.code,subst_ap2,subst_base]

theorem pack_lt (R N A : PTm n) :
    Γ ⊢[PRAAx] lt (pack R N A) (capacity R N) :=
  code_lt packBody (Common.pos_of_one_le (Common.one_le_succ _)) _ _

theorem packed_cell (a : Γ ⊢[PRAAx] integerCells A N) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) (h : Γ ⊢[PRAAx] le (magnitude A i j) R) :
    Γ ⊢[PRAAx] cell (grid R N (pack R N A)) i j ≐ cell A i j := by
  have hn := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have d := center_cell (integerCells_at a hi hj) h
  have e : Γ ⊢[PRAAx] inst2 packBody (i*N+j) (pairT R (pairT N A)) ≐
      indexOf R (cell A i j) := by
    have l : Γ ⊢[PRAAx] quo (i*N+j) N ≐ i := pair_fst hn hj
    have r : Γ ⊢[PRAAx] rem (i*N+j) N ≐ j := pair_snd hn hj
    ipra_eval [packBody,subst_indexOf,subst_cell,quo,rem]
    ipra_rw [l,r] using [subst_indexOf,subst_cell]
  have w := ev_curry_of_lt packBody (Common.pos_of_one_le (Common.one_le_succ _))
    (pair_lt hi hj) (lt_congr e.eqSymm (.eqRefl _) d.andE₁)
  exact (grid_at _ _ hi hj).eqTrans
    ((signed_congr_parts (w.eqTrans e) (.eqRefl _)).eqTrans d.andE₂)

def insideRow (R N A i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (magnitude (Syn.shift A) (Syn.shift i) (var 0)) (Syn.shift R))

def inside (R N A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    insideRow (Syn.shift R) (Syn.shift N) (Syn.shift A) (var 0))

ipra_subst insideRow [Syn.subst_shift,Syn.shift_subst,subst_magnitude]
ipra_subst inside [Syn.subst_shift,Syn.shift_subst,subst_insideRow]

theorem inside_at (h : Γ ⊢[PRAAx] inside R N A) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] le (magnitude A i j) R := by
  have r : Γ ⊢[PRAAx] insideRow R N A i := by
    ipra_elim h at i with [hi] using [inside,subst_insideRow]
  ipra_elim r at j with [hj] using [insideRow,subst_magnitude]

theorem unpack (a : Γ ⊢[PRAAx] integerCells A N) (h : Γ ⊢[PRAAx] inside R N A) :
    Γ ⊢[PRAAx] same (grid R N (pack R N A)) A N N := by
  unfold same row
  ipra_enter [hi,hj] with [a,h] using [subst_integerCells,subst_inside,subst_grid,subst_pack]
  exact packed_cell a hi hj (inside_at h hi hj)

#print axioms pack_lt
#print axioms packed_cell
#print axioms inside_at
#print axioms unpack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
