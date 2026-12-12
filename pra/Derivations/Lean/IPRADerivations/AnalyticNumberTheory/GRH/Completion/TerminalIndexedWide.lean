import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedRelation
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.RationalAnnihilatorProduct

/-! Form all m+1 columns of the orbit of the charged element A.
Left multiplication by A^t sends column j to the actual coefficient
vector of A^(t+j), including the last column j=m. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedWide

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalAnnihilatorColumn (transform)
open RationalGaussianEmbedding (embed embed_congr embed_multiply)
open RationalPrimeValuation (ratio)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open TerminalIndexedColumn (equal get)
open TerminalIndexedMatrix (mul)
open TerminalIndexedOrbit (vector data body at_row)
open TerminalIndexedRatio (clock)
open TerminalIndexedRelation (term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wide (p F G m S a b : PTm n) := table body m (succ m) (data p F G m S a b zero)
def power (p F G m S a b j : PTm n) := term p F G m S a b zero j
ipra_subst wide
ipra_subst power

theorem lookup (p F G m S a b i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (wide p F G m S a b) i j ≐
      cell (vector p F G m S a b zero j) (slot m i) zero := by
  refine (table_lookup body m (succ m) (data p F G m S a b zero) i j hi hj).eqTrans ?_
  ipra_eval [body,data]

theorem column (p F G m S a b j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] equal (matrix (wide p F G m S a b) m (succ m)) (power p F G m S a b j) m j zero := by
  unfold equal
  ipra_enter [hi] with [hj]
  ipra_scope i sh Δ shifting [p,F,G,m,S,a,b,j]
  have e := lookup p' F' G' m' S' a' b' i j' hi hj
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((embed_congr e).eqTrans
    (at_row F' (vector p' F' G' m' S' a' b' zero j') m' i hi).eqSymm)

theorem charges (p a b t j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qmul (embed (clock p a b zero t)) (embed (clock p a b zero j)) ≐
      embed (clock p a b zero (t+j)) := by
  refine (embed_multiply _ _).eqSymm.eqTrans (embed_congr
    ((TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_))
  unfold clock
  ipra_congr (ratio (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,
    show Γ ⊢[PRAAx] t*a+zero*b+zero+(j*a+zero*b+zero) ≐ (t+j)*a+zero*b+zero by ipra_ring,
    show Γ ⊢[PRAAx] t*b+zero*a+zero+(j*b+zero*a+zero) ≐ (t+j)*b+zero*a+zero by ipra_ring]

private theorem multiply (A B W m i j : PTm n)
    (h : Γ ⊢[PRAAx] equal (matrix W m (succ m)) A m j zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (transform W B m) i j ≐ cell (mul B A m) i zero := by
  have hm := le_trans (Common.one_le_succ i) hi
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell B A m m m i zero hi hm).eqSymm)
  unfold scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hr] with [h]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (get h hr)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem shifted (p F G m S a b t i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (transform (wide p F G m S a b) (power p F G m S a b t) m) i j ≐
      cell (power p F G m S a b (t+j)) i zero := by
  have hm := le_trans (Common.one_le_succ i) hi
  have add := TerminalIndexedPowers.add F G m _ _ _ (t*S) (j*S) hm len hf (charges p a b t j hp)
  unfold TerminalIndexedPowers.split at add
  have e : Γ ⊢[PRAAx] t*S+j*S ≐ (t+j)*S := by ipra_ring
  ipra_rw [e] at add
  exact (multiply _ _ _ _ _ _ (column p F G m S a b j hj) hi hj).eqTrans
    (TerminalIndexedMatrix.get add hi hm)

#print axioms shifted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedWide
