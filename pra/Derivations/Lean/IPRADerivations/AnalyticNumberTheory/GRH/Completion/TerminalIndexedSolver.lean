import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedWide

/-! A monic relation computed from the charged element alone.
Use the first dependent column of the m-by-(m+1) power table.
If its index d is smaller than m, multiply the equation by A^(m−d).
No cyclicity or rank certificate is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedSolver

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot)
open GaussianRationalMatrixFiniteSums (product_lookup)
open GaussianRationalMonicReduction (singleton_lookup)
open Primes (prime)
open RationalAnnihilatorColumn (transform)
open RationalAnnihilatorImage (degree degree_bound)
open RationalAnnihilatorProduct (coefficients matching)
open RationalAnnihilatorShift (list offset in_range)
open RationalGaussianEmbedding (embed embed_congr embed_eq_iff)
open RationalMatrixProductDeterminant (product product_cell_embedding)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalCrossScalar (rows row_at)
open TerminalIndexedMatrix (lift)
open TerminalIndexedOrbit (vector basis at_row column)
open TerminalIndexedRelation (relation point)
open TerminalIndexedWide (wide power shifted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def solution (p F G m S a b : PTm n) := list (wide p F G m S a b) m
ipra_subst solution

private theorem right (A m : PTm n) :
    Γ ⊢[PRAAx] coefficients A m (lift (rows (list A m) m) m) := by
  unfold coefficients
  ipra_enter [hi] using [TerminalCrossScalar.subst_rows]
  have hm := le_trans (Common.one_le_succ _) hi
  exact (matrix_lookup _ _ _ _ _ hi hm).eqTrans
    (embed_congr ((entry_congr (row_at _ _ _ hi) (.eqRefl zero)).eqTrans (singleton_lookup _)))

private theorem match_at (p F G m S a b i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hi : Γ ⊢[PRAAx] lt i m) :
    let W := wide p F G m S a b
    Γ ⊢[PRAAx] matching W (power p F G m S a b (offset W m)) m (lift (basis p F G m S a b zero) m) i := by
  dsimp only
  unfold matching
  ipra_enter [hj] with [hp,len,hf,hi] using [Fermat.subst_prime,subst_length,subst_rowShape]
  ipra_scope j sh Δ shifting [p,F,G,m,S,a,b,i]
  let W := wide p' F' G' m' S' a' b'
  have hj' := le_trans hj (le_trans (degree_bound W m') (le_succ_self m'))
  have left := column p' F' G' m' S' a' b' zero (offset W m'+j) (in_range _ _ _ hj)
  exact (TerminalIndexedColumn.get left hi).eqTrans
    (shifted p' F' G' m' S' a' b' (offset W m') i' j hp len hf hi hj').eqSymm

theorem last (p F G m S a b i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hi : Γ ⊢[PRAAx] lt i m) :
    let W := wide p F G m S a b
    Γ ⊢[PRAAx] cell (transform W (power p F G m S a b (offset W m)) m) i (degree W m) ≐
      embed (cell (vector p F G m S a b zero m) (slot m i) zero) := by
  let W := wide p F G m S a b
  have hd : Γ ⊢[PRAAx] lt (degree W m) (succ m) :=
    (succ_monus_succ _ _).eqTrans (degree_bound W m)
  have h := shifted p F G m S a b (offset W m) i (degree W m) hp len hf hi hd
  ipra_rw [(RationalAnnihilatorShift.split W m).eqSymm] at h
  exact h.eqTrans (at_row _ _ _ _ hi)

theorem solve_at (p F G m S a b i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] point p F G m S a b zero (solution p F G m S a b) i := by
  let W := wide p F G m S a b
  let Y := basis p F G m S a b zero
  let C := rows (solution p F G m S a b) m
  let B := power p F G m S a b (offset W m)
  have hm := le_trans (Common.one_le_succ i) hi
  have h := RationalAnnihilatorProduct.product W B m (lift Y m) (lift C m) i hi (right W m)
    (match_at p F G m S a b i hp len hf hi)
  apply (embed_eq_iff _ _).iffMp
  exact ((product_cell_embedding Y C m i zero hi hm).eqTrans ((product_lookup _ _ _ _ _ hi hm).eqTrans
    (h.eqTrans (last p F G m S a b i hp len hf hi)))).eqSymm

theorem solve (p F G m S a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] relation p F G m S a b zero (solution p F G m S a b) := by
  unfold relation
  ipra_enter [hi] with [hp,len,hf] using [Fermat.subst_prime,subst_length,subst_rowShape]
  exact solve_at _ _ _ _ _ _ _ _ hp len hf hi

#print axioms solve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedSolver
