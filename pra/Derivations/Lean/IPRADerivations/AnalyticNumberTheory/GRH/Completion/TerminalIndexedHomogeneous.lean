import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedValuation

/-! Homogenize one rational monic relation. At prime p the j-th
lower coefficient picks up the factor p^((m−j)(a−b)).
Every summand on the right then has the same total weight as X^m. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedHomogeneous

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at)
open GaussianRationalHorner (qmul)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalarDot scalar_body_at)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed embed_congr embed_multiply)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalCrossScalar (rows row_at)
open TerminalIndexedCharge (source charged weight at_column)
open TerminalIndexedMatrix (lift)
open TerminalIndexedValuation (pays scaled)
open TerminalLocalCoefficient (coefficients transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficient (p a b C m j : PTm n) := multiply (weight p a b (monus m j)) (entry C j)
def data (p a b C m : PTm n) := pairT (pairT p (pairT a b)) (pairT C m)
def body : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  coefficient (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT y) (sndT y) (var 0)
def adjusted (p a b C m : PTm n) := sequence body m (data p a b C m)
def column (C m : PTm n) := lift (rows C m) m
def prices (p a b C m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  pays (Syn.shift p) (entry (Syn.shift C) (var 0)) (Syn.shift a) (Syn.shift b)
    (monus (Syn.shift m) (var 0)))

ipra_subst coefficient
ipra_subst data
ipra_subst adjusted
ipra_subst column [TerminalCrossScalar.subst_rows]
ipra_subst prices [Syn.subst_shift,Syn.shift_subst]

theorem lookup (p a b C m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (adjusted p a b C m) j ≐ coefficient p a b C m j := by
  refine (sequence_decode body (x := data p a b C m) hj).eqTrans ?_
  ipra_eval [body,data]

theorem integral (p a b C m : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] prices p a b C m) :
    Γ ⊢[PRAAx] coefficients p (adjusted p a b C m) m := by
  unfold coefficients
  ipra_enter [hj] with [hp] using [Fermat.subst_prime,RationalDeterminantPrimeIntegral.subst_integral]
  exact transfer _ (lookup _ _ _ _ _ _ hj) ((scaled _ _ _ _ _ hp).iffMp (h.allOpen.wk.impE hj))

theorem column_at (C m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (column C m) j zero ≐ embed (entry C j) :=
  (matrix_lookup _ _ _ _ _ hj (le_trans (Common.one_le_succ _) hj)).eqTrans
    (embed_congr ((entry_congr (row_at _ _ _ hj) (.eqRefl zero)).eqTrans (singleton_lookup _)))

theorem at_weight (p a b C m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (column (adjusted p a b C m) m) j zero ≐
      qmul (embed (weight p a b (monus m j))) (cell (column C m) j zero) :=
  (column_at _ _ _ hj).eqTrans ((embed_congr (lookup _ _ _ _ _ _ hj)).eqTrans
    ((embed_multiply _ _).eqTrans (qmul_congr (.eqRefl _) (column_at _ _ _ hj).eqSymm)))

theorem summand (p F G m S a b C i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst2 scalarBody j
        (scalarData (charged p F G m S a b) (column (adjusted p a b C m) m) i zero) ≐
      inst2 (multiplyBody scalarBody) j
        (pairT (embed (weight p a b m)) (scalarData (source F G m S) (column C m) i zero)) := by
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr
    (at_column p F G m S a b i j hp len hf hi hj) (at_weight p a b C m j hj)).eqTrans ?_)
  exact (qmul_shuffle _ _ _ _).eqTrans ((qmul_congr
    (TerminalIndexedCharge.split _ _ _ _ _ hp (le_of_lt hj)) (scalar_body_at _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm)

theorem dot (p F G m S a b C i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] scalarDot (charged p F G m S a b) (column (adjusted p a b C m) m) m i zero ≐
      qmul (embed (weight p a b m)) (scalarDot (source F G m S) (column C m) m i zero) := by
  unfold scalarDot
  refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_multiply _ _ _ _)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hj] with [hp,len,hf,hi] using [Fermat.subst_prime,subst_length,subst_rowShape]
  exact summand _ _ _ _ _ _ _ _ _ _ hp len hf hi hj

#print axioms integral
#print axioms dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedHomogeneous
