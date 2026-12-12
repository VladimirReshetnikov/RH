import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitSolve

/-! Read off the coefficients of the monic relation as the coordinates
of the last power in the power basis. Nonvanishing of that basis is
enough for the algebraic identity. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (embed_congr rational_equal_of_embed)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalCrossScalar (rows row_at)
open TerminalIndexedColumn (first equal join compose at_first)
open TerminalIndexedLattice (at_cell)
open TerminalIndexedMatrix (lift lift_product)
open TerminalLocalCoefficient (coefficients transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def finalBody : PTm 3 := cell (fstT (var 2)) (slot (sndT (var 2)) (var 0)) zero
def target (X m : PTm n) := table finalBody m m (pairT X m)
def digits (B D m : PTm n) := entry (transpose (seed B D m) m m) zero

ipra_subst target
ipra_subst digits

theorem digit (B D m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (digits B D m) i ≐ cell (seed B D m) i zero :=
  transpose_lookup _ _ _ zero i (le_trans (Common.one_le_succ i) hi) hi

theorem digits_integral (p B D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (h : Γ ⊢[PRAAx] minors p B D m) :
    Γ ⊢[PRAAx] coefficients p (digits B D m) m := by
  have t := seed_integral p B D m hp hn h
  unfold coefficients
  ipra_enter [hi] with [t] using [subst_digits,subst_entry,subst_seed,RationalDeterminantPrimeIntegral.subst_integralMatrix]
  exact transfer _ (digit _ _ _ _ hi) (at_cell _ _ _ _ zero t hi (le_trans (Common.one_le_succ _) hi))

private theorem first_digits (B D m : PTm n) :
    Γ ⊢[PRAAx] first (lift (seed B D m) m) (lift (rows (digits B D m) m) m) m := by
  unfold first equal
  ipra_enter [hi] using [subst_digits,subst_seed,TerminalCrossScalar.subst_rows,TerminalIndexedMatrix.subst_lift]
  ipra_scope i sh Δ shifting [B,D,m]
  have hm := le_trans (Common.one_le_succ i) hi
  have a := (entry_congr (row_at (digits B' D' m') m' i hi) (.eqRefl zero)).eqTrans
    ((singleton_lookup _).eqTrans (digit B' D' m' i hi))
  exact (matrix_lookup _ _ _ _ _ hi hm).eqTrans ((embed_congr a.eqSymm).eqTrans
    (matrix_lookup _ _ _ _ _ hi hm).eqSymm)

theorem read_target (X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (target X m) i zero ≐ cell X (slot m i) zero := by
  refine (table_lookup finalBody m m _ i zero hi (le_trans (Common.one_le_succ i) hi)).eqTrans ?_
  ipra_eval [finalBody,slot]

theorem solved_at (p B X m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalEq (cell X (slot m i) zero)
      (cell (product B (rows (digits B (target X m) m) m) m) i zero) := by
  have hm := le_trans (Common.one_le_succ i) hi
  have a := seed_equation p B (target X m) m hp hn
  have b := compose (lift B m) (first_digits (Γ := Γ) B (target X m) m)
  have e := (at_first (join a b) hi).eqTrans
    (TerminalIndexedMatrix.get (lift_product B (rows (digits B (target X m) m) m) m) hi hm).eqSymm
  exact rational_equal_of_embed _ _ ((embed_congr (read_target X m i hi).eqSymm).eqTrans
    ((matrix_lookup _ _ _ _ _ hi hm).eqSymm.eqTrans (e.eqTrans (matrix_lookup _ _ _ _ _ hi hm))))

#print axioms digits_integral
#print axioms solved_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
