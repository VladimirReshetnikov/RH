import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalReplacement

/-! Test an individual local coordinate by the determinants of two
rational matrices. Neither a coordinate solver nor the valuation of a
zero determinant occurs in the hypotheses. The basis need not be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalMinor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalTransposeRank (embedded)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open Primes (prime)
open RationalGaussianEmbedding (scalar_zero_represents scalarZero)
open RationalNormalForm (absolute_scale_right)
open RationalPrimeValuation (nonzero value value_multiply congr_value)
open RationalRowSpanGaussianEmbedding (matrix matrix_shape)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_zero_iff)
open RationalSupMetric (numeratorOf)
open TerminalLocalReplacement (replace cramer)
open TerminalLocalSingleRank (full)
open TerminalLocalSolver (solve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_abs : Γ ⊢[PRAAx] zabs (numeratorOf (scalarZero : PTm n)) ≐ zero := by
  have e := zabs_congr (ZT.toZ_eq (scalar_zero_represents (Γ := Γ) one))
  exact (Common.mul_one_right _).eqSymm.eqTrans ((absolute_scale_right _ _).eqSymm.eqTrans
    (e.eqSymm.eqTrans ((absolute_scale_right _ _).eqTrans (mul_eq_zero_of_left (zabs_ofNat zero)))))

theorem rank (p B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] nonzero (determinant B m)) : Γ ⊢[PRAAx] full B m := by
  apply full_rank_of_nonzero _ _ (matrix_shape _ _ _)
  ipra_enter [zeroDet] with [hp,h]
  have hz := (determinant_zero_iff B m).iffMpr zeroDet
  have bad := (congr_value p scalarZero _ hp h hz.eqSymm).andE₁
  exact lt_zero_absurd _ (le_congr (.eqRefl _) zero_abs bad)

def test (p B C m i j : PTm n) (d : ZT n) :=
  let v := determinant (replace B C m i j) m
  nonzero v ⟶ zle (value p (determinant B m)+d) (value p v)

ipra_subst test [TerminalLocalReplacement.subst_replace,RationalPrimeValuation.subst_nonzero,
  RationalPrimeValuation.subst_value,RationalScalarDeterminantGaussianEmbedding.subst_determinant]

theorem coordinate (p B C m i j : PTm n) (d : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (t : Γ ⊢[PRAAx] test p B C m i j d) :
    Γ ⊢[PRAAx] nonzero (cell (solve B C m) i j) ⟶ zle d (value p (cell (solve B C m) i j)) := by
  have e := cramer B C m i j (embedded B m (rank p B m hp h)) hi hj
  ipra_enter [nz] with [e,h,hp,t]
  have a := value_multiply p _ _ hp h nz
  have b := congr_value p _ _ hp a.andE₁ e
  ipra_zle zsl (t.impE b.andE₁) with
    -ZT.toZ_eq b.andE₂ - ZT.toZ_eq a.andE₂

#print axioms rank
#print axioms coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalMinor
