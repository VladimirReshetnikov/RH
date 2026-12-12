import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitSeed

/-! Build the complete integral coordinate table using the solver on
one right-hand side followed by companion iteration. -/

set_option autoImplicit false
set_option maxHeartbeats 235000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalMatrixFiniteSums (product_lookup)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalGaussianEmbedding (embed_congr embed_multiply embed_one embed_canonical)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexedColumn (first equal join compose)
open TerminalIndexedCompanion (companion)
open TerminalIndexedMatrix (same mul lift)
open TerminalLatticeMap (carries)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalSolver (solve full equation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized (B D m : PTm n) :
    Γ ⊢[PRAAx] first (lift (solve B D m) m) (lift (seed B D m) m) m := by
  unfold first equal
  ipra_enter [hi] using [subst_seed,TerminalLocalSolver.subst_solve]
  ipra_scope i sh Δ shifting [B,D,m]
  have hm := le_trans (Common.one_le_succ i) hi
  have h := (embed_congr (read_seed B' D' m' i zero hi hm)).eqTrans (embed_multiply _ _)
  have k := h.eqTrans ((qmul_congr embed_one (.eqRefl _)).eqTrans
    (one_mul_canonical _ (embed_canonical _)))
  exact (matrix_lookup _ _ _ _ _ hi hm).eqTrans (k.eqSymm.eqTrans (matrix_lookup _ _ _ _ _ hi hm).eqSymm)

theorem seed_equation (p B D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] first (lift D m) (mul (lift B m) (lift (seed B D m) m) m) m := by
  have t : Γ ⊢[PRAAx] full B m :=
    GaussianRationalTransposeRank.embedded _ _ (TerminalLocalMinor.rank p B m hp hn)
  refine join ?_ (compose (lift B m) (normalized _ _ _))
  unfold first equal
  ipra_enter [hi] with [t] using [TerminalLocalSolver.subst_full]
  ipra_scope i sh Δ shifting [B,D,m]
  have hm := le_trans (Common.one_le_succ i) hi
  exact (matrix_lookup _ _ _ _ _ hi hm).eqTrans ((equation B' D' m' i zero t hi hm).eqTrans
    ((product_lookup _ _ _ _ _ hi hm).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hm).eqSymm))

def coordinatesAt (C B D m : PTm n) := collect (companion C m) (seed B D m) m

ipra_subst coordinatesAt

theorem map_of_minors (p G X C B D m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hc : Γ ⊢[PRAAx] coefficients p C m)
    (h : Γ ⊢[PRAAx] shifts G C B m)
    (e : Γ ⊢[PRAAx] same (mul G X m) (mul X G m) m)
    (d : Γ ⊢[PRAAx] same (mul X (lift B m) m) (lift D m) m)
    (t : Γ ⊢[PRAAx] minors p B D m) :
    Γ ⊢[PRAAx] carries p X B B (coordinatesAt C B D m) m :=
  map _ _ _ _ _ _ _ _ hp hc h e d (seed_integral p B D m hp hn t) (seed_equation p B D m hp hn)

#print axioms seed_equation
#print axioms map_of_minors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
