import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadColumnPairing
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Coefficient energy at a central projection. Read the conjugated
coefficients in the identity row, so that the principal pairing uses
the original coefficients in the identity column. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point point_mul point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_mul)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (adjoint_at)
open SpreadMatrixTrace (read subst_same)
open SpreadGramError (real_natural inner mixed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coeff : PTm 2 := qmul (naturalPoint (fstT (var 1))) (cell (sndT (var 1)) zero (var 0))

theorem coeff_at (k P i : PTm n) :
    Γ ⊢[PRAAx] inst2 coeff i (pairT k P) ≐ qmul (naturalPoint k) (cell P zero i) := by
  simp only [inst2,coeff,subst_qmul,subst_naturalPoint,subst_cell,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,PTm.subst_zero]
  refine qmul_congr ?_ ?_
  · ipra_congr (naturalPoint (var 0) : PTm 1) with [fst_pair k P]
  · ipra_rw [snd_pair k P] using [subst_cell]

theorem coeff_star (k P N i : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] orthogonal P N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] point (inst2 coeff i (pairT k P)) ≐ qmul (naturalPoint k) (cell P i zero) := by
  have e := (adjoint_at P N N zero i hN hi).eqSymm.eqTrans (read hp.andE₁ hi hN)
  exact (point_congr (coeff_at _ _ _)).eqTrans ((point_mul _ _).eqTrans (qmul_congr (real_natural k) e))

private theorem square (a x y : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul a y) (qmul a x) ≐ qmul (qmul a a) (qmul x y) := by
  ipra_gauss_eq

theorem coeff_energy (k P N : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] orthogonal P N) :
    Γ ⊢[PRAAx] inner coeff coeff N (pairT k P) (pairT k P) ≐
      qmul (naturalPoint (k*k)) (cell P zero zero) := by
  have e := (right_map_cell _ _ _ _ _ _ _ hN hN).eqSymm.eqTrans (read hp.andE₂ hN hN)
  refine Prf.eqTrans ?_ (qmul_congr (natural_point_mul k k) e)
  unfold SpreadGramError.inner GaussianRationalMatrixFiniteSums.scalarDot
  unfold orthogonal at hp
  ipra_qsum_congr [hi] with [hN,hp] using [subst_scalarData,subst_naturalPoint,
    subst_same,SpreadOrthogonalProjector.subst_adjoint,GaussianRationalRightMapRank.subst_rightMap]
  ipra_scope i sh Δ shifting [P,k,N]
  refine (mixed_at _ _ _ _ _).eqTrans ((qmul_congr (coeff_star k' P' N' i hN hp hi) (coeff_at _ _ _)).eqTrans ?_)
  exact (square _ _ _).eqTrans (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms coeff_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing
