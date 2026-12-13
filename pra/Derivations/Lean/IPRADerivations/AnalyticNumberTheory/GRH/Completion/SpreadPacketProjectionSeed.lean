import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedMatrixAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRepeatedEnergy

/-! Normalize a symmetric projector by the size of the label set. Each translated term in its packet sum has the same value once simultaneous invariance is known. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (canonical canonical_congr qmul subst_qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point_canonical)
open SpreadPacketAction
open SpreadGramError (unitFraction subst_unitFraction)
open SpreadCodedMatrixAlgebra (matScale matScale_at subst_matScale)
open SpreadMatrixTrace (read)
open SpreadOrthogonalProjector (adjoint_at)
open SpreadRestriction (image)
open SpreadProjectionPairing (orthogonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seed (P G M : PTm n) := matScale (unitFraction G) P M M
ipra_subst seed

theorem cancel (G x : PTm n) (hg : Γ ⊢[PRAAx] le one G) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul (naturalPoint G) (qmul (unitFraction G) x) ≐ x := by
  unfold naturalPoint unitFraction
  ipra_gauss_eq with [hg,hx]

theorem canonical_entry (P M i j : PTm n) (o : Γ ⊢[PRAAx] orthogonal P M)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] canonical (cell P i j) :=
  canonical_congr ((read o.andE₁ hi hj).eqSymm.eqTrans (adjoint_at _ _ _ _ _ hj hi)) (point_canonical _)

theorem seed_term (r p q : PTm 2) (P G K C y i j g : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (a : Γ ⊢[PRAAx] laws r p q G C y)
    (w : Γ ⊢[PRAAx] fixed r P G K C y)
    (hi : Γ ⊢[PRAAx] lt i (K*C)) (hj : Γ ⊢[PRAAx] lt j (K*C)) (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] inst2 (summand r) g (kernelData (seed P G (K*C)) K i j y) ≐
      qmul (unitFraction G) (cell P i j) := by
  have b := lift_inverse _ _ _ _ _ hk (left _ _ _ _ _ _ _ a hg)
  have u := (image _ _ _ _ _ _ b hi).andE₁
  have v := (image _ _ _ _ _ _ b hj).andE₁
  ipra_specialize w at g as t with [hg] using [fixed,subst_invariant]
  exact (summand_at _ _ _ _ _ _ _).eqTrans ((matScale_at _ _ _ _ _ _ u v).eqTrans
    (qmul_congr (.eqRefl _) (invariant_at _ _ _ _ _ _ t hi hj)))

#print axioms cancel
#print axioms canonical_entry
#print axioms seed_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
