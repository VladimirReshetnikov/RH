import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialTower

/-! Only the conductor is needed as a denominator for the
inverse packet. The progression prime cannot divide it. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborTraceForm (subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadCodedLatticeGeometry (subst_splitDiagVal)
open SpreadNeighborSplitWeak (subst_supported)
open SpreadOrthogonalProjector (subst_adjoint)
open SpreadMatrixTrace (same subst_same)
open GaussianRationalHorner (subst_qmul)
variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k u x y a b r m : PTm n}
variable {A B C D X Y : PTm n}

open GaussianRationalNaturalScale (naturalPoint)
open SpreadNeighborSplitWeak (modulus)
open SpreadCodedCyclotomicGramInverse (tower_modulus_eq tower_coprime_of_room)
open GaussianRationalHorner (ofGaussian subst_ofGaussian)
open ComplexLogarithmRemainder (oneCode)
open private matIntegral_matScale_inv from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedTowerHenselSeed

theorem residual_unit (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] le one (residualScale s e) ⋏ neg (dvd p (residualScale s e)) := by
  have room := tower_room s e hp a
  have h := tower_modulus_eq (Γ := Γ) s e
  have hn := (tower_coprime_of_room s e p hp room.andE₂).andE₁
  refine .andI (le_congr (.eqRefl one) h.eqSymm room.andE₁) (.impI (hn.wk.impE ?_))
  exact dvd_congr (d := p) h.wk Prf.hyp0

def divideForm (B q u : PTm n) := matScale (ofGaussian oneCode q) B u u

theorem divide_local (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le one q) (c : Γ ⊢[PRAAx] neg (dvd p q))
    (b : Γ ⊢[PRAAx] matIntegral p B u u) :
    Γ ⊢[PRAAx] matIntegral p (divideForm B q u) u u := by
  have h := matIntegral_matScale_inv hp hq c b
  have e : Γ ⊢[PRAAx] q * pw p zero ≐ q := by
    ipra_rw [pw_zero]
    ipra_ring
  ipra_rw [e] at h using [subst_matScale,subst_matIntegral,subst_ofGaussian]
  exact h

theorem divide_product (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] same (rightMap B D u u u) (matScale (naturalPoint q) (matId u) u u) u u) :
    Γ ⊢[PRAAx] same (rightMap (divideForm B q u) D u u u) (matId u) u u :=
  GaussianMatrixTransport.divide_left_inverse hq h

#print axioms residual_unit
#print axioms divide_local
#print axioms divide_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
