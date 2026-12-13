import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedSplitNeighborDeterminant

/-!
# Adapted split neighbors of the ordinary tower

An auxiliary change of basis U precedes the split scaling. Isotropy belongs to
the adapted Gram matrix, so no isotropy of the original tower basis is needed.
A unit determinant norm for U is needed only for the exact determinant comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalSyntheticDivision (qone qmul_congr subst_qone)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalNaturalScale (naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedLatticeGeometry

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalConjugation (point)
open GaussianScalarDeterminant (scalarDet)
open SpreadCodedSplitNeighborDeterminant
open SpreadCodedKroneckerDeterminant (detDisc)
open SpreadCodedMatrixAlgebra
open SpreadCodedTowerHenselSeed (towerLatticeInv henselLiftOfApprox
  tower_conductor_hensel_at_precision_of_room)
open SpreadCodedCyclotomicGramInverse (towerLattice ordinary_tower_discriminant_coprime_of_room)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadOrthogonalProjector (adjoint)
open SpreadMatrixTrace (same chain pre flip)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

/-- The weak split hypothesis suffices in the same package as the determinant laws. -/
theorem package {p k G N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le (k+k) N)
    (h : Γ ⊢[PRAAx] adapted p k G N)
    (hs : Γ ⊢[PRAAx] same (adjoint G N N) G N N) :
    let G' := scaled p k G N
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ same (adjoint G' N N) G' N N ⋏
      scalarDet G' N ≐ scalarDet G N ⋏ detDisc G' N ≐ detDisc G N := by
  have h1 := le_trans (le_succ_self one) hp.andE₁
  exact .andI (integral hp h) (.andI (self_adjoint_pull _ hs)
    (.andI (coded_split_neighbor_det p k G N h1 hk) (coded_split_neighbor_detDisc p k G N h1 hk)))

theorem determinant {p k K U N : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le (k+k) N)
    (hu : Γ ⊢[PRAAx] qmul (point (scalarDet U N)) (scalarDet U N) ≐ qone) :
    let G' := scaled p k (pull K U N) N
    Γ ⊢[PRAAx] scalarDet G' N ≐ scalarDet K N ⋏ detDisc G' N ≐ detDisc K N := by
  have hd := (coded_split_neighbor_det p k (pull K U N) N
      (le_trans (le_succ_self one) hp.andE₁) hk).eqTrans
    (coded_isometry_det_eq_of_unit_norm K _ U N (same_refl _ _ _) hu)
  exact .andI hd (detDisc_of_scalarDet_eq _ _ N hd)

def modulus (s e : PTm n) := num 18480 * (num 3 * pw (num 3) e * pw two s)
def width (s e : PTm n) := two * phi (modulus s e)
def gram (s e U : PTm n) := pull (towerLattice s e) U (width s e)
def neighbor (s e U p k : PTm n) := scaled p k (gram s e U) (width s e)

theorem tower_determinant (s e U p k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (room : Γ ⊢[PRAAx] le (succ (num 4 * phi (modulus s e))) p)
    (hk : Γ ⊢[PRAAx] le (k+k) (width s e))
    (hu : Γ ⊢[PRAAx] qmul (point (scalarDet U (width s e))) (scalarDet U (width s e)) ≐ qone) :
    let G' := neighbor s e U p k
    let N := width s e
    Γ ⊢[PRAAx] scalarDet G' N ≐ scalarDet (towerLattice s e) N ⋏
      detDisc G' N ≐ detDisc (towerLattice s e) N ⋏ neg (rem (detDisc G' N) p ≐ zero) := by
  have h := determinant (K := towerLattice s e) hp hk hu
  have good := ordinary_tower_discriminant_coprime_of_room s e p hp room
  exact .andI h.andE₁ (.andI h.andE₂
    (.impI (.impE good.wk ((congrAp2 remF h.andE₂.wk (.eqRefl p)).eqSymm.eqTrans Prf.hyp0))))

theorem tower_lift (s e U p k m F r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] le (succ (num 4 * phi (modulus s e))) p)
    (hint : Γ ⊢[PRAAx] matIntegral p (neighbor s e U p k) (width s e) (width s e))
    (hc : Γ ⊢[PRAAx] canonicalCells F (width s e) (width s e))
    (hf : Γ ⊢[PRAAx] matIntegral p F (width s e) (width s e))
    (seed : Γ ⊢[PRAAx] matDivisible p m
      (matSub (pull (neighbor s e U p k) F (width s e)) (towerLattice s e)
        (width s e) (width s e)) (width s e) (width s e)) :
    let N := width s e
    let G' := neighbor s e U p k
    let K := towerLattice s e
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) m (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p m (matSub Fr F N N) N N := by
  have hG := self_adjoint_pull (Γ := Γ) U (tower_lattice_self_adjoint s e)
  exact .andI hint (tower_conductor_hensel_at_precision_of_room s e p m (neighbor s e U p k) F r
    hp hm room (self_adjoint_pull _ hG) hc hf seed)

#print axioms package
#print axioms tower_determinant
#print axioms tower_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak
