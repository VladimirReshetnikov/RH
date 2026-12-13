import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitWeakSeed

/-!
# Lifting a split chart on the ordinary tower

In the chart U, entries outside the mixed pairing and residual square vanish
modulo p^(m+2). A p-integral inverse of U then supplies the initial Hensel
approximation, including at nontrivial split rank.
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

open GaussianRationalRightMapRank (rightMap)
open SpreadNeighborOrdinaryConductor
  (bases exponents bases_guard conductor tower_conductor degree_totient subst_conductor)
open SpreadCodedCyclotomicGramInverse (towerAlpha towerBeta iterWidth)
open SpreadCodedTowerHenselSeed
  (general_lattice_inverse_pair matIntegral_of_integerCells matIntegral_congr_dim)

theorem tower_width (s e : PTm n) :
    Γ ⊢[PRAAx] two * iterWidth bases (exponents towerAlpha towerBeta) (num 5) (pairT s e)
      ≐ width s e := by
  let x := pairT s e
  have a : Γ ⊢[PRAAx] inst1 towerAlpha x ≐ succ (succ (succ s)) := by
    simp only [towerAlpha, inst1, PTm.subst_succ, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (congrSucc (congrSucc (fst_pair s e)))
  have b : Γ ⊢[PRAAx] inst1 towerBeta x ≐ succ e := by
    simp only [towerBeta, inst1, PTm.subst_succ, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
    exact congrSucc (snd_pair s e)
  have c : Γ ⊢[PRAAx] conductor (inst1 towerAlpha x) (inst1 towerBeta x) ≐ modulus s e := by
    refine Prf.eqTrans ?_ (tower_conductor s e).eqSymm
    ipra_congr (conductor (var 0) (var 1) : PTm 2) with [a, b] using [subst_conductor]
  refine congrMul (.eqRefl two) ((degree_totient towerAlpha towerBeta x).eqTrans ?_)
  ipra_congr (phi (var 0) : PTm 1) with [c] using [phi]

theorem tower_integral (s e : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] matIntegral p (towerLattice s e) (width s e) (width s e) := by
  have h := general_lattice_inverse_pair (Γ := Γ) bases (exponents towerAlpha towerBeta)
    (num 5) (pairT s e) (bases_guard (num 5) _)
  exact matIntegral_congr_dim (tower_width s e) (tower_width s e)
    (matIntegral_of_integerCells hp h.andE₂.andE₁)

theorem hensel_of_model (s e U p k m F r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] le (succ (num 4 * phi (modulus s e))) p)
    (hu : Γ ⊢[PRAAx] matIntegral p U (width s e) (width s e))
    (hc : Γ ⊢[PRAAx] canonicalCells F (width s e) (width s e))
    (hf : Γ ⊢[PRAAx] matIntegral p F (width s e) (width s e))
    (inv : Γ ⊢[PRAAx] same (rightMap U F (width s e) (width s e) (width s e))
      (matId (width s e)) (width s e) (width s e))
    (h : Γ ⊢[PRAAx] model p m k (gram s e U) (width s e)) :
    let N := width s e
    let G' := neighbor s e U p k
    let K := towerLattice s e
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) m (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p m (matSub Fr F N N) N N := by
  have first := seed hp (canonical_of_self_adjoint (tower_lattice_self_adjoint s e))
    (tower_integral s e hp) hu hf inv h
  exact tower_lift s e U p k m F r hp hm room first.andE₁ hc hf first.andE₂

#print axioms tower_integral
#print axioms hensel_of_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitWeak
