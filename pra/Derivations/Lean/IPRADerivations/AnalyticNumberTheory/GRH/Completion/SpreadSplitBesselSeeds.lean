import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCoefficient

/-! # Discarded coefficient tests from retained seed columns

The weight estimate only needs enough independent columns in the
retained space. One may count the seeds themselves or all their
two-sided translates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors)
open SpreadDualVolume (dimension)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (selectedRank)
open RationalMatrixAlgebra (identityMat matEq matMul)
open RationalProjectedEnergy (ProjectionData)
open RationalProjectedEnergy.Regular (ideal ideal_complement ideal_complement_kills)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r k s b M q ℓ : PTm n}

theorem coefficients_of_retained (D : ProjectionData n) (W j Y m : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (hq : Γ ⊢[PRAAx] le two q) (hℓ : Γ ⊢[PRAAx] le two ℓ) :
    let d := dimension r k
    let K := coefficient b
    let G := survivors p d s
    let N := Simultaneous.total q ℓ d s
    let u := Simultaneous.args q ℓ d s
    let P := RationalIndependentColumns.complement (ideal W N j u) N
    (Γ ⊢[PRAAx] matEq (matMul P Y N N m) (zeroMat N m) N m) →
    (Γ ⊢[PRAAx] le (N*goodMass p r k s M) (G*selectedRank (identityMat N) Y N m)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*d)) p) →
    (Γ ⊢[PRAAx] le (block p d*bits (K*K)) s) →
    (Γ ⊢[PRAAx] (D.fromSeeds W j N u).coefficientTests N u b) := by
  intro d K G N u P kill width level places
  refine .andI (D.fromSeeds_central W j d s hq hℓ) (.andI (D.fromSeeds_idempotent W j d s hq hℓ) ?_)
  exact small_of_killed_kernel (s := s) hp hb hm hn hq hℓ (ideal_complement W j N u).andE₁
    (D.fromSeeds_model W j d s hq hℓ) kill width level places

theorem coefficients_of_seeds (D : ProjectionData n) (W j : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (hq : Γ ⊢[PRAAx] le two q) (hℓ : Γ ⊢[PRAAx] le two ℓ) :
    let d := dimension r k
    let K := coefficient b
    let G := survivors p d s
    let N := Simultaneous.total q ℓ d s
    let u := Simultaneous.args q ℓ d s
    (Γ ⊢[PRAAx] le (N*goodMass p r k s M) (G*selectedRank (identityMat N) W N j)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*d)) p) →
    (Γ ⊢[PRAAx] le (block p d*bits (K*K)) s) →
    (Γ ⊢[PRAAx] (D.fromSeeds W j N u).coefficientTests N u b) :=
  coefficients_of_retained (s := s) D W j W j hp hb hm hn hq hℓ
    (ideal_complement_kills W j (dimension r k) s hq hℓ)

theorem coefficients_of_seed_orbit (D : ProjectionData n) (W j : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (hq : Γ ⊢[PRAAx] le two q) (hℓ : Γ ⊢[PRAAx] le two ℓ) :
    let d := dimension r k
    let K := coefficient b
    let G := survivors p d s
    let N := Simultaneous.total q ℓ d s
    let u := Simultaneous.args q ℓ d s
    (Γ ⊢[PRAAx] le (N*goodMass p r k s M)
      (G*selectedRank (identityMat N) (RationalProjectedEnergy.Regular.orbit W N j u) N (j*N*N))) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*d)) p) →
    (Γ ⊢[PRAAx] le (block p d*bits (K*K)) s) →
    (Γ ⊢[PRAAx] (D.fromSeeds W j N u).coefficientTests N u b) := by
  intro d K G N u
  exact coefficients_of_retained (s := s) D W j _ _ hp hb hm hn hq hℓ (ideal_complement W j N u).andE₂

#print axioms coefficients_of_retained
#print axioms coefficients_of_seeds
#print axioms coefficients_of_seed_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
