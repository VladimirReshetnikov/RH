import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZeroProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularRank

/-! # Bounding the discarded coefficient at the identity

Green's degree count is for a single level of size G. A projector can be
given on that level, or on the full simultaneous group of size N. In the
second case we compare relative dimensions by cross multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors)
open SpreadDualVolume (dimension)
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (block bits)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE eq_le)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq)
open RationalEnergyComparison (rescale_upper)
open RationalBlockTriangular (zeroMat)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (idempotent selectedRank rank_add_of_zero_product)
open RationalMatrixAlgebra (identityMat matEq matMul)
open RationalMatrixTraceAndProjectors (constantDiagonal)
open RationalProjectedEnergy.Regular (centralKernel coefficient_of_disjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r k s R b M x : PTm n}

theorem small_of_disjoint (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (split : Γ ⊢[PRAAx] le (R + goodMass p r k s M) (survivors p (dimension r k) s))
    (coeff : Γ ⊢[PRAAx] rationalLE (multiply (natCode (survivors p (dimension r k) s)) x) (natCode R)) :
    let d := dimension r k
    let K := coefficient b
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*d)) p) →
    (Γ ⊢[PRAAx] le (block p d*bits (K*K)) s) →
    (Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*pw b (num 8))) x) (natCode one)) := by
  intro d K level places
  have pos := SpreadSingular.nonempty p d s
    (.andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp))
  have price := (rank_of_disjoint p r k s R b M hp hb hm hn split level places).andE₂
  apply rescale_upper pos _ coeff
  apply Common.mul_cancel_le Common.one_le_two
  exact le_congr (by unfold coefficient; ipra_pow_eq) (by ipra_ring) price

theorem small_of_diagonal {P : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (idem : Γ ⊢[PRAAx] idempotent P (survivors p (dimension r k) s))
    (diag : Γ ⊢[PRAAx] constantDiagonal P (survivors p (dimension r k) s) x) :
    let d := dimension r k
    let K := coefficient b
    let G := survivors p d s
    (Γ ⊢[PRAAx] le (RationalIdempotentBasis.rank P G + goodMass p r k s M) G) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*d)) p) →
    (Γ ⊢[PRAAx] le (block p d*bits (K*K)) s) →
    (Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*pw b (num 8))) x) (natCode one)) := by
  intro d K G split
  exact small_of_disjoint hp hb hm hn split
    (eq_le (rationalEq_of_eq (RationalIdempotentBasis.diagonal_rank idem diag)))

theorem small_of_killed {P W j : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (idem : Γ ⊢[PRAAx] idempotent P (survivors p (dimension r k) s))
    (diag : Γ ⊢[PRAAx] constantDiagonal P (survivors p (dimension r k) s) x) :
    let d := dimension r k
    let K := coefficient b
    let G := survivors p d s
    (Γ ⊢[PRAAx] matEq (matMul P W G G j) (zeroMat G j) G j) →
    (Γ ⊢[PRAAx] le (goodMass p r k s M) (selectedRank (identityMat G) W G j)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*d)) p) →
    (Γ ⊢[PRAAx] le (block p d*bits (K*K)) s) →
    (Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*pw b (num 8))) x) (natCode one)) := by
  intro d K G kill width
  have bound := rank_add_of_zero_product (sym G) (pivots G) (sym G) (pivots G) kill
  exact small_of_diagonal hp hb hm hn idem diag (le_trans (add_le_add_left _ width) bound)

/-- Either prime can supply the one-level estimate. The regular kernel
itself is indexed by the simultaneous group. -/
theorem small_of_kernel {c : PTm 2} {q ℓ P w : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (hq : Γ ⊢[PRAAx] le two q) (hℓ : Γ ⊢[PRAAx] le two ℓ) :
    let d := dimension r k
    let K := coefficient b
    let G := survivors p d s
    let N := Simultaneous.total q ℓ d s
    (Γ ⊢[PRAAx] idempotent P N) →
    (Γ ⊢[PRAAx] matEq P (centralKernel c N (Simultaneous.args q ℓ d s) w) N N) →
    (Γ ⊢[PRAAx] le (G*RationalIdempotentBasis.rank P N + N*goodMass p r k s M) (N*G)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*d)) p) →
    (Γ ⊢[PRAAx] le (block p d*bits (K*K)) s) →
    (Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*pw b (num 8))) (inst2 c zero w)) (natCode one)) := by
  intro d K G N idem model split
  have h := coefficient_of_disjoint hq hℓ idem model split
  exact small_of_disjoint hp hb hm hn h.andE₁ h.andE₂

theorem small_of_killed_kernel {c : PTm 2} {q ℓ P w W j : PTm n}
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (hq : Γ ⊢[PRAAx] le two q) (hℓ : Γ ⊢[PRAAx] le two ℓ) :
    let d := dimension r k
    let K := coefficient b
    let G := survivors p d s
    let N := Simultaneous.total q ℓ d s
    (Γ ⊢[PRAAx] idempotent P N) →
    (Γ ⊢[PRAAx] matEq P (centralKernel c N (Simultaneous.args q ℓ d s) w) N N) →
    (Γ ⊢[PRAAx] matEq (matMul P W N N j) (zeroMat N j) N j) →
    (Γ ⊢[PRAAx] le (N*goodMass p r k s M) (G*selectedRank (identityMat N) W N j)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*d)) p) →
    (Γ ⊢[PRAAx] le (block p d*bits (K*K)) s) →
    (Γ ⊢[PRAAx] rationalLE (multiply (natCode (two*pw b (num 8))) (inst2 c zero w)) (natCode one)) := by
  intro d K G N idem model kill width
  have bound := rank_add_of_zero_product (sym N) (pivots N) (sym N) (pivots N) kill
  refine small_of_kernel hp hb hm hn hq hℓ idem model ?_
  unfold RationalIdempotentBasis.rank
  ipra_le sl width + 𝔞 G * sl bound

#print axioms small_of_disjoint
#print axioms small_of_diagonal
#print axioms small_of_killed
#print axioms small_of_kernel
#print axioms small_of_killed_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
