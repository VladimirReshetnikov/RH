import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPlaces

/-! Discharge the local trace agreement for the rank-one ordinary reference, with the actual split evaluations and the full 2φ(q) coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)
variable (P Q : PTm 1)

open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)

private def side (p q i j N : PTm n) :=
  coefficient p q i j * ap2 (sumF productBody) N
    (pairT (pairT p q) (pairT (rem i (phi q)) (rem j (phi q))))

private theorem gram_prefix (y i j N : PTm n) :
    let p := inst1 P y
    let q := inst1 Q y
    Γ ⊢[PRAAx] inst2 (gram (basis P Q)) i (data zero N j y) ≐ side p q i j N + side p q j i N := by
  dsimp only
  unfold gram data side
  refine (contract_at _ _ _ _ _ _).eqTrans ?_
  ipra_sum_lin on N [_ht] using [subst_coefficient,subst_inst1,phi]
  ipra_rw [summand_at,pair_at,product_at,product_at]
  have one_at : inst2 (one : PTm 2) (var 0 : PTm (n+1)) zero = one := by simp [inst2,one]
  rw [one_at]
  unfold plusAt minusAt coefficient
  ipra_ring

theorem gram_at (y i j : PTm n) :
    let p := inst1 P y
    let q := inst1 Q y
    Γ ⊢[PRAAx] inst2 (gram (basis P Q)) i (data zero (phi q) j y) ≐ total p q i j :=
  gram_prefix P Q y i j (phi (inst1 Q y))

theorem agrees_at (y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime (inst1 P y))
    (hq : Γ ⊢[PRAAx] le two (inst1 Q y))
    (ap : Γ ⊢[PRAAx] rem (inst1 P y) (progression (inst1 Q y)) ≐ one) :
    let p := inst1 P y
    let q := inst1 Q y
    Γ ⊢[PRAAx] agrees (basis P Q) (reference q) (width q) (p*p) zero (phi q) y := by
  dsimp only
  unfold agrees row
  ipra_enter [hj,hi] with [hp,hq,ap] using [subst_reference,subst_holds,subst_cell,subst_data,
    subst_width,subst_progression,subst_inst1,Fermat.subst_prime,phi]
  ipra_rw [gram_at] using [subst_holds]
  exact tensor_metric hp hq ap hi hj

#print axioms gram_at
#print axioms agrees_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
