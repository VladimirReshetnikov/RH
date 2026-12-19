import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableConjugate
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeConjugation

/-! A nonsingular rational basis has a two-sided inverse at the same dimension, including dimension zero. -/

set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalPrimeValuation (nonzero subst_nonzero ratio subst_ratio congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product determinant_product)
open TerminalIndexedMatrix (lift subst_lift refl symm compose assoc trans mul same sameRow lift_product)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalLatticeSpan (coords subst_coords solved equal_det)
open TerminalWeightedOrbit (maps subst_maps)
open TerminalWeightedScalar (matrix row get subst_matrix)
open private nonzero_right_of_product from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeConjugation

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverse (B m : PTm n) := coords B (unit m) m
ipra_subst inverse [subst_coords,subst_unit]

theorem left_unit (p U m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] same (mul (lift (unit m) m) (lift U m) m) (lift U m) m := by
  refine trans (TerminalLatticeMap.identity p U m hp).andE₂ ?_
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_lift,subst_unit,TerminalIndexedMatrix.subst_mul]
  exact TerminalIndexedCompanion.identity _ _ _ _ hi hj

theorem right_inverse (p B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] same (mul (lift B m) (lift (inverse B m) m) m) (lift (unit m) m) m :=
  symm (solved p B (unit m) m hp hn)

theorem inverse_nonsingular (p B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (inverse B m) m) := by
  let V := inverse B m
  have e := equal_det (product B V m) (unit m) m (trans (lift_product B V m) (right_inverse p B m hp hn))
  have q := congr_value p (determinant (product B V m) m) (determinant (unit m) m) hp (TerminalStandardPower.basis p m hp).andE₁ e
  let a := determinant B m
  let b := determinant V m
  have nz := congr_value p (RationalArithmetic.multiply a b) (determinant (product B V m) m)
    hp q.andE₁ (Prf.eqSymm (determinant_product B V m))
  exact nonzero_right_of_product a b nz.andE₁

theorem left_inverse (p B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] same (mul (lift (inverse B m) m) (lift B m) m) (lift (unit m) m) m := by
  let V := inverse B m
  let W := inverse V m
  have k := right_inverse p V m hp (inverse_nonsingular _ _ _ hp hn)
  have u := trans (symm (TerminalLatticeMap.identity p B m hp).andE₂) (left_unit p B m hp)
  have l := trans (symm u) (compose (refl (lift B m) m) (symm k))
  have a := symm (assoc (lift B m) (lift V m) (lift W m) m (Γ := Γ))
  have b := compose (right_inverse p B m hp hn) (refl (lift W m) m)
  have eq := trans l (trans a (trans b (left_unit p W m hp)))
  unfold W at eq
  have result := trans (compose (refl (lift V m) m) eq) k
  exact result

#print axioms left_unit
#print axioms right_inverse
#print axioms inverse_nonsingular
#print axioms left_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
