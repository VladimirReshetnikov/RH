import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComplementValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledLattice
import IPRADerivations.Core.IntOrder

/-! # A scaled power preserving a full lattice

If p^(−t) (q M)^(e P) preserves a full local lattice of rank e,
cancelling e gives the bound on (det M)^P with the scalar contribution
e P times the valuation of q. The threshold t may be signed.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalCyclicAction renaming power → matrixPower
open RationalMatrixScaling (scaleMat determinant_scaleMat)
open RationalMatrixValuation (determinant_cyclic_power)
open RationalPrimeValuation (nonzero value value_power value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_power_floor (p M e P q : PTm n) (t : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le one e)
    (hm : Γ ⊢[PRAAx] nonzero (determinant M e)) (hq : Γ ⊢[PRAAx] nonzero q)
    (stable : Γ ⊢[PRAAx] scaledLattice p (matrixPower (scaleMat q M e e) e (e*P)) e t) :
    Γ ⊢[PRAAx] zle t (value p (scalarPower (determinant M e) P) + ZT.ofNat (e*P)*value p q) := by
  have scalar := value_power p q e hp hq
  have prod := value_multiply _ _ _ hp scalar.andE₁ hm
  have det := congr_value _ _ _ hp prod.andE₁ (determinant_scaleMat q M e)
  have pow := value_power _ _ (e*P) hp det.andE₁
  have act := congr_value _ _ _ hp pow.andE₁ (determinant_cyclic_power _ _ _)
  have floor := scaled_lattice_floor _ _ _ _ hp act.andE₁ stable
  refine IntOrder.zle_scale_cancel he (IntOrder.zle_congr rfl ?_ floor)
  simp only [ZT.toZ_eq act.andE₂,ZT.toZ_eq pow.andE₂,ZT.toZ_eq det.andE₂,
    ZT.toZ_eq prod.andE₂,ZT.toZ_eq scalar.andE₂,ZT.toZ_eq (value_power p _ P hp hm).andE₂,
    ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

theorem scaled_product_floor (p M e P g u v : PTm n) (t : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le one e)
    (hm : Γ ⊢[PRAAx] nonzero (determinant M e))
    (hg : Γ ⊢[PRAAx] nonzero g) (hv : Γ ⊢[PRAAx] nonzero v)
    (stable : Γ ⊢[PRAAx] scaledLattice p
      (matrixPower (scaleMat (multiply (scalarPower g u) v) M e e) e (e*P)) e t) :
    Γ ⊢[PRAAx] zle t (value p (scalarPower (determinant M e) P) +
      ZT.ofNat (e*P)*(ZT.ofNat u*value p g + value p v)) := by
  have pow := value_power p g u hp hg
  have mul := value_multiply _ _ _ hp pow.andE₁ hv
  refine IntOrder.zle_congr rfl ?_ (scaled_power_floor _ _ _ _ _ _ hp he hm mul.andE₁ stable)
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq mul.andE₂,ZT.toZ_eq pow.andE₂]

#print axioms scaled_power_floor
#print axioms scaled_product_floor

end LeanProofs.IPRA.Analysis.RationalLocalLattice
