import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredLattice

/-! # Removing the common scale of measured columns

Dividing the Gram determinant by the square of the clearing to
the rank subtracts the clearing order once per column from the
row lattice. The residual Gram order is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 18300

namespace LeanProofs.IPRA.Analysis.RationalMeasuredLattice

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalFullRankSolver (fullColumns)
open RationalLocalClearing (gram_nonzero)
open RationalLocalLattice (rowLatticeVal subst_rowLatticeVal)
open RationalPrimeValuation (nonzero value value_power value_multiply subst_value)
open RationalPrimeValuationOrder (value_divide)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X L r c : PTm n}

def normalized (X L r c : PTm n) :=
  divide (determinant (gram X L r) r) (power (multiply c c) r)

def content (p X L r c : PTm n) :=
  rowLatticeVal p X L r - ZT.ofNat r * value p c

ipra_subst content [ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_value,subst_rowLatticeVal]

theorem normalized_order (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns X L r)
    (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] nonzero (normalized X L r c) ⋏
      ZT.eq (value p (normalized X L r c))
        (ZT.ofNat two * content p X L r c + residual p X L r) := by
  have sq := value_multiply p _ _ hp hc hc
  have scale := value_power p _ r hp sq.andE₁
  have q := value_divide p (determinant (gram X L r) r) _ hp (gram_nonzero rank) scale.andE₁
  have g := (gram_order hp rank).andE₂
  refine .andI q.andE₁ ?_
  unfold normalized content
  ipra_lc ZT.toZ_eq q.andE₂ + ZT.toZ_eq g - ZT.toZ_eq scale.andE₂ - 𝔞 r * ZT.toZ_eq sq.andE₂

theorem normalized_power_floor (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns X L r) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*e) * content p X L r c)
      (value p (power (normalized X L r c) e)) := by
  have order := normalized_order hp rank hc
  have scaled := value_power p _ e hp order.andE₁
  have h := residual_nonnegative hp rank
  ipra_zle 𝔞 e * zsl h with ZT.toZ_eq scaled.andE₂ + 𝔞 e * ZT.toZ_eq order.andE₂

#print axioms normalized_order
#print axioms normalized_power_floor

end LeanProofs.IPRA.Analysis.RationalMeasuredLattice
