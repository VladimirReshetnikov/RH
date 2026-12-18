import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFiniteRows
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogPriceCongruence
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCoverUnits
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Foundations.SignedIncidence

/-! # The finite lift with all factors equal to one

Every entry has vanishing valuation, and even after rounding the
logarithmic price of the finite representative is nonpositive. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalFinitePart

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Foundations.SignedIncidence (constant_sum)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLogarithmRate (rounded_nonpositive)
open RationalPositiveCover (scalar_one_parts)
open RationalPrimeValuation (value subst_value)
open RationalPrimeValuationOrder (value_one)
open RationalProductValues (total values_at)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalValueClearing (fraction fraction_cross subst_fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N : PTm n}

theorem keep_one (N : PTm n) : Γ ⊢[PRAAx] keep N one ≐ one :=
  le_antisymm (dvd_le' (Common.pos_of_one_le (positive N one)) (divides N (le_refl one))
    (Common.succ_pos zero)) (positive _ _)

theorem part_one (N : PTm n) : Γ ⊢[PRAAx] part N scalarOne ≐ fraction one one := by
  have e := scalar_one_parts (Γ := Γ)
  unfold part
  ipra_rw [e.andE₁,e.andE₂,keep_one N] using [subst_fraction,subst_keep]

theorem logPrice_one (N D : PTm n) :
    Γ ⊢[PRAAx] zle (logPrice (part N scalarOne) D) (ZT.ofNat zero) := by
  refine rounded_nonpositive _ _ (live N scalarOne) ?_
  ipra_rw [part_one N] using [subst_zabs,subst_numeratorOf,subst_denominatorOf]
  have e := fraction_cross one (Γ := Γ) (le_refl one)
  have cmp := (Common.mul_one_right _).eqSymm.eqTrans (e.eqTrans (Common.mul_one_right _))
  exact le_congr (.eqRefl _) cmp (le_refl _)

theorem finiteRow_one (u N D : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] zle ((finiteRow scalarOne u N D).val i x) (ZT.ofNat zero) := by
  change Γ ⊢[PRAAx] zle ((logPrice
    (part (Syn.shift N) (inst2 scalarOne (var 0) (Syn.shift u))) (Syn.shift D)).subst ![i,x]) _
  rw [inst2,subst_scalarOne,subst_logPrice,subst_part,subst_scalarOne]
  exact logPrice_one _ _

theorem family_one (i N u : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] ZT.eq (value p (inst2 (family scalarOne) i (pairT N u))) (ZT.ofNat zero) := by
  ipra_rw [entry] using [subst_value,ZT.subst_eq]
  rw [inst2,subst_scalarOne]
  ipra_cases lt_or_le p N as [hi,late] with [hp]
  · apply ZT.derive
    rw [ZT.toZ_eq (value_part _ hp hi),ZT.toZ_eq (value_one _ hp).andE₂]
    rfl
  · exact value_tail _ hp late

theorem total_one (m N u : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    ZT.toZ Γ (total (family scalarOne) p m (pairT N u)) = 0 := by
  unfold total
  refine (constant_sum (K := ZT.ofNat zero) ?_).trans ?_
  · ipra_enter [_hi] with [hp] using [subst_prime,subst_pairT,ZT.subst_ofNat]
    apply ZT.derive
    rw [ZT.toZ_eq (values_at _ _ _ _),ZT.toZ_eq (family_one _ _ _ hp)]
  · simp

#print axioms logPrice_one
#print axioms finiteRow_one
#print axioms family_one
#print axioms total_one

end LeanProofs.IPRA.Analysis.RationalFinitePart
