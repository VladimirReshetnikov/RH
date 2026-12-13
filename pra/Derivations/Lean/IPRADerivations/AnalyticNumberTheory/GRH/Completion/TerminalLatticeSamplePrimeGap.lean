import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDenominator

/-! Only the p-part of the spacing enters the integer test.
For p-part one integrality follows from divisibility alone.
Otherwise pay for linear precision in the remaining p-power. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Valuation (val pw_val_pos val_dvd)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply multiply_guard)
open RationalIntegerNormalization (normalize positive_form normalize_preserves_value)
open RationalArgmin (denominator_positive)
open RationalRepresentations (represents_multiply represents_self)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')
open TerminalLatticeMixed (cofactor)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open TerminalLatticeSource (linearGap linear_paid integer_gap tolerance)
open TerminalLatticeChart (nearInteger)
open TerminalLatticeMixed (weightAt charged scaled closer)
open RationalGaussianEmbedding (embed embed_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem part_paid (p R : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (linearGap (part p R)) (tolerance R) :=
  le_trans (mul_le_mul_left _ (Order.succ_le_succ (part_bound p R hp hr))) (linear_paid R hr)

theorem test_part (p R x z D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one R)
    (d : Γ ⊢[PRAAx] dvd (denominatorOf x) R)
    (hd : Γ ⊢[PRAAx] le (tolerance R) D)
    (e : Γ ⊢[PRAAx] distanceBounded (scaled (cofactor p R) (embed x)) z one D)
    (w : Γ ⊢[PRAAx] lt one (part p R) ⟶ nearInteger z (linearGap (part p R))) :
    Γ ⊢[PRAAx] denominatorOf (multiply (normalize (ZT.ofNat (cofactor p R)) one) x) ≐ one := by
  have b := dvd_le' (positive_form (denominator_positive _)) (cleared_divides p R x hp d)
    (pw_val_pos hp.andE₁)
  ipra_cases (lt_or_le one (part p R)) as [required,unit] with [hp,hr,b,hd,e,w]
  · have q := Common.one_le_mul (Γ := lt one (part p R) :: Γ) _ _ (le_add_left one one) (Common.one_le_succ (part p R))
    have h := closer _ _ one _ (Common.one_le_succ (part p R))
      (distance_radius_mono_den q (le_trans (part_paid p R hp hr) hd) e) (w.impE required)
    unfold scaled at h
    ipra_rw [← embed_multiply (normalize (ZT.ofNat (cofactor p R)) one) x] at h
    exact integer_gap _ _ (multiply_guard _ _) b h
  · exact le_antisymm (le_trans b unit) (denominator_positive _)

theorem charged_part (p R c j x z D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one R)
    (d : Γ ⊢[PRAAx] dvd (denominatorOf (charged c x j)) R)
    (hd : Γ ⊢[PRAAx] le (tolerance R) D)
    (e : Γ ⊢[PRAAx] distanceBounded (scaled (cofactor p R) (embed (charged c x j))) z one D)
    (w : Γ ⊢[PRAAx] lt one (part p R) ⟶ nearInteger z (linearGap (part p R))) :
    Γ ⊢[PRAAx] denominatorOf (multiply (weightAt (cofactor p R) c j) x) ≐ one :=
  (congrSucc (congrSnd (RationalAlgebra.multiply_associative _ _ _))).eqTrans
    (test_part p R _ z D hp hr d hd e w)

#print axioms part_paid
#print axioms test_part
#print axioms charged_part

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
