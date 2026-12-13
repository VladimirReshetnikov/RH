import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleShared

/-! The prime-free cofactor clears the part of the orbit
spacing away from p. The reduced denominator of the scaled
entry therefore divides the p-part of the spacing. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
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
open private reduced_dvd from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedDivisor

variable {n : ℕ} {Γ : List (Fm PTm n)}

def part (p R : PTm n) := pw p (val p R)
ipra_subst part

theorem part_positive (p R : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (part p R) :=
  Common.one_le_of_pos (pw_val_pos hp.andE₁)

theorem part_bound (p R : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (part p R) R :=
  dvd_le' (pw_val_pos hp.andE₁) val_dvd (Common.pos_of_one_le hr)

theorem cleared_divides (p R x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] dvd (denominatorOf x) R) :
    Γ ⊢[PRAAx] dvd (denominatorOf (multiply (normalize (ZT.ofNat (cofactor p R)) one) x))
      (part p R) := by
  let d := denominatorOf x
  let a := ZT.ofNat (quo R d) * numeratorOf x
  have hd := eq_of_dvd' (positive_form (denominator_positive x)) h
  have e : Γ ⊢[PRAAx] part p R * cofactor p R ≐ d * quo R d :=
    (Valuation.cof_eq hp.andE₁).eqSymm.eqTrans hd
  have t := part_positive p R hp
  have r := represents_multiply (Γ := Γ) (normalize (ZT.ofNat (cofactor p R)) one) x _ _ one d
    (normalize_preserves_value _ _ (le_refl one)) (represents_self x)
  have z := RationalFiniteSum.canonical_equal _ (normalize a (part p R)) _ _ _ _
    (multiply_guard _ _) (RationalNormalForm.normalize_well_formed _ _ t)
    r (normalize_preserves_value _ _ t)
    (Common.one_le_mul _ _ (le_refl one) (denominator_positive x)) t
    (by ipra_lc [a,d] ZT.toZ Γ (numeratorOf x) * natEq e)
  exact dvd_congr_left (congrSucc (congrSnd z.eqSymm)) (reduced_dvd a _ t)

#print axioms part_positive
#print axioms part_bound
#print axioms cleared_divides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
