import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussConductorFrequency

/-! The two stabilizers give a common native Fourier bound on every
nonunit of the full selected quadratic twist modulus. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussNonunitFrequency

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (cop_symm)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_both)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_same)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationDenominator separationPrecision separation_denominator_positive)
open GeneratedExponentTables (count)
open RawExponentTableProgram (totientT)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces)
open TwistThetaGaussConductorFrequency (conductor_nonunit_frequency_bound)
open TwistThetaGaussFrequency (frequencySum)
open TwistThetaGaussQuadraticFrequency (prime_multiple_frequency_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nonunitBudget (q d : PTm n) : PTm n :=
  (q*d)*(pw (num 3) (num 8)*cyclicProductBudget)*separationDenominator (totientT q)

private theorem prime_multiple (d k : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (hn : Γ ⊢[PRAAx] neg (gcd k d ≐ one)) :
    Γ ⊢[PRAAx] rem k d ≐ zero := by
  refine .orE (eq_or_ne (rem k d) zero) Prf.hyp0 ?_
  ipra_branch ha with [hd, hn]
  exact .botE _ (hn.impE (cop_symm (Common.pos_of_two_le hd.andE₁) (gcd_prime hd ha)))

theorem nonunit_frequency_bound (Q target d c p k s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hn : Γ ⊢[PRAAx] neg (gcd k (conductor Q target*d) ≐ one))
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    Γ ⊢[PRAAx] bounded (frequencySum q o d c p k) (nonunitBudget q d) (unit s) := by
  intro q o
  refine .orE (eq_or_ne (gcd k q) one) ?_ ?_
  · ipra_branch hq with [hQ, ht, hd, hodd, hcop, hn, hc]
    have chosen := selected_induces Q target hQ ht
    have qpos := Common.pos_of_one_le chosen.andE₁
    have dpos := Common.pos_of_two_le hd.andE₁
    have nd : (gcd k q ≐ one) :: Γ ⊢[PRAAx] neg (gcd k d ≐ one) := by
      ipra_enter [hdUnit] with [hn, qpos, dpos, hq]
      exact hn.impE (cop_both qpos dpos hq hdUnit)
    have multiple := prime_multiple d k hd nd
    have upper := prime_multiple_frequency_bound q o d c p k s qpos chosen.andE₂.andE₂.andE₁
      hd hodd hcop multiple hc
    let A := (q*d)*(pw (num 3) (num 8)*cyclicProductBudget)
    have enlarges : (gcd k q ≐ one) :: Γ ⊢[PRAAx] le A (nonunitBudget q d) :=
      le_congr (Common.mul_one_right A) (.eqRefl _)
        (mul_le_mul_left A (separation_denominator_positive _ (Common.one_le_of_pos (phi_pos qpos))))
    exact bounded_radius_mono_same (unit_positive s) enlarges upper
  · ipra_branch hq with [hQ, ht, hd, hodd, hcop, hs, hc]
    exact conductor_nonunit_frequency_bound Q target d c p k s hQ ht hd hodd hcop hq hs hc

#print axioms nonunit_frequency_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussNonunitFrequency
