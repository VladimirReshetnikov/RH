import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalRamifiedPrimeNorm
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSplitRootLift

/-!
# Compute the weighted Gaussian charge at every rational prime

At two use the ramified correction. At an inert prime use twice the
coordinate valuation. At a split prime compute a root of minus one
at the exact cutoff and add the two resulting factor valuations.
The branch is chosen from the actual prime's parity bits.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalPrimeCharges

open_ipra
open GaussianRationalMetric (qnormSq)
open GaussianRationalHorner (canonical qzero)
open GaussianSplitRootLift (splitRoot split_root_at_precision)
open GaussianRationalSplitPrimeNorm (leftValuation rightValuation)
open RationalPrimeValuation (value nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pick (b : PTm n) (x y : ZT n) : ZT n := ⟨sel b x.pos y.pos,sel b x.neg y.neg⟩

private theorem pick_zero {b : PTm n} (x y : ZT n) (h : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (pick b x y) y :=
  ZT.eq_of_parts (sel_zero h) (sel_zero h)

private theorem pick_one {b : PTm n} (x y : ZT n) (h : Γ ⊢[PRAAx] b ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (pick b x y) x :=
  ZT.eq_of_parts (sel_one h) (sel_one h)

/-- The sum of the local Gaussian charges with their residue degrees. -/
def computedValuation (p q : PTm n) : ZT n :=
  let r := splitRoot p q
  pick (par p)
    (pick (par (half p)) (ZT.ofNat two * GaussianRationalInertPrimeNorm.coefficientValuation p q)
      (leftValuation p q r + rightValuation p q r))
    (GaussianRationalRamifiedPrimeNorm.coefficientValuation q)

private theorem even_prime_is_two (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] par p ≐ zero) :
    Γ ⊢[PRAAx] p ≐ two := by
  have e := (half_par p).eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))
  exact (prime_eq_of_dvd hp (le_refl two) (dvd_of_eq e)).eqSymm

private theorem value_at_equal_prime {p r z : PTm n} (h : Γ ⊢[PRAAx] p ≐ r) :
    Γ ⊢[PRAAx] ZT.eq (value p z) (value r z) := by
  have same (a : PTm n) : Γ ⊢[PRAAx] val p a ≐ val r a := by
    ipra_congr (val (var 0) (var 1) : PTm 2) with [h,.eqRefl a]
      using [AnalyticNumberTheory.FactorVector.subst_val]
  exact ZT.eq_of_parts (same (zabs (numeratorOf z))) (same (denominatorOf z))

theorem squared_norm_valuation (p q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] canonical q) (hn : Γ ⊢[PRAAx] neg (q ≐ qzero)) :
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value p (qnormSq q)) (computedValuation p q) := by
  let r := splitRoot p q
  unfold computedValuation
  ipra_cases (par_cases p) as [even,odd] with [hp,hc,hn]
  · have h₂ := even_prime_is_two p hp even
    have v := GaussianRationalRamifiedPrimeNorm.squared_norm_valuation q hc hn
    exact .andI v.andE₁ (ZT.eq_trans (value_at_equal_prime (z := qnormSq q) h₂)
      (ZT.eq_trans v.andE₂ (ZT.eq_symm (pick_zero _ _ even))))
  ipra_cases (par_cases (half p)) as [splitCase,inertCase] with [hp,odd,hc,hn]
  · have hrt := split_root_at_precision p q hp odd splitCase
    have v := GaussianRationalSplitPrimeNorm.squared_norm_valuation p q r hp hc hn hrt
    exact .andI v.andE₁ (ZT.eq_trans v.andE₂ (ZT.eq_symm
      (ZT.eq_trans (pick_one _ _ odd) (pick_zero _ _ splitCase))))
  · have v := GaussianRationalInertPrimeNorm.squared_norm_valuation p q hp odd inertCase hc hn
    exact .andI v.andE₁ (ZT.eq_trans v.andE₂ (ZT.eq_symm
      (ZT.eq_trans (pick_one _ _ odd) (pick_one _ _ inertCase))))

theorem squared_norm_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (prime (var 0) ⟶ canonical (var 1) ⟶ neg (var 1 ≐ qzero) ⟶ nonzero (qnormSq (var 1)) ⋏
      ZT.eq (value (var 0) (qnormSq (var 1))) (computedValuation (var 0) (var 1))) :=
  closeUniv 2 (.impI (.impI (.impI (squared_norm_valuation _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianRationalPrimeCharges
