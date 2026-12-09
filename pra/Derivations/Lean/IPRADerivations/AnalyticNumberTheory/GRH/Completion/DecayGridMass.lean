import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayGridExample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistGridObstruction
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.PrimePowerMangoldt
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.CoprimePairs
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Euler
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicChebyshev

/-!
# The concrete twisted source has a nonzero prime row

`TwistGridObstruction` showed that the earlier schedules forced `mass g x = 0`: no prime row of the source
below its cutoff, so that the quadrature `Q_d` was the empty sum. This module shows that the concrete
schedule of `DecayGridConcrete` does not: at the explicit point of `DecayGridExample`
(`q = 1`, `d = 3`, `a = 2`, `b = 1`, `j = H = 0`, any precision `m`), the row `m = 3` has weight
`twistedResidue(3, 1, 3)·Λ_w(3) ≥ 1`, so

  `mass (decayGrid …) x = Σ_{i < N} (i+1)·c(i+1) ≥ 3·N!·twistedResidue(3, 1, 3)·Λ_w(3) ≥ 1`.

* `twisted_residue_ramified`: `twistedResidue(3, 1, 3) = 1` (`3 ≡ 1 mod 1`, and `gcd(3, 3) ≠ 1`, so both
  quadratic bits vanish and the weight is `1 − 0 + 0`).
* `lam_three`: `Λ_w(3) = w(3)` (`PrimePowerMangoldt.lam_pw'` at `3 = 3^1`).
* `wt_three_positive`: `w(3) = S(3M, F) − S(M, F) ≥ ⌊F/(M+1)⌋ ≥ 1` for `1 ≤ M` and `M + 1 ≤ F`.
* `row_weight_three`: the row weight at `3` is at least `1` once `1 ≤ M` and `M + 1 ≤ Hz`.
* `cutoff_three`: the cutoff base at `q = b = 1` is at least `3`, so the row `3` is below the cutoff.
* `mass_positive_example`: `1 ≤ mass (decayGrid 1 3 2 1 0 0 m) x` at `x = var 0`.

Not proved here: positivity of the mass at a general point (it needs a prime `≡ 1 (q)` below the cutoff
with a nonzero twisted weight, a statement about primes in progressions).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridMass

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt wt_at S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam lamB)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open DecayGridConcrete (decayGrid decaySource decayMesh decayPoint gridCutoff scalarAt_var)
open DecayScheduleFeasible (decayCutoff decayExponent const_positive)
open PrimeRemainderHarmonicBound (twistedResidue)
open PrimeRemainderMellinPrimePrimitive (massBody mass)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TwistGridObstruction (rowWeight mass_row)

section General

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `twistedResidue(3, 1, 3) = 1`: the ramified prime of the twist has weight `1`. -/
theorem twisted_residue_ramified :
    Γ ⊢[PRAAx] twistedResidue (succ two) one (succ two : PTm n) ≐ one := by
  show Γ ⊢[PRAAx] eqb (rem (succ two) one) (rem one one)*
    (monus one (inst2 quadP (succ two) (succ two))+inst2 quadM (succ two) (succ two)) ≐ one
  rw [inst2_quadP, inst2_quadM]
  have g0 : Γ ⊢[PRAAx] eqb (gcd (succ two : PTm n) (succ two)) (succ zero) ≐ zero :=
    CoprimePairs.gcd_self_two (le_succ_self two)
  have r1 : Γ ⊢[PRAAx] eqb (rem (succ two : PTm n) one) (rem one one) ≐ one :=
    eqb_of_eq ((Euler.rem_one _).eqTrans (Euler.rem_one _).eqSymm)
  exact (congrMul r1 (congrAdd (congrMonus (.eqRefl one) (mul_eq_zero_of_left g0)) (mul_eq_zero_of_left g0))).eqTrans
    ((congrMul (.eqRefl one) (congrAdd (monus_zero one) (.eqRefl zero))).eqTrans (by ipra_ring))

/-- `Λ_w(3) = w(3)`. -/
theorem lam_three (y : PTm n) : Γ ⊢[PRAAx] Lam wt (succ two) y ≐ inst2 wt (succ two) y := by
  have e : Γ ⊢[PRAAx] pw (succ two : PTm n) one ≐ succ two := pw_one _
  have l := PrimePowerMangoldt.lam_pw' (Γ := Γ) wt PhiTwo.prime_three (Common.pos_of_one_le (le_refl one)) y
  have c : Γ ⊢[PRAAx] Lam wt (pw (succ two) one) y ≐ Lam wt (succ two) y :=
    congrAp2 (sumF (lamB wt)) (congrSucc e) (Common.congrPairT e (.eqRefl y))
  exact c.eqSymm.eqTrans l

/-- `w(3) = S(3M, F) − S(M, F) ≥ 1` for `1 ≤ M` and `M + 1 ≤ F`. -/
theorem wt_three_positive (M F : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hF : Γ ⊢[PRAAx] le (succ M) F) :
    Γ ⊢[PRAAx] le one (inst2 wt (succ two) (pairT M F)) := by
  have h1 : Γ ⊢[PRAAx] le (succ M) (M*succ two) := by ipra_le! with [hM]
  have h2 : Γ ⊢[PRAAx] le (S (succ M) F) (S (M*succ two) F) := S_mono F h1
  have h3 : Γ ⊢[PRAAx] S (succ M) F ≐ S M F+quo F (succ M) := Harmonic.S_at_succ M F
  have h4 : Γ ⊢[PRAAx] le one (quo F (succ M)) :=
    Division.le_quo_of_mul_le (.eqRefl _) (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hF)
  have e6 : Γ ⊢[PRAAx] S (M*succ two) F ≐ S M F+monus (S (M*succ two) F) (S M F) :=
    eq_add_of_le (S_mono F (le_trans (le_succ_self M) h1))
  have h : Γ ⊢[PRAAx] le one (monus (S (M*succ two) F) (S M F)) := by ipra_le! with [h2, h3, h4, e6]
  exact le_congr (.eqRefl _) (wt_at (succ two) M F).eqSymm h

/-- **The row weight at `3`** of the twist `3` modulo `1` is at least `1`. -/
theorem row_weight_three (M Hz : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hHz : Γ ⊢[PRAAx] le (succ M) Hz) :
    Γ ⊢[PRAAx] le one (twistedResidue (succ two) one (succ two)*Lam wt (succ two) (pairT M (fact Hz))) :=
  Common.one_le_mul _ _ (le_congr (.eqRefl _) twisted_residue_ramified.eqSymm (le_refl one))
    (le_congr (.eqRefl _) (lam_three _).eqSymm
      (wt_three_positive M (fact Hz) hM (le_trans hHz (PsiModulus.le_fact Hz))))

/-- The cutoff base at `q = b = 1` is at least `3`. -/
theorem cutoff_three (m : PTm n) : Γ ⊢[PRAAx] le (succ two) (decayCutoff one one one m) := by
  have hK : Γ ⊢[PRAAx] le one (decayExponent one one one m) :=
    le_trans (const_positive one one one m) (le_add_right _ _)
  have h : Γ ⊢[PRAAx] le (succ two) (succ (decayExponent one one one m+decayExponent one one one m)) := by
    ipra_le! with [hK]
  exact le_trans h (RationalClosure.succ_le_two_pow _)

end General

variable {Γ : List (Fm PTm 1)}

/-- **The concrete source has a prime row**: at `q = 1`, `d = 3`, `a = 2`, `b = 1`, `j = H = 0`, the mass
of `decayGrid` is at least `1` for every precision `m`. -/
theorem mass_positive_example (m : PTm 1) :
    Γ ⊢[PRAAx] le one (mass (decayGrid one (succ two) two one zero zero m) (var 0)) := by
  let M := decayMesh one (succ two) two one zero zero m
  let N := gridCutoff one one m
  have hE := cutoff_three (Γ := Γ) m
  have hN3 : Γ ⊢[PRAAx] le (succ two) N := le_congr (.eqRefl _) (pw_one _).eqSymm hE
  have hN : Γ ⊢[PRAAx] lt two (scalarAt (decayGrid one (succ two) two one zero zero m).source.cutoff (var 0)) := by
    rw [scalarAt_var]; exact hN3
  have row := mass_row (decayGrid one (succ two) two one zero zero m) two (var 0) hN
  rw [inst2_shiftBody] at row
  have term := LeanProofs.IPRA.term_le_sum (massBody (decayGrid one (succ two) two one zero zero m)) (x := var 0) hN
  have e : inst2 (rowWeight (decaySource one (succ two) two one zero zero m)) (succ two) (var 0) =
      twistedResidue (succ two) one (succ two)*Lam wt (succ two) (pairT M (fact (M*pw two (two*(two*N))))) := by
    simp [rowWeight, inst2, decaySource, subst_scalarAt, scalarAt_var, M, N]
  have hM : Γ ⊢[PRAAx] le one M :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 3)) (unit_positive (decayPoint one (succ two) two one zero zero m))
  have hP : Γ ⊢[PRAAx] le one (two*(two*N)) := by ipra_le! with [hN3]
  have hP2 : Γ ⊢[PRAAx] le two (pw two (two*(two*N))) := le_congr (pw_one two) (.eqRefl _) (unit_monotone hP)
  have hHz : Γ ⊢[PRAAx] le (succ M) (M*pw two (two*(two*N))) := by
    have h := mul_le_mul_left M hP2
    ipra_le! with [h, hM]
  have hW : Γ ⊢[PRAAx] le one (inst2 (rowWeight (decaySource one (succ two) two one zero zero m)) (succ two) (var 0)) := by
    rw [e]; exact row_weight_three M _ hM hHz
  exact le_trans (Common.one_le_mul _ _ (GammaEulerMesh.factorial_positive _) hW) (le_congr row (.eqRefl _) term)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayGridMass
