import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimePrefix
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSharedObservation

/-! At any complex ordinate a prime-power principal sample at common clocks
and cutoff equals the prime sample exactly. Coprimality masks and the
normalized pole densities both agree. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPowerReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_right)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (coprime_pow)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (phi_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (phi_ppow)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open PrincipalRealAxisHead (mass mass_succ mass_zero subst_mass)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (mean)
open PrincipalTaylorSharedObservation (rawCorrected)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem bit (d e i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] eqb (gcd (succ i) (pw d (succ e))) one ≐ eqb (gcd (succ i) d) one := by
  refine (eq_or_ne (gcd (succ i) d) one).orE ?_ ?_
  · exact (eqb_of_eq (coprime_pow (Common.succ_pos i) Prf.hyp0 _)).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · have bad : neg (gcd (succ i) d ≐ one) :: Γ ⊢[PRAAx] neg (gcd (succ i) (pw d (succ e)) ≐ one) := by
      refine .impI (.impE Prf.hyp1 (cop_right (m := pw d e) (Common.pos_of_one_le hd.wk.wk) ?_))
      exact (LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize.congrGcd (.eqRefl _) (pw_succ d e)).eqSymm.eqTrans Prf.hyp0
    exact (eqb_of_ne bad).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

/-- Raising any positive modulus to a positive power preserves the
entire natural real prefix at every fixed root clock and cutoff. -/
theorem mass_at (d e K a b H : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] mass (pw d (succ e)) K a b H ≐ mass d K a b H := by
  let sh (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] .all (mass (pw (sh d) (succ (sh e))) (sh K) (sh a) (sh b) (var 0) ≐
      mass (sh d) (sh K) (sh a) (sh b) (var 0)) := by
    ipra_qfind (trivial) [sh,subst_mass,PTm.subst_succ,subst_ap2]
    · exact (mass_zero _ _ _ _).eqTrans (mass_zero _ _ _ _).eqSymm
    · exact (mass_succ _ _ _ _ _).eqTrans ((congrAdd Prf.hyp0
        (congrMul (bit (sh d) (sh e) (var 0) (Order.shift_one_le hd).wk) (.eqRefl _))).eqTrans
        (mass_succ _ _ _ _ _).eqSymm)
  ipra_simpa_inst [sh,Fm.subst_eq,subst_mass,PTm.subst_succ,pw,subst_ap2] using all.allE H

/-- At every complex query the retained prefix is invariant under
positive powers of the modulus, with the weights and phases uninfluenced
by the choice of representative modulus. -/
theorem head_at (d e H K p a b tp tn den : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rawHead H (pw d (succ e)) K p a b tp tn den ≐ rawHead H d K p a b tp tn den := by
  let sh (u : PTm n) := Syn.shift u
  let q := pw d (succ e)
  let f := CorrectedCharacterWeightedTail.body
  apply GaussianRationalFiniteSum.sum_congr_bounded f f H (PrincipalPrimePrefix.data q K p a b tp tn den)
    (PrincipalPrimePrefix.data d K p a b tp tn den)
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh H) :: Γ.map Fm.shift
  have hds : Δ ⊢[PRAAx] le one (sh d) := (Order.shift_one_le hd).wk
  let qs := pw (sh d) (succ (sh e))
  have hqs := pw_one_le hds (succ (sh e))
  have hi := PrincipalPrimePrefix.row_at qs (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) i hqs
  have hj := PrincipalPrimePrefix.row_at (sh d) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) i hds
  have row := hi.eqTrans ((qmul_congr (radius_congr (bit (sh d) (sh e) i hds) (.eqRefl one)) (.eqRefl _)).eqTrans hj.eqSymm)
  simpa only [Δ,sh,q,qs,f,i,Syn.shift,PrincipalPrimePrefix.subst_data,PTm.subst_succ,pw,subst_ap2] using row

/-- The exact pole-corrected Gaussian observations for a prime and any
positive power of that prime agree at identical cutoffs and clocks,
on the entire complex sampling domain. -/
theorem corrected_at (d e H K p a b tp tn den A z : PTm n) (hp : Γ ⊢[PRAAx] prime d) :
    Γ ⊢[PRAAx] rawCorrected H (pw d (succ e)) K p a b tp tn den A z ≐ rawCorrected H d K p a b tp tn den A z := by
  let Q := pw d (succ e)
  let T := pw d e
  have hd := le_trans Common.one_le_two hp.andE₁
  have hT := pw_one_le hd e
  have density : Γ ⊢[PRAAx] mean Q ≐ mean d :=
    (radius_congr ((phi_ppow hp e).eqTrans (mul_comm _ _)) ((pw_succ d e).eqTrans (mul_comm _ _))).eqTrans
      ((radius_rescale (monus d one) d T hd hT).eqTrans (radius_congr (phi_prime hp).eqSymm (.eqRefl _)))
  have head := head_at d e H K p a b tp tn den hd
  exact qadd_congr (qadd_congr (qmul_congr (.eqRefl _) head) (qmul_congr (.eqRefl _) head)) (qmul_congr density (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPowerReduction
