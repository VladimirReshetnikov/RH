import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPowerReduction
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus

/-! At a common cutoff and clocks the complete corrected principal
sample depends only on the product of the distinct prime divisors of
the modulus. The reduction applies at every complex ordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRadicalReduction

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime lpf)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (lpf_prime' lpf_dvd')
open LeanProofs.IPRA.AnalyticNumberTheory.Radical (rad rad_pos rad_dvd rad_peel radical_identity_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GcdFiber (eqb_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (gcd_pos_right)
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (two_le_of_ne cop_symm)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open PrincipalRealAxisHead (mass mass_succ mass_zero subst_mass)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (mean)
open PrincipalTaylorSharedObservation (rawCorrected)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A prime dividing a positive modulus divides its radical. -/
theorem prime_divides {q d : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] prime d) (hd : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] dvd d (rad q) :=
  dvd_of_eq' (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁))
    ((rad_peel (Common.pos_of_one_le hq) hp hd).eqTrans (mul_comm _ _))

/-- Coprimality flags agree for a positive modulus and its radical. -/
theorem bit (q k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] eqb (gcd k q) one ≐ eqb (gcd k (rad q)) one := by
  have qpos := Common.pos_of_one_le hq
  apply eqb_iff
  · exact .impI (cop_symm (rad_pos q)
      (coprime_dvd_left (rad_pos q) (rad_dvd q) (gcd_comm_one qpos.wk Prf.hyp0)))
  · refine .impI ((eq_or_ne (gcd k q) one).orE Prf.hyp0 ?_)
    let g := gcd k q
    let d := lpf g
    let Δ := neg (g ≐ one) :: (gcd k (rad q) ≐ one) :: Γ
    have hgp : Δ ⊢[PRAAx] g ≐ succ (pred g) := gcd_pos_right qpos.wk.wk
    have hg := two_le_of_ne (Common.one_le_of_pos hgp) Prf.hyp0
    have hp : Δ ⊢[PRAAx] prime d := lpf_prime' hg
    have hdp := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
    have hdg := lpf_dvd' hg
    have ddiv := gcd_dvd_at hgp
    have hdk := dvd_trans' hdp hgp hdg ddiv.andE₁
    have hdq := dvd_trans' hdp hgp hdg ddiv.andE₂
    have her1 := eq_one_of_dvd_one hdp (dvd_congr Prf.hyp1
      (gcd_greatest' hdp hdk (prime_divides hq.wk.wk hp hdq)))
    exact not_succ_le_self one _ (le_congr (.eqRefl _) her1 hp.andE₁)

/-- Numerator and denominator determine the same normalized pole weight. -/
theorem mean_at (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) : Γ ⊢[PRAAx] mean q ≐ mean (rad q) := by
  have hr := Common.one_le_of_pos (rad_pos (Γ := Γ) q)
  exact (radius_rescale _ q (rad q) hq hr).eqSymm.eqTrans
    ((radius_congr ((radical_identity_at q).eqTrans (mul_comm _ _)) (mul_comm _ _)).eqTrans
      (radius_rescale _ (rad q) q hr hq))

/-- The positive real weighted prefix is identical at each cutoff. -/
theorem mass_at (q K a b H : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] mass q K a b H ≐ mass (rad q) K a b H := by
  let sh (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] .all (mass (sh q) (sh K) (sh a) (sh b) (var 0) ≐
      mass (rad (sh q)) (sh K) (sh a) (sh b) (var 0)) := by
    ipra_qfind (trivial) [sh,subst_mass,rad,AnalyticNumberTheory.EulerProduct.PP,PTm.subst_succ,subst_ap2]
    · exact (mass_zero _ _ _ _).eqTrans (mass_zero _ _ _ _).eqSymm
    · exact (mass_succ _ _ _ _ _).eqTrans ((congrAdd Prf.hyp0
        (congrMul (bit (sh q) (succ (var 0)) (Order.shift_one_le hq).wk) (.eqRefl _))).eqTrans
        (mass_succ _ _ _ _ _).eqSymm)
  ipra_simpa_inst [sh,Fm.subst_eq,subst_mass,rad,AnalyticNumberTheory.EulerProduct.PP,PTm.subst_succ,subst_ap2] using all.allE H

/-- At any complex query the entire Gaussian prefix is identical. -/
theorem head_at (q H K p a b tp tn den : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rawHead H q K p a b tp tn den ≐ rawHead H (rad q) K p a b tp tn den := by
  let sh (u : PTm n) := Syn.shift u
  let f := CorrectedCharacterWeightedTail.body
  apply GaussianRationalFiniteSum.sum_congr_bounded f f H (PrincipalPrimePrefix.data q K p a b tp tn den)
    (PrincipalPrimePrefix.data (rad q) K p a b tp tn den)
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh H) :: Γ.map Fm.shift
  have hqs : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have hrs := Common.one_le_of_pos (rad_pos (Γ := Δ) (sh q))
  have hi := PrincipalPrimePrefix.row_at (sh q) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) i hqs
  have hj := PrincipalPrimePrefix.row_at (rad (sh q)) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) i hrs
  have row := hi.eqTrans ((qmul_congr (radius_congr (bit (sh q) (succ i) hqs) (.eqRefl one)) (.eqRefl _)).eqTrans hj.eqSymm)
  simpa only [Δ,sh,f,i,Syn.shift,PrincipalPrimePrefix.subst_data,rad,AnalyticNumberTheory.EulerProduct.PP,PTm.subst_succ,subst_ap2] using row

/-- The true pole-corrected observation is identical at every common
cutoff and stage, with no restriction on the abscissa or ordinate. -/
theorem corrected_at (q H K p a b tp tn den A z : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rawCorrected H q K p a b tp tn den A z ≐ rawCorrected H (rad q) K p a b tp tn den A z := by
  have head := head_at q H K p a b tp tn den hq
  exact qadd_congr (qadd_congr (qmul_congr (.eqRefl _) head) (qmul_congr (.eqRefl _) head))
    (qmul_congr (mean_at q hq) (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRadicalReduction
