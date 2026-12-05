import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealFreshPrimeTransfer
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiPower

/-! Adjoining a repeated prime changes neither the coprimality mask nor
the normalized Euler density. The q-aligned cutoff variation pays the
change to the longer prescribed prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealRepeatedPrimeTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiPower (pow_point phi_mul_pow_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianCoefficientNameBounds (unit unit_positive)
open PrincipalRealAxisHead (mass mass_succ mass_zero subst_mass)
open PrincipalRealSieveTransfer (boundary weightedMass)
variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem bit (q d k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (dvdq : Γ ⊢[PRAAx] dvd d q) :
    Γ ⊢[PRAAx] eqb (gcd k (q*d)) one ≐ eqb (gcd k q) one :=
  pow_point (Common.pos_of_one_le hq) (Common.pos_of_one_le hd) (dvd_congr (Common.pw_one q).eqSymm dvdq) k

/-- The complete real mass is unchanged when a divisor of q is
adjoined to the modulus. This also includes composite divisors. -/
theorem mass_same (q d K a b H : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (dvdq : Γ ⊢[PRAAx] dvd d q) : Γ ⊢[PRAAx] mass (q*d) K a b H ≐ mass q K a b H := by
  let sh (x : PTm n) := Syn.shift x
  have ds : Γ.map Fm.shift ⊢[PRAAx] dvd (sh d) (sh q) := by
    simpa only [sh,Fm.shift,Syn.shift,dvd,Fm.subst_eq,rem,subst_ap2,PTm.subst_zero] using dvdq.shift
  have all : Γ ⊢[PRAAx] .all (mass (sh q*sh d) (sh K) (sh a) (sh b) (var 0) ≐
      mass (sh q) (sh K) (sh a) (sh b) (var 0)) := by
    ipra_qfind (trivial) [sh,subst_mass,PTm.subst_mul]
    · exact (mass_zero _ _ _ _).eqTrans (mass_zero _ _ _ _).eqSymm
    · let Δ := (mass (sh q*sh d) (sh K) (sh a) (sh b) (var 0) ≐ mass (sh q) (sh K) (sh a) (sh b) (var 0)) :: Γ.map Fm.shift
      have eq := bit (Γ := Δ) (sh q) (sh d) (succ (var 0)) (Order.shift_one_le hq).wk (Order.shift_one_le hd).wk ds.wk
      exact (mass_succ _ _ _ _ _).eqTrans ((congrAdd Prf.hyp0 (congrMul eq (.eqRefl _))).eqTrans
        (mass_succ _ _ _ _ _).eqSymm)
  ipra_simpa_inst [sh,Fm.subst_eq,subst_mass,PTm.subst_mul] using all.allE H

/-- Under the same finite cost paid by a fresh prime, a repeated
prime also carries the signed real margin to the longer cutoff. -/
theorem floor_step (q K a b d t : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hab : Γ ⊢[PRAAx] le a b)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] prime d) (hrep : Γ ⊢[PRAAx] dvd d q)
    (ht : Γ ⊢[PRAAx] le one t) :
    let L := q*t
    let H := d*L
    let Q := q*d
    let D := unit K
    let cost := phi q*monus b a*succ q*rootWeight K a b L+phi q*b*H*H+num 4*q*b*L
    Γ ⊢[PRAAx] le (num 32*q*q*cost) (b*D) ⟶
      le (b*D+num 4*q*q*weightedMass q K a b L) (num 4*q*q*boundary q K a b L) ⟶
      le (b*D+num 4*Q*Q*weightedMass Q K a b H) (num 4*Q*Q*boundary Q K a b H) := by
  intro L H Q D cost
  let I := q*(d*t)
  have hd := le_trans Common.one_le_two hp.andE₁
  have ht' : Γ ⊢[PRAAx] le t (d*t) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right t hd)
  have v := (PrincipalRealAlignedVariation.between q K a b t (d*t) hq ha hab ht ht').andE₂
  have eq : Γ ⊢[PRAAx] I ≐ H := by dsimp only [I,H,L]; ipra_ring
  have f : Γ ⊢[PRAAx] rootWeight K a b I ≐ rootWeight K a b H := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl K,.eqRefl a,.eqRefl b,eq] using [subst_rootWeight]
  have m : Γ ⊢[PRAAx] mass q K a b I ≐ mass q K a b H := by
    ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,.eqRefl K,.eqRefl a,.eqRefl b,eq] using [subst_mass]
  have mQ := natEq (mass_same q d K a b H hq hd hrep)
  have pQ := natEq (phi_mul_pow_at (Common.pos_of_one_le hq) (Common.pos_of_one_le hd)
    (dvd_congr (Common.pw_one q).eqSymm hrep))
  have ri := natEq eq
  have mf := natEq m
  have fw := natEq f
  have pay : Γ ⊢[PRAAx] le (D*weightedMass Q K a b H+d*D*boundary q K a b L)
      (D*boundary Q K a b H+d*D*weightedMass q K a b L+d*D*cost) := by
    ipra_le 𝔞 d*𝔞 D*sl v+sl (zero_le (d*D*(phi q*monus b a*succ q*rootWeight K a b I)))+
      sl (zero_le (d*D*(num 4*q*b*L))) using
      try dsimp only [I,H,L,Q,cost,boundary,weightedMass] at *
      try ipra_simps
      rw [mQ,pQ,mf,fw,ri]
      ring
  exact PrincipalRealFreshPrimeTransfer.pay _ _ _ _ _ _ _ _ _ _ (unit_positive _) hp.andE₁
    (by ipra_le 3*sl (zero_le D)) pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealRepeatedPrimeTransfer
