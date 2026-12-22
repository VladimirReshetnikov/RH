import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowPowers
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowPowerCost
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowProduct

/-! # Projecting at the base prime before summing over its powers

At every power `p^b` keep the twist and congruence condition of `p`.
Include the higher powers as a separate product. Compared with the
product over primes alone their total cost is at most `Y^(4 φ(q) m Y)`.
The new lower bound on the projected product is an assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open FactorVector (subst_isP)
open PrimeRemainderHarmonicBound (twistedResidue twisted_residue_le_two)
open ReciprocalWindow (classAllowance width higher subst_higher weighted_power_le remove_extra)
open Totient (phi phi_le_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The higher powers start at the square. The exponent range through
`Y+1` includes every power of a prime up to the cutoff `Y`. -/
def extra (d q X Y p : PTm n) :=
  phi q*isP p*twistedResidue d q p*higher X Y p Y

ipra_subst extra [phi,subst_isP,twistedResidue,subst_higher,subst_eqb,subst_inst2,
  subst_ap2,PTm.subst_mul,PTm.subst_monus,PTm.subst_add,PTm.subst_succ,PTm.subst_zero]

def classFactor : PTm 2 :=
  let p : PTm 2 := succ (var 0)
  pw p (extra (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) p)

def classProduct (d q X Y : PTm n) :=
  primeProduct d q X Y * ap2 (prodF classFactor) Y (args d q X Y)

def classBound (d q X Y a m : PTm n) :=
  le (pw Y (X*Y)) (classProduct d q X Y*pw X (X*Y)*pw two (classAllowance m Y a))

theorem class_factor_at (d q X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 classFactor i (args d q X Y) ≐ pw (succ i) (extra d q X Y (succ i)) := by
  have l := fst_pair (Γ := Γ) (pairT d q) (pairT X Y)
  have r := snd_pair (Γ := Γ) (pairT d q) (pairT X Y)
  ipra_congr (pw (var 4) (extra (var 0) (var 1) (var 2) (var 3) (var 4)) : PTm 5)
    with [l.fstE,l.sndE,r.fstE,r.sndE,.eqRefl (succ i)]
    using [classFactor,inst2,args,subst_extra,pw]

/-- Combining the two factors at a base `p` gives the full exponent
of its projected power sum. -/
theorem class_factor_merge (d q X Y i : PTm n) :
    let p := succ i
    let z := args d q X Y
    Γ ⊢[PRAAx] inst2 factor p z*inst2 classFactor i z ≐
      pw p (phi q*isP p*twistedResidue d q p*(width X Y p + higher X Y p Y)) := by
  intro p z
  refine (congrMul (factor_at d q X Y p) (class_factor_at d q X Y i)).eqTrans ?_
  exact (pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF (mul_add _ _ _).eqSymm (.eqRefl _))

theorem prime_dvd_class (d q X Y : PTm n) :
    Γ ⊢[PRAAx] dvd (primeProduct d q X Y) (classProduct d q X Y) :=
  dvd_of_multiple (k := ap2 (prodF classFactor) Y (args d q X Y)) (.eqRefl _)

theorem class_product_le (d q X Y m : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (xy : Γ ⊢[PRAAx] le X Y) (rank : Γ ⊢[PRAAx] le X (m*m)) :
    Γ ⊢[PRAAx] le (classProduct d q X Y)
      (primeProduct d q X Y*pw Y (num 4*phi q*m*Y)) := by
  have hy := le_trans hx xy
  refine mul_le_mul_left (primeProduct d q X Y) (le_congr (.eqRefl _)
    (congrAp2 powF (by ipra_ring) (.eqRefl Y))
    (ReciprocalWindow.product_le classFactor (args d q X Y) X Y m (two*phi q) Y hx hy rank ?_))
  ipra_enter [_hi] with [hx,hy] using [subst_args,phi,subst_ap2,PTm.subst_mul,
    two,one,PTm.subst_succ,PTm.subst_zero]
  ipra_scope i sh Δ shifting [d,q,X,Y]
  let p := succ i
  have w : Δ ⊢[PRAAx] le (phi q'*isP p*twistedResidue d' q' p) (two*phi q') :=
    le_congr (.eqRefl _) (by ipra_ring)
      (Common.mul_le_mul (mul_le_mul_left (phi q') (PiTheta.isP_le_one p))
        (twisted_residue_le_two d' q' p))
  exact le_congr (class_factor_at d' q' X' Y' i).eqSymm (.eqRefl _)
    (weighted_power_le X' Y' p Y' (two*phi q') _ hx hy (Common.one_le_succ i)
      (mul_le_mul_right (higher X' Y' p Y') w))

/-- An estimate with the base-prime projection at all powers and
exponent `mY a^105` suffices for the prime-only test at `mY a^106`. -/
theorem productBound_of_class (d q X Y a m : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (xy : Γ ⊢[PRAAx] le X Y)
    (rank : Γ ⊢[PRAAx] le X (m*m)) (ha : Γ ⊢[PRAAx] le (num 4) a)
    (hq : Γ ⊢[PRAAx] le q (pw a (num 6)))
    (hy : Γ ⊢[PRAAx] le Y (pw (num 9) (pw a (num 4))))
    (bound : Γ ⊢[PRAAx] classBound d q X Y a m) :
    Γ ⊢[PRAAx] productBound d q X Y a m :=
  remove_extra Y a m (phi q) (primeProduct d q X Y) (classProduct d q X Y)
    (pw X (X*Y)) (pw Y (X*Y)) ha (le_trans (phi_le_self q) hq) hy
    (class_product_le d q X Y m hx xy rank) bound

#print axioms class_factor_merge
#print axioms prime_dvd_class
#print axioms class_product_le
#print axioms productBound_of_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity
