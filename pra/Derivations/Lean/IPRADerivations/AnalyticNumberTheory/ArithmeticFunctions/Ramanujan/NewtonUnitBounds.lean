import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSignedCharge
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProfileEndpoints
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonWeightHits

/-! # The weighted lower bound at each invertible residue

At either of the two distinguished residues the two contributions
coincide. Everywhere else the largest squared weight and the adjoint
square estimates give the required nonnegativity. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open NewtonUnitMatrix (tests one_ne_monus weight_one weight_odd weight_even)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply subst_multiply add)
open RationalSignedInteger (natCode)
open RationalTwoPointBound (charge pointwise_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x t u h : PTm n}

theorem odd_unit_bound (j : PTm n) (large : Γ ⊢[PRAAx] le (num 6) N)
    (ht : Γ ⊢[PRAAx] lt t N) (ut : Γ ⊢[PRAAx] gcd t N ≐ one)
    (hu : Γ ⊢[PRAAx] gcd u N ≐ one) (p : Γ ⊢[PRAAx] tests f N (one + two*h) x)
    (comp : let a := inst2 f t x; let b := inst2 f (rem (t*u) N) x
            Γ ⊢[PRAAx] rationalLE (multiply b b) (multiply a a)) :
    let a := inst2 f t x
    let b := inst2 f (rem (t*u) N) x
    let L := oddTerm N u j
    Γ ⊢[PRAAx] rationalLE
      (charge one (monus N one) u (multiply (natCode two) (multiply (multiply a a) (oddValue N j))))
      (add (multiply (multiply a a) L) (multiply a (multiply b L))) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  refine pointwise_unit (one_ne_monus large) comp (odd_bounds j hn hu) (.impI ?_) (.impI ?_)
  · ipra_branch hit with [ht,hn]
    ipra_rw [hit] using [subst_oddTerm,subst_inst2,rem,subst_ap2,subst_multiply]
    have e := odd_one j hn
    exact .andI e ((multiply_congr (.eqRefl _) e).eqTrans (weight_one f x _ ht))
  · ipra_branch hit with [ht,hn,ut,p]
    ipra_rw [hit] using [subst_oddTerm,subst_inst2,rem,subst_ap2,subst_multiply]
    have e := odd_minus_one j hn
    exact .andI e ((multiply_congr (.eqRefl _) e).eqTrans (weight_odd _ hn ht ut p))

theorem even_unit_bound (j : PTm n) (large : Γ ⊢[PRAAx] le (num 6) N)
    (ht : Γ ⊢[PRAAx] lt t N) (ut : Γ ⊢[PRAAx] gcd t N ≐ one)
    (hu : Γ ⊢[PRAAx] gcd u N ≐ one) (p : Γ ⊢[PRAAx] tests f N (succ (one + two*h)) x)
    (comp : let a := inst2 f t x; let b := inst2 f (rem (t*u) N) x
            Γ ⊢[PRAAx] rationalLE (multiply b b) (multiply a a)) :
    let a := inst2 f t x
    let b := inst2 f (rem (t*u) N) x
    let M := entry (evenMajorant N u j) zero
    let L := evenTerm N u j
    Γ ⊢[PRAAx] rationalLE
      (charge one (monus N one) u (multiply (natCode two) (multiply (multiply a a) (evenValue N j))))
      (add (multiply (multiply a a) M) (multiply a (multiply b L))) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  refine pointwise_unit (one_ne_monus large) comp (even_bounds j hn hu) (.impI ?_) (.impI ?_)
  · ipra_branch hit with [ht,hn]
    ipra_rw [hit] using [subst_evenTerm,subst_entry,subst_evenMajorant,subst_inst2,rem,subst_ap2,subst_multiply]
    exact .andI (majorant_one j hn) ((multiply_congr (.eqRefl _) (even_one j hn)).eqTrans
      (weight_one f x _ ht))
  · ipra_branch hit with [ht,hn,ut,p]
    ipra_rw [hit] using [subst_evenTerm,subst_entry,subst_evenMajorant,subst_inst2,rem,subst_ap2,subst_multiply]
    exact .andI (majorant_minus_one j hn) ((multiply_congr (.eqRefl _) (even_minus_one j hn)).eqTrans
      (weight_even _ hn ht ut p))

#print axioms odd_unit_bound
#print axioms even_unit_bound

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
