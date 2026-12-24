import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonOutsideUnits
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitBounds

/-! # The two lower bounds on the full residue interval

The maximizing index is fixed before summation. Its square bounds
every translated square. On nonunits both summands vanish, so no
restriction on the summation program is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclicUnitOrbit (body body_unit)
open CyclicWeightedDilation (payload)
open NewtonUnitMatrix (tests)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply add)
open RationalSignedInteger (natCode)
open RationalSquareMaximum (argmax in_range upper)
open RationalSumAdditivity (addedBody added_term)
open RationalTwoPointBound (charge)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x h u : PTm n}

theorem even_majorant_at (j : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (hu : Γ ⊢[PRAAx] gcd u N ≐ one) :
    Γ ⊢[PRAAx] inst2 (addedBody body body) u (evenData N j) ≐
      entry (evenMajorant N u j) zero :=
  ipra_chain [added_term body body u (CyclicUnitOrbit.payload N (profile N one) (profile N j) zero)
      (CyclicUnitOrbit.payload N (profile N zero) (profile N (succ j)) zero),
    add_congr (body_unit _ _ (i := zero) hn hu) (body_unit _ _ (i := zero) hn hu),
    ← rational_add_at N _ _ zero hn]

theorem odd_pointwise (j u : PTm n) (large : Γ ⊢[PRAAx] le (num 6) N)
    (ut : Γ ⊢[PRAAx] gcd (argmax f N x) N ≐ one)
    (p : Γ ⊢[PRAAx] tests f N (one + two*h) x) :
    let t := argmax f N x
    let a := inst2 f t x
    Γ ⊢[PRAAx] rationalLE
      (charge one (monus N one) u (multiply (natCode two) (multiply (multiply a a) (oddValue N j))))
      (add (multiply (multiply a a) (inst2 body u (oddData N j)))
        (multiply a (inst2 (CyclicWeightedDilation.body f) u
          (payload N (oddWeight N) t x (profile N j))))) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  ipra_cases eq_or_ne (gcd u N) one as [hu,off] with [large,hn,ut,p]
  · have h1 := le_trans Common.one_le_two hn
    have comp := upper f x (div_mod_at (x := argmax f N x * u) (Common.pos_of_one_le h1)).andE₂
    exact rationalLE_congr (.eqRefl _) (add_congr
      (multiply_congr (.eqRefl _) (body_unit (oddWeight N) (profile N j) (i := zero) h1 hu).eqSymm)
      (multiply_congr (.eqRefl _)
        (CyclicWeightedDilation.body_unit _ _ _ _ _ hn hu).eqSymm))
      (odd_unit_bound j large (in_range f x h1) ut hu p comp)
  · exact odd_off j _ hn p off

theorem even_pointwise (j u : PTm n) (large : Γ ⊢[PRAAx] le (num 6) N)
    (ut : Γ ⊢[PRAAx] gcd (argmax f N x) N ≐ one)
    (p : Γ ⊢[PRAAx] tests f N (succ (one + two*h)) x) :
    let t := argmax f N x
    let a := inst2 f t x
    Γ ⊢[PRAAx] rationalLE
      (charge one (monus N one) u (multiply (natCode two) (multiply (multiply a a) (evenValue N j))))
      (add (multiply (multiply a a) (inst2 (addedBody body body) u (evenData N j)))
        (multiply a (inst2 (CyclicWeightedDilation.body f) u
          (payload N (evenWeight N) t x (evenInput N j))))) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  ipra_cases eq_or_ne (gcd u N) one as [hu,off] with [large,hn,ut,p]
  · have h1 := le_trans Common.one_le_two hn
    have comp := upper f x (div_mod_at (x := argmax f N x * u) (Common.pos_of_one_le h1)).andE₂
    exact rationalLE_congr (.eqRefl _) (add_congr
      (multiply_congr (.eqRefl _) (even_majorant_at j h1 hu).eqSymm)
      (multiply_congr (.eqRefl _)
        (CyclicWeightedDilation.body_unit _ _ _ _ _ hn hu).eqSymm))
      (even_unit_bound j large (in_range f x h1) ut hu p comp)
  · exact even_off j _ hn p off

#print axioms even_majorant_at
#print axioms odd_pointwise
#print axioms even_pointwise

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
