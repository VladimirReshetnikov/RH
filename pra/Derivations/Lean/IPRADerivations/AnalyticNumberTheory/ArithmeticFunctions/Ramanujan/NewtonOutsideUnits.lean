import IPRADerivations.Algebra.FiniteAlgebra.CyclicWeightedDilation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSignedCharge
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonCorrelation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonOrbitTotals
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProfileMajorants

/-! # The weighted lower bound outside the units

Neither distinguished index can be a nonunit. The orbit mask and
the support of the Newton test therefore make both sides zero. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open CyclicUnitOrbit (body body_off payload)
open CyclicWeightedDilation (body_zero)
open NewtonUnitMatrix (tests)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalNormalForm (normalize_well_formed)
open RationalSignedInteger (natCode)
open RationalSumAdditivity (addedBody added_term)
open RationalSumZero (add_zero_right)
open RationalTwoPointBound (charge pointwise_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N u m x : PTm n}

private theorem misses_unit {i : PTm n} (off : Γ ⊢[PRAAx] neg (gcd u N ≐ one))
    (hi : Γ ⊢[PRAAx] gcd i N ≐ one) : Γ ⊢[PRAAx] neg (u ≐ i) :=
  .impI (off.wk.impE ((Gcd.congrGcd Prf.hyp0 (.eqRefl N)).eqTrans hi.wk))

private theorem outside (t A T Y : PTm n) {M : PTm n} (hn : Γ ⊢[PRAAx] le two N)
    (p : Γ ⊢[PRAAx] tests f N m x) (off : Γ ⊢[PRAAx] neg (gcd u N ≐ one))
    (hm : Γ ⊢[PRAAx] M ≐ scalarZero) :
    let a := inst2 f t x
    let Z := inst2 (CyclicWeightedDilation.body f) u (CyclicWeightedDilation.payload N T t x Y)
    Γ ⊢[PRAAx] rationalLE
      (charge one (monus N one) u (multiply (natCode two) (multiply (multiply a a) A)))
      (add (multiply (multiply a a) M) (multiply a Z)) := by
  have hp := le_trans Common.one_le_two hn
  exact pointwise_zero (inst2 f t x) A
    (misses_unit off (Gcd.coprime_symm (DiophantineNumberTheory.Coprime.coprime_one N)))
    (misses_unit off (ModularArithmetic.minus_one_unit N (Common.pos_of_two_le hn))) hm
    (body_zero T f t x Y hp (translated_off_unit t hp p off))

theorem odd_off (j t : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (p : Γ ⊢[PRAAx] tests f N m x) (off : Γ ⊢[PRAAx] neg (gcd u N ≐ one)) :
    let a := inst2 f t x
    let M := inst2 body u (oddData N j)
    let Z := inst2 (CyclicWeightedDilation.body f) u
      (CyclicWeightedDilation.payload N (oddWeight N) t x (profile N j))
    Γ ⊢[PRAAx] rationalLE
      (charge one (monus N one) u (multiply (natCode two) (multiply (multiply a a) (oddValue N j))))
      (add (multiply (multiply a a) M) (multiply a Z)) :=
  outside t (oddValue N j) (oddWeight N) (profile N j) hn p off
    (body_off (oddWeight N) (profile N j) (i := zero) (le_trans Common.one_le_two hn) off)

theorem even_off (j t : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (p : Γ ⊢[PRAAx] tests f N m x) (off : Γ ⊢[PRAAx] neg (gcd u N ≐ one)) :
    let a := inst2 f t x
    let M := inst2 (addedBody body body) u (evenData N j)
    let Z := inst2 (CyclicWeightedDilation.body f) u
      (CyclicWeightedDilation.payload N (evenWeight N) t x (evenInput N j))
    Γ ⊢[PRAAx] rationalLE
      (charge one (monus N one) u (multiply (natCode two) (multiply (multiply a a) (evenValue N j))))
      (add (multiply (multiply a a) M) (multiply a Z)) := by
  have hp : Γ ⊢[PRAAx] lt zero N := le_trans Common.one_le_two hn
  refine outside t (evenValue N j) (evenWeight N) (evenInput N j) hn p off ?_
  exact ipra_chain [added_term body body u (payload N (profile N one) (profile N j) zero)
      (payload N (profile N zero) (profile N (succ j)) zero),
    add_congr (body_off (profile N one) (profile N j) hp off)
      (body_off (profile N zero) (profile N (succ j)) hp off),
    add_zero_right scalarZero (normalize_well_formed _ _ (le_refl one))]

#print axioms odd_off
#print axioms even_off

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
