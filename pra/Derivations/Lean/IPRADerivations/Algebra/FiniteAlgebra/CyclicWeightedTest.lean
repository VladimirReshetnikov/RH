import IPRADerivations.Algebra.FiniteAlgebra.CyclicWeightedDilation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalTwoPointSum
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalPositiveRemainder

/-! # A positive test from two distinguished orbit terms

Each distinguished index contributes twice the same weighted coefficient.
If the total majorant falls strictly below four copies, the scaled probe
has a positive constant coefficient when paired with the test vector. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicWeightedDilation

open_ipra
open LeanProofs.IPRA.Analysis
open CyclicBinomial (coord coord_comm)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalDivision (positive)
open RationalFiniteSum (sum)
open RationalOrderLaws (positive_congr positive_remainder)
open RationalSignedInteger (natCode)
open RationalTwoPointBound (charge sum_four)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N A i j v a : PTm n}

theorem scaled_probe_coord (a T : PTm n) (f : PTm 2) (t x X : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] coord N (rationalScale N a (probe N T f t x)) X zero ≐
      multiply a (sum (body f) N (payload N T t x X)) :=
  ipra_chain [coord_comm _ X (c := zero) hn,
    rational_coordinate_scale_right (cyclicTensor N) N a X (probe N T f t x) zero,
    multiply_congr (.eqRefl a) ((coord_comm X _ (c := zero) hn).eqTrans (probe_coord T f t x X hn))]

theorem positive_probe (m : PTm 2) (T : PTm n) (f : PTm 2) (t x X : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (gap : Γ ⊢[PRAAx] neg (rationalLE (multiply (natCode (num 4)) A) (sum m N v)))
    (hr : Γ ⊢[PRAAx] positive (multiply a a))
    (p : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalLE (charge (Syn.shift i) (Syn.shift j) (var 0)
        (multiply (natCode two) (multiply (Syn.shift (multiply a a)) (Syn.shift A))))
        (add (multiply (Syn.shift (multiply a a)) (inst2 m (var 0) (Syn.shift v)))
          (multiply (Syn.shift a) (inst2 (body f) (var 0) (Syn.shift (payload N T t x X))))))) :
    Γ ⊢[PRAAx] positive (coord N (rationalScale N a (probe N T f t x)) X zero) := by
  have hn := le_trans (Common.one_le_succ i) hi
  have bound := sum_four m (body f) N i j v (payload N T t x X) (multiply a a) a A hi hj p
  exact positive_congr (scaled_probe_coord a T f t x X hn).eqSymm (positive_remainder bound gap hr)

#print axioms scaled_probe_coord
#print axioms positive_probe

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicWeightedDilation
