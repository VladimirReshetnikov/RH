import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiberOutput
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini

/-! # Bound a double rational sum by a single family of weights

The two labels of each input specify a unique cell. Ignore inputs
whose labels fall outside the rectangle. A cell with nonpositive
contribution needs no inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_congr subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE transitive)
open RationalFiniteSum (sum)
open RationalFiniteFubini (row rowFirst row_sum_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L R W : PTm 2} {T : PTm 3} {N I J i a b y r x : PTm n}

def rowBounds (L R W : PTm 2) (T : PTm 3) (N J i a b y r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶ rationalLE
    (multiply (natCode (Syn.shift r)) (inst3 T (Syn.shift i) (var 0) (Syn.shift x)))
    (natCode (splitMass L R W (Syn.shift N) (Syn.shift i) (var 0)
      (Syn.shift a) (Syn.shift b) (Syn.shift y))))

def rectangle (L R W : PTm 2) (T : PTm 3) (N I J a b y r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift I) ⟶ rowBounds L R W T (Syn.shift N) (Syn.shift J)
    (var 0) (Syn.shift a) (Syn.shift b) (Syn.shift y) (Syn.shift r) (Syn.shift x))

ipra_subst rowBounds [Syn.subst_shift,Syn.shift_subst]
ipra_subst rectangle [Syn.subst_shift,Syn.shift_subst]

theorem row_bound (h : Γ ⊢[PRAAx] rowBounds L R W T N J i a b y r x) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (row T i J x)) (natCode (mass L W N i a y)) := by
  unfold row mass
  apply allocated_sum (L := R) (a := b)
  unfold allocated
  ipra_enter [hj] using [subst_rationalLE,subst_multiply,subst_natCode,subst_inst2,subst_pairT,subst_mass]
  refine rationalLE_congr (multiply_congr (.eqRefl _) ?_) (.eqRefl _) (h.allOpen.wk.impE hj)
  exact congrInst3 T (fst_pair _ _).eqSymm (.eqRefl _) (snd_pair _ _).eqSymm

theorem rectangle_bound (h : Γ ⊢[PRAAx] rectangle L R W T N I J a b y r x) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (rowFirst T I J x)) (natCode (ap2 (sumF W) N y)) := by
  unfold rowFirst
  apply allocated_sum (L := L) (a := a)
  unfold allocated
  ipra_enter [hi] using [subst_rationalLE,subst_multiply,subst_natCode,subst_inst2,subst_pairT,subst_mass]
  exact rationalLE_congr (multiply_congr (.eqRefl _) (row_sum_at _ _ _ _).eqSymm) (.eqRefl _)
    (row_bound (h.allOpen.wk.impE hi))

#print axioms rectangle_bound

end LeanProofs.IPRA.Analysis.RationalClearedSums
