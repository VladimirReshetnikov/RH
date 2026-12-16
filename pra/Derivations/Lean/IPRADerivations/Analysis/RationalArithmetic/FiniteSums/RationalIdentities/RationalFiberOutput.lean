import IPRADerivations.Combinatorics.WeightedTests.SpreadPartialPartition
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalScaledTermBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalClearedComparison

/-! # Dominate a cleared weight by the mass over one output

Partition the inputs to this output a second time, by summand.
The bound for a summand may use only the inputs assigned to it.
The multiplier includes the selection mask and both denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_order natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl)
open RationalArgmin (rationalLE rationalEq rationalLE_congr subst_rationalLE transitive)
open RationalOrthogonalBasis (le_of_natCode_le)
open RationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_output {D z w c g M : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq (multiply (natCode D) z) (natCode w))
    (p : Γ ⊢[PRAAx] rationalLE (multiply (natCode (g * (c * D))) z) (natCode M)) :
    Γ ⊢[PRAAx] le (g * (c * w)) M := by
  have scaled : Γ ⊢[PRAAx] multiply (natCode (g * c * D)) z ≐ natCode (g * c * w) :=
    (multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl _)).eqTrans
      ((multiply_associative _ _ _).eqTrans
        ((multiply_rationalEq_congr (rationalEq_refl _) h).eqTrans (natCode_multiply _ _)))
  apply le_of_natCode_le
  exact rationalLE_congr ((multiply_congr (natCode_congr (mul_assoc _ _ _).eqSymm)
    (.eqRefl _)).eqTrans (scaled.eqTrans (natCode_congr (mul_assoc _ _ _)))) (.eqRefl _) p

section

variable {L W F : PTm 2} {N I a y r x : PTm n}

def allocated (L W F : PTm 2) (N I a y r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift I) ⟶ rationalLE
    (multiply (natCode (Syn.shift r)) (inst2 F (var 0) (Syn.shift x)))
    (natCode (mass L W (Syn.shift N) (var 0) (Syn.shift a) (Syn.shift y))))

ipra_subst allocated [Syn.subst_shift,Syn.shift_subst]

theorem allocated_sum (h : Γ ⊢[PRAAx] allocated L W F N I a y r x) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (sum F I x)) (natCode (ap2 (sumF W) N y)) := by
  refine transitive ?_ (natCode_order _ _ (partial_partition L W N I a y))
  apply scaled_sum_le
  ipra_enter [hi] using [subst_rationalLE,subst_multiply,subst_natCode,subst_inst2,subst_pairT]
  exact rationalLE_congr (.eqRefl _) (natCode_congr (body_at _ _ _ _ _ _).eqSymm)
    (h.allOpen.wk.impE hi)

#print axioms allocated_sum

end

def splitMass (out link W : PTm 2) (N i j a l y : PTm n) :=
  mass link (cell out W) N j l (pairT i (pairT a y))

ipra_subst splitMass

def termBounds (out link W F : PTm 2) (N K i a l y r x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    rationalLE (multiply (natCode (Syn.shift r)) (inst2 F (var 0) (Syn.shift x)))
      (natCode (splitMass out link W (Syn.shift N) (Syn.shift i) (var 0)
        (Syn.shift a) (Syn.shift l) (Syn.shift y))))

ipra_subst termBounds [Syn.shift_subst,Syn.subst_shift]

theorem output_le {out link W F : PTm 2} {D z w c g N K i a l y x : PTm n}
    (h : Γ ⊢[PRAAx] rationalEq (multiply (natCode D) z) (natCode w))
    (e : Γ ⊢[PRAAx] z ≐ sum F K x)
    (p : Γ ⊢[PRAAx] termBounds out link W F N K i a l y (g * (c * D)) x) :
    Γ ⊢[PRAAx] le (g * (c * w)) (mass out W N i a y) := by
  apply cleared_output h
  refine rationalLE_congr (multiply_congr (.eqRefl _) e.eqSymm) (.eqRefl _) ?_
  unfold mass
  apply allocated_sum (L := link) (a := l)
  simpa only [allocated,termBounds,Syn.shift,subst_pairT,splitMass] using p

#print axioms cleared_output
#print axioms output_le

end LeanProofs.IPRA.Analysis.RationalClearedSums
