import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisLift

/-! # A section of reduction on tuple ranks

Reduce or lift the packed word entry by entry and take its rank
at the target modulus. Reduction is defined on units for every
divisor. The reverse map is a section when the fine modulus is
a positive power of the coarse modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (changeBase subst_changeBase changeBase_basis basisChange_section
  basisChange frameTest_of changeBase_eq changeBase_section)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m a i X Y : PTm n}

def tupleBase (Q p m i : PTm n) :=
  frameTuple p m (changeBase Q p m m (tupleWord Q m i))

ipra_subst tupleBase [subst_frameTuple,subst_changeBase,subst_tupleWord]

theorem basisRead_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (b : Γ ⊢[PRAAx] basisChange p m X Y) :
    Γ ⊢[PRAAx] tupleReads p m (frameTuple p m X) X :=
  frameTuple_read_modular hp hm b.andE₁ (frameTest_of b.andE₂.andE₁ b.andE₂.andE₂)

theorem tupleBase_read (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total Q m one)) :
    Γ ⊢[PRAAx] tupleReads p m (tupleBase Q p m i) (changeBase Q p m m (tupleWord Q m i)) :=
  basisRead_modular hp hm (changeBase_basis hp hQ hd (tupleWord_basis hQ hm hi))

theorem tupleBase_section (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    let Q := pw p a
    Γ ⊢[PRAAx] lt (tupleBase p Q m i) (Tuple.total Q m one) ⋏
      tupleBase Q p m (tupleBase p Q m i) ≐ i := by
  have h := basisRead_modular (le_trans hp (le_base_pw ha)) hm
    (basisChange_section hp ha (tupleWord_basis hp hm hi))
  refine .andI h.andE₁ ?_
  have e := (changeBase_eq (pw p a) p m m h.andE₂).eqTrans
    (changeBase_section (le_trans Common.one_le_two hp) (le_base_pw ha) (tupleWord_lt_modular hp hm i))
  exact (frameTuple_eq _ _ e).eqTrans (frameTuple_tupleWord_modular hp hm hi)

#print axioms basisRead_modular
#print axioms tupleBase_read
#print axioms tupleBase_section

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
