import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleRestoration
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleReduction

/-! # Translating a tuple to its chosen representative

At level pᵃ, for p ≥ 2 and a ≥ 1, send each rank i to the displacement
i · a(q(i))⁻¹, where q is reduction and a is the chosen section.
Inverse left translation by this displacement sends i to a(q(i)). -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m a i : PTm n}

def tupleRepresentative (Q p m i : PTm n) :=
  tupleBase p Q m (tupleBase Q p m i)

def tupleDisplacement (Q p m i : PTm n) :=
  tupleMul Q m i (tupleInv Q m (tupleRepresentative Q p m i))

ipra_subst tupleRepresentative [subst_tupleBase]
ipra_subst tupleDisplacement [subst_tupleMul,subst_tupleInv,subst_tupleRepresentative]

theorem tupleRepresentative_spec (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    let t := tupleRepresentative Q p m i
    Γ ⊢[PRAAx] lt t (Tuple.total Q m one) ⋏ tupleBase Q p m t ≐ tupleBase Q p m i :=
  tupleBase_section hp hm ha
    (tupleBase_read hp (le_trans hp (le_base_pw ha)) hm (Common.dvd_pw p ha) hi).andE₁

theorem tupleDisplacement_lt (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    Γ ⊢[PRAAx] lt (tupleDisplacement Q p m i) (Tuple.total Q m one) := by
  have hQ := le_trans hp (le_base_pw ha)
  exact tupleMul_lt_modular hQ hi (tupleInv_lt hQ (tupleRepresentative_spec hp hm ha hi).andE₁)

theorem tupleDisplacement_reaches (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    Γ ⊢[PRAAx] Tuple.move true Q m one (tupleDisplacement Q p m i) i ≐ tupleRepresentative Q p m i := by
  have hQ := le_trans hp (le_base_pw ha)
  have t := (tupleRepresentative_spec hp hm ha hi).andE₁
  exact tupleMove_of_mul hQ (tupleDisplacement_lt hp hm ha hi) t (tupleMul_restore hQ hm hi t)

#print axioms tupleRepresentative_spec
#print axioms tupleDisplacement_lt
#print axioms tupleDisplacement_reaches

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
