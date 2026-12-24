import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryRank
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DampedPrefix
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalMaskDifference

/-! # Ordinary and damped reciprocals of a common list of sizes

The complete table retains the rank of every position. A restriction
sets both reciprocal weights to zero at the same omitted positions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open RationalArgmin (reflexive)

def ordinary (u : PTm 2) : PTm 2 := fraction one u

def weights (m V : PTm 1) (u : PTm 2) : PTm 2 :=
  damped (inst1 m (var 1)) (pw two (inst1 V (var 1))) u

theorem ordinary_at (u : PTm 2) (i : PTm 1) :
    inst2 (ordinary u) i (var 0) = fraction one (inst2 u i (var 0)) := by
  simp only [ordinary,inst2,subst_fraction,one,PTm.subst_succ,PTm.subst_zero]

theorem weights_at (m V : PTm 1) (u : PTm 2) (i : PTm 1) :
    inst2 (weights m V u) i (var 0) = damped m (pw two V) (inst2 u i (var 0)) := by
  simp only [weights,inst2,subst_damped,pw,subst_ap2,two,one,PTm.subst_succ,PTm.subst_zero,
    subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

variable {M : PRAModel} {x : M.V} {u P A : PTm 2} {C N : PTm 1}

theorem table_rank (m V : PTm 1)
    (bounds : ∀ i, lt i (C*pw two (m*V)) ∈ theory M x →
      le one (inst2 u i (var 0)) ∈ theory M x ∧ lt i (C*inst2 u i (var 0)) ∈ theory M x) :
    ranked M x (ordinary u) (weights m V u) C m V (var 0) := by
  intro i hi
  obtain ⟨hu,hr⟩ := bounds i hi
  refine ⟨inst2 u i (var 0),hu,hr,?_,?_⟩
  · rw [ordinary_at]
    ipra_derive []
    exact reflexive _
  · rw [weights_at]
    ipra_derive []
    exact reflexive _

theorem table_restricted {m V : PTm 1} {sel : PTm 1 → Prop}
    (size : ∀ i, lt i N ∈ theory M x → le one (inst2 u i (var 0)) ∈ theory M x)
    (data : ∀ i, lt i N ∈ theory M x →
      RationalMask.pick M x (sel i) (inst2 P i (var 0)) (inst2 (ordinary u) i (var 0)) ∧
      RationalMask.pick M x (sel i) (inst2 A i (var 0)) (inst2 (weights m V u) i (var 0))) :
    restricted M x m (pw two V) N u P A := by
  intro i hi
  obtain ⟨hp,ha⟩ := data i hi
  by_cases hit : sel i
  · rw [ordinary_at] at hp
    rw [weights_at] at ha
    exact .inr ⟨size i hi,hp.1 hit,ha.1 hit⟩
  · exact .inl ⟨hp.2 hit,ha.2 hit⟩

#print axioms ordinary_at
#print axioms weights_at
#print axioms table_rank
#print axioms table_restricted

end LeanProofs.IPRA.Analysis.BinaryDamping
