import IPRADerivations.Foundations.AppendedGraph
import IPRADerivations.Foundations.GeneratedModels.JointImage

/-! # Testing a graph inside a larger table

The covering table may have any length and may depend on the extra
point. Only the number of distinct pairs in it needs to be bounded. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open GeneratedModels (theory mem_or_iff)
open ModelCompleteness (PRAModel)

variable {D : PRAModel} {x : D.V} {N M z w a b y r : PTm 1} {F G V : PTm 2}

theorem hasPair.congr (h : hasPair D x F G N z a b)
    (p : (y ≐ a) ∈ theory D x) (q : (r ≐ b) ∈ theory D x) :
    hasPair D x F G N z y r := by
  obtain ⟨j,hj,l,s⟩ := h
  exact ⟨j,hj,ipra_fact [p,l] => p.eqTrans l,ipra_fact [q,s] => q.eqTrans s⟩

def graphCovered (D : PRAModel) (x : D.V) (V : PTm 2) (M w y r : PTm 1) : Prop :=
  ∃ (F G : PTm 2) (N z : PTm 1),
    le (size (joint F G) N z) M ∈ theory D x ∧
    (∀ i, lt i M ∈ theory D x → hasPair D x F G N z (inst2 V i w) i) ∧
    hasPair D x F G N z y r

theorem graphCovered.bound (h : graphCovered D x V M w y r) :
    graphBound V M w y r ∈ theory D x := by
  obtain ⟨F,G,N,z,cap,rows,last⟩ := h
  let t := graphData M w y r
  have cover (i : PTm 1) (hi : lt i (succ M) ∈ theory D x) :
      hasPair D x F G N z (inst2 (graphLeft V) i t) (inst2 graphRight i t) := by
    rcases mem_or_iff.mp (ipra_fact [hi] => lt_or_eq_of_le (Common.le_of_lt_succ hi)) with lo | eq
    · exact (rows i lo).congr (ipra_fact [lo] => graphLeft_lt V w y r lo)
        (ipra_fact [lo] => graphRight_lt w y r lo)
    · refine last.congr ?_ ?_
      · ipra_derive [eq]
        exact (congrInst2 (graphLeft V) eq (.eqRefl t)).eqTrans (graphLeft_last V M w y r)
      · ipra_derive [eq]
        exact (congrInst2 graphRight eq (.eqRefl t)).eqTrans (graphRight_last M w y r)
  exact ipra_fact [small := joint_size_le cover,cap] => le_trans small cap

#print axioms hasPair.congr
#print axioms graphCovered.bound

end LeanProofs.IPRA.Foundations.BoundedClasses
