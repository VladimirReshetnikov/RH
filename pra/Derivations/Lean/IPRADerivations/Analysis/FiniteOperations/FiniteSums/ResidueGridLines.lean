import IPRADerivations.Analysis.FiniteOperations.FiniteSums.LineRegularity
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridCounts
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.CoordinateComparison

/-! # Realize adjacent residue stages as two samples of the same line

For each fixed choice of the other digits, take the line through
the first coarse sample at stage i. Only the residue of digit i
changes between the two progressions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open RuntimePermutationWords (digit)

open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {F : PTm 2} {L q d r s i h l a j K : PTm 1}

open CoordinateLines (samples comparable)

theorem trace_lt (r s i h l a j d : PTm 1) (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x) :
    lt (trace L q d r s i h l a j) (pw (L*q) d) ∈ theory M x :=
  ipra_fact [hL,hq] => WordZip.join_lt _ _ _ hL hq

theorem agrees.samples {P : PTm 2}
    (e : agrees M x F P (L*q) d i (trace L q d r s i h l i zero))
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x)
    (hi : lt i d ∈ theory M x) (hl : lt l (pw L i) ∈ theory M x)
    (ia : le i a ∈ theory M x) (ai : le a (succ i) ∈ theory M x) :
    samples M x (stage F) P L (pw L i) h l (pairT a (data L q d r s (var 0))) q
      (digit q (hybrid q r s a) i) := by
  intro j hj
  have eq := e _ (trace_lt r s i h l a j d hL hq) (trace_aligned r s h hL hq hl hj ia ai)
  ipra_derive [hL,hq,hi,hl,hj,eq]
  exact (stage_at _ _ _ _ _ _ _ _ _).eqTrans ((reader_at _ _ _ _ _ _ _).eqTrans
    (eq.eqTrans (congrInst2 _ (trace_mid r s h a hL hq hi hl hj) (.eqRefl _))))

theorem regular.comparable (reg : regular M x F (L*q) d K) (r s h : PTm 1)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x)
    (hi : lt i d ∈ theory M x) (hl : lt l (pw L i) ∈ theory M x) :
    comparable M x (stage F) (stage F) L (pw L i) h l
      (pairT i (data L q d r s (var 0))) (pairT (succ i) (data L q d r s (var 0))) K := by
  obtain ⟨P,hP,e⟩ := reg i hi _ (trace_lt r s i h l i zero d hL hq)
  have offset (a : PTm 1) : le (digit q (hybrid q r s a) i) q ∈ theory M x := by
    ipra_derive [hq]
    exact le_of_lt (FiniteSetExponential.dg_lt (Common.pos_of_one_le hq) i _)
  have step : le i (succ i) ∈ theory M x := of_derivation .nil (le_succ_self _)
  refine ⟨P,q,_,_,offset i,offset (succ i),?_,
    e.samples hL hq hi hl (of_derivation .nil (le_refl _)) step,
    e.samples hL hq hi hl step (of_derivation .nil (le_refl _))⟩
  obtain ⟨g,hg,h₀⟩ := hP.witness
  refine ⟨fun j hj => hP.bit j ?_,g,fun j hj => hg j ?_,h₀⟩
  · exact ipra_fact [hj] => le_congr (.eqRefl _) (mul_comm _ _) hj
  · exact ipra_fact [hj] => lt_congr (.eqRefl _) (mul_comm _ _) hj

#print axioms trace_lt
#print axioms agrees.samples
#print axioms regular.comparable

end LeanProofs.IPRA.Analysis.ResidueGrid
