import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormQuotientKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassImageGraph

/-! # Reading a point of the quotient graph from two ideals -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2} {n : PTm 1} {k r i j B J : PTm 1}
open RationalIntegralAdjugate (weight)
open RationalCosetCode (latticeMem)

variable {F : PTm 2} {m T S R H I U L : PTm 1} {s : OrderProgram} {l z : PTm 1} {U' : PTm 2}
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

theorem RelativeNorm.quotient_point {X Y y a : PTm 1} (h : RelativeNorm M x p q ν n)
    (t : NormTag M x p.E p.d r F) (c : ClassPresentations M x p.E p.e p.d p.D k)
    (hr : dvd r k ∈ theory M x)
    (dim : (p.d ≐ n * q.d) ∈ theory M x)
    (b : fullIdeal p.E B p.d ∈ theory M x) (j : fullIdeal q.E J q.d ∈ theory M x)
    (pres : IdealPresentation M x p.E p.e p.d B m m X Y)
    (mem : latticeMem B p.d (scaleMat (natCode m) p.e p.d one) ∈ theory M x)
    (test : ∀ {V}, InIdeal M x B p.d V → latticeMem J q.d (inst2 ν V (var 0)) ∈ theory M x)
    (size : (weight J q.d ≐ weight B p.d) ∈ theory M x)
    (cop : (gcd r (weight B p.d) ≐ one) ∈ theory M x)
    (fst : (y ≐ inst2 F (weight B p.d) (var 0)) ∈ theory M x)
    (snd : (a ≐ (orbitQuotient s q U' l).label (classIndex q.E q.e q.d q.D J)) ∈ theory M x) :
    (jointQuotient p s q (classResidueTag p.E p.e p.d p.D k F) (normReader p q ν n k) U' l).Occurs M x y a := by
  have on := ipra_fact [ord := h.source,b] => (class_list ord b).andE₂.andE₁
  have f := t.index c h.source hr b cop
  have e := h.label dim c b j pres mem test size
  refine ⟨_,on,ipra_fact [fst,f] => fst.eqTrans f.eqSymm,?_⟩
  rw [joint_second,normReader_at]
  have eq := (orbitQuotient s q U' l).label_congr e
  exact ipra_fact [snd,eq] => snd.eqTrans eq.eqSymm

#print axioms RelativeNorm.quotient_point

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
