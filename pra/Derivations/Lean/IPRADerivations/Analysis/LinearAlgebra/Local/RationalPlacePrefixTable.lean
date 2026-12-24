import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlacePrefixStep
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPackedUnitPrefix

/-! # Induction on the partial orbit product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory cutBox packedCut)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open GaussianL1 (norm1 subst_norm1)
open RationalRowEvaluation (evaluate subst_evaluate)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows} {V : PTm 2}
variable {S n q c X A Q D R L i j k m a v w : PTm 1}

/-- The induction variable is the number of cells already included.
Both height and the evaluation at (i,j) are tracked by the same
quantifier-free test. -/
theorem OrbitEstimate.table (h : OrbitEstimate M x p S n q V g c X A Q D R L)
    (hi : lt i n ∈ theory M x) (hj : lt j q ∈ theory M x) :
    prefixBound c A Q X (i*q+j) (g.size p.d i j (peakCell p S n q V i j)) (n*q)
      (unitSize p.d p.D (orbitValue p S n q V one))
      (g.size p.d i j (orbitValue p S n q V one)) ∈ theory M x := by
  let up (r : PTm 1) : PTm 2 := Syn.shift r
  let y := pairT (pairT (up q) (var 0)) (up (var 0))
  let w := orbitMonomial (scaledSeed V) (packedCut one) (up p.E) (up p.e) (up S)
    (up p.d) (up q) (up n) y
  let φ := prefixBound (up c) (up A) (up Q) (up X) (up (i*q+j))
    (up (g.size p.d i j (peakCell p S n q V i j))) (var 0)
    (unitSize (up p.d) (up p.D) w)
    (norm1 (evaluate (up (g.real i j)) (up (g.imag i j)) (up p.d) w))
  apply (prefixBound_iff g i j (h.action.orbitMonomial_unit _ n h.units)
    (h.action.orbitMonomial_unit one n h.units) (cut_value_full p S n q V one)).mp
  refine bounded_induction (M := M) (x := x)
    (P := fun k => prefixBound c A Q X (i*q+j) (g.size p.d i j (peakCell p S n q V i j)) k
      (unitSize p.d p.D (orbitValue p S n q V (cutBox one q k)))
      (g.size p.d i j (orbitValue p S n q V (cutBox one q k))) ∈ theory M x)
    (n*q) (BoundedTest.qf (φ := φ) ⟨trivial,trivial⟩) ?_ (h.start hi hj)
    (fun _ hk => h.step hi hj hk)
  intro k
  simp only [φ,w,y,up,subst_prefixBound,subst_unitSize,subst_norm1,subst_evaluate,
    subst_orbitMonomial,subst_pairT,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  obtain ⟨u,eq⟩ := h.units.packed_prefix h.action one k
  exact prefixBound_iff g i j u (h.action.orbitMonomial_unit _ n h.units) eq

#print axioms OrbitEstimate.table

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
