import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitWitness
import IPRADerivations.Foundations.GeneratedModels.BoxPairRead

/-! # Recognizing a balanced pair from one word -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory boxData boxSeed leftDigits rightDigits digitBox
  boxSeed_read leftDigits_read rightDigits_read)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {V : PTm 2} {S n q v : PTm 1}
variable {w b : PTm 1} {H : PTm 2}

/-- The witness test with fixed table bodies and one word as input. -/
def OrbitRead (M : PRAModel) (x : M.V) (p : OrderProgram) (S n q : PTm 1) (V : PTm 2)
    (v b w : PTm 1) : Prop :=
  OrbitWitness M x p S n q (boxSeed V) leftDigits rightDigits v (boxData q b w (var 0))

theorem orbitRead_iff (ord : orderData p.E p.e p.d p.D ∈ theory M x) :
    OrbitRead M x p S n q V v b w ↔
      OrbitWitness M x p S n q V (digitBox q b (fstT w)) (digitBox q b (sndT w)) v (var 0) := by
  constructor
  · intro h
    unfold OrbitRead at h
    refine h.transport ?_ ?_ ?_ ord
    · intro j _
      exact ipra_fact [r := boxSeed_read (M := M) (x := x) V q b w j] => r.eqSymm
    · intro i j _ _
      exact ipra_fact [r := leftDigits_read (M := M) (x := x) q b w i j] => r.eqSymm
    · intro i j _ _
      exact ipra_fact [r := rightDigits_read (M := M) (x := x) q b w i j] => r.eqSymm
  · intro h
    exact h.transport (fun j _ => boxSeed_read V q b w j)
      (fun i j _ _ => leftDigits_read q b w i j)
      (fun i j _ _ => rightDigits_read q b w i j) ord

#print axioms orbitRead_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
