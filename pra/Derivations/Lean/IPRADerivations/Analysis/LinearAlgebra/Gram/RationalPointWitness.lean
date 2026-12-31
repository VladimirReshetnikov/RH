import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportCompositionLaw

/-! # A single program for the transports in a family of point lists

Use the same three arguments as the comparison. The index of the middle
point can exceed the cutoff of the list and the two outer indices. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pointWitness (F : TransportLevel) (L V : PTm 2) (E a C U h K c w : PTm 1) : PTm 3 :=
  let f := fun t : PTm 1 => inst1 t (var 2 : PTm 3)
  pairWitness F L V (f E) (f a) (f C) (f U) (f h) (f K) (f c) (f w) (var 0) (var 1) (var 2)

theorem pointWitness_at (F : TransportLevel) (L V : PTm 2) (E a C U h K c w : PTm 1)
    (i j z : PTm n) :
    inst3 (pointWitness F L V E a C U h K c w) i j z =
      pairWitness F L V (inst1 E z) (inst1 a z) (inst1 C z) (inst1 U z) (inst1 h z)
        (inst1 K z) (inst1 c z) (inst1 w z) i j z := by
  change Syn.subst ![i,j,z] (pointWitness F L V E a C U h K c w) = _
  simp only [pointWitness,subst_pairWitness,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

open RationalMatrixAlgebra (matEq matMul)
open RationalNormRows (levelData)
variable {L V : PTm 2} {E a C U h K c w : PTm 1} {i j k z p q N A B S T R : PTm n}

theorem pointWitness_mul
    (data : Γ ⊢[PRAAx] freeData (inst1 E z) (inst1 a z) (inst1 C z) (inst1 h z) p q N A B S T R)
    (cap : Γ ⊢[PRAAx] le (inst1 U z) R)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram (inst1 E z) (inst1 C z) (inst1 h z)) (inst1 h z)
      ≐ natCode (inst1 w z))
    (rows : inst1 c z = levelData p q N (inst1 U z) (inst1 h z) B T)
    (f : Γ ⊢[PRAAx] inst3 (pointRelation (.rows threeMarks) L V E a C U h K c w) i j z ≐ zero)
    (g : Γ ⊢[PRAAx] inst3 (pointRelation (.rows threeMarks) L V E a C U h K c w) j k z ≐ zero) :
    let W := pointWitness (.rows threeMarks) L V E a C U h K c w
    let m := inst1 U z * inst1 h z
    Γ ⊢[PRAAx] inst3 (pointRelation (.rows threeMarks) L V E a C U h K c w) i k z ≐ zero ⋏
      matEq (matMul (inst3 W i j z) (inst3 W j k z) m m m) (inst3 W i k z) m m := by
  dsimp only
  simp only [pointRelation_at,pointWitness_at,rows] at f g ⊢
  exact witness_mul data cap tr f g

#print axioms pointWitness_at
#print axioms pointWitness_mul

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
