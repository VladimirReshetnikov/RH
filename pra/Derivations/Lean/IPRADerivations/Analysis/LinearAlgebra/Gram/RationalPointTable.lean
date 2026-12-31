import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportSearch

/-! # A comparison program for a list of rational points

Pack the common data once, leaving the two indices as the free
arguments of a bounded equivalence test. The table only needs
to supply isometric points below its stated length. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pointList (L V : PTm 2) (N E a C U h D x : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  Fm.all (lt (var 0) (s N) ⟶ isometricPoint L (s E) (s a) (basisTraceGram (s E) (s C) (s h))
    (s U) (s h) (s D) (inst2 V (var 0) (s x)))

def listArgs (E a C U h D K w x : PTm n) :=
  pairT E (pairT a (pairT C (pairT U (pairT h (pairT D (pairT K (pairT w x)))))))

def comparePoints (F : TransportLevel) (L V : PTm 2) (E a C U h D K w x i j : PTm n) :=
  miss F L E a (basisTraceGram E C h) U h D K w (inst2 V i x) (inst2 V j x)

ipra_subst pointList [subst_isometricPoint,subst_basisTraceGram,subst_inst2]
ipra_subst listArgs [subst_pairT]
ipra_subst comparePoints [subst_miss,subst_basisTraceGram,subst_inst2]

def relation (F : TransportLevel) (L V : PTm 2) : PTm 3 :=
  Syn.subst (Matrix.vecCons (var 0) (Matrix.vecCons (var 1) (pairVectorField 8 (var 2))))
    (comparePoints F L V (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) (var 0) (var 1) : PTm 11)

theorem relation_at (F : TransportLevel) (L V : PTm 2) (E a C U h D K w x i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (relation F L V) i j (listArgs E a C U h D K w x) ≐
      comparePoints F L V E a C U h D K w x i j := by
  have e := toPR_pairVector3_eq (Γ := Γ) (k := 8)
    (comparePoints F L V (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) (var 0) (var 1)) i j ![E,a,C,U,h,D,K,w,x]
  refine (toPR_eq (relation F L V) ![i,j,listArgs E a C U h D K w x]).eqSymm.eqTrans (e.eqTrans ?_)
  rw [subst_comparePoints]
  exact .eqRefl _

variable {F : TransportLevel} {L V : PTm 2} {N E a C U h D w x i j : PTm n}

theorem point_list_at (p : Γ ⊢[PRAAx] pointList L V N E a C U h D x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] isometricPoint L E a (basisTraceGram E C h) U h D (inst2 V i x) := by
  ipra_elim p at i with [hi] using [pointList,subst_isometricPoint,subst_basisTraceGram,subst_inst2]

theorem related_iff (F : TransportLevel) (K : PTm n) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (p : Γ ⊢[PRAAx] pointList L V N E a C U h D x) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] Fm.iff (inst3 (relation F L V) i j (listArgs E a C U h D K w x) ≐ zero)
      (equivalentAt F L E a (basisTraceGram E C h) U h D K (inst2 V i x) (inst2 V j x)) :=
  (Prf.eqIff (relation_at F L V E a C U h D K w x i j) (.eqRefl zero)).iffTrans
    (test_iff F E a K b.andE₂.andE₂.andE₂.andE₂.andE₂ tr
      (valid_point (point_list_at p hi)) (valid_point (point_list_at p hj)))

#print axioms subst_pointList
#print axioms relation_at
#print axioms point_list_at
#print axioms related_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
