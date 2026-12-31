import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalClassFrame
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicGramQuotient
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMaximalQuotient

/-! # The computed arrays of a table of short local frames -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.BoundedSyntax (onRows)
open RationalDoubleCoset
open RationalMatrixTraceAndProjectors (matTrace)
open RationalProjectedEnergy (gramArray translatedArray gram_agreement_iff)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def classArgs (E C P U D x : PTm n) :=
  let h := two*phi P
  gramArgs (basisTraceGram E C h) P U (payload U h D x)

ipra_subst classArgs [subst_gramArgs,subst_basisTraceGram,subst_payload,phi]

def frameTable (Y L mask : PTm 2) (N E a C P U D R x : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  onRows mask N (classArgs E C P U D x)
    (classFrame Y L (s E) (s a) (s C) (s U) (two*phi (s P)) (s D) (s R) (s x) (var 0))

variable {Y L mask : PTm 2} {N E a C P U D R x i j w b : PTm n}

theorem frame_table_at (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero)) :
    Γ ⊢[PRAAx] classFrame Y L E a C U (two*phi P) D R x i := by
  ipra_elim t at i with [hi,ai] using [frameTable,onRows,subst_classFrame,subst_classArgs,subst_inst2,phi]

theorem table_short (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x) :
    let h := two*phi P
    Γ ⊢[PRAAx] shortFrames (readRow Y) (patchProgram Y L) mask N (basisTraceGram E C h)
      P U R (payload U h D x) := by
  have row := step_of_all t
  simp only [Syn.shift,subst_classArgs] at row
  dsimp only [shortFrames,onRows]
  ipra_enter [_hi,_ai] with [o] using [subst_traceBasis,subst_gramArgs,subst_basisTraceGram,
    subst_payload,phi]
  exact short_of_class o row

theorem table_pairs (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hf : Γ ⊢[PRAAx] le one (phi P))
    (ht : Γ ⊢[PRAAx] matTrace (basisTraceGram E C (two*phi P)) (two*phi P) ≐ natCode w)
    (cap : Γ ⊢[PRAAx] le (R*(R*((U*(two*phi P))*(U*w)))) (b*b)) :
    Γ ⊢[PRAAx] shortPairs (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
      mask N P U b (classArgs E C P U D x) := by
  have d := o.andE₂.andE₂.andE₂.andE₂.andE₂
  have energy := gram_table_energy _ _ mask N _ P U R w b _ d ht hf cap (table_short o t)
  exact short_pairs_of_energy _ _ mask N _ P U b _ d energy

theorem maximal_index_factor (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hf : Γ ⊢[PRAAx] le one (phi P))
    (s : Γ ⊢[PRAAx] shortPairs (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
      mask N P U b (classArgs E C P U D x))
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 mask j (classArgs E C P U D x) ≐ zero)) :
    let idx := maximalIndex (gramArray (readRow Y)) (translatedArray (readRow Y) (patchProgram Y L))
      mask N P U b (classArgs E C P U D x)
    Γ ⊢[PRAAx] idx i ≐ idx j ⟶ classFactor Y L E a C U (two*phi P) D x i j := by
  have l := frame_table_at t hi ai
  have r := frame_table_at t hj aj
  have m := maximal_index_iff _ _ mask N P U b _ i j s hi ai hj aj
  have g := gram_agreement_iff _ _ _ U _ R _ i j hf (short_of_class o l) (short_of_class o r)
  ipra_enter [e] with [o,l,r,m,g]
  exact class_factor_of_blocks o l r (g.iffMp (m.iffMp e))

#print axioms subst_classArgs
#print axioms frame_table_at
#print axioms table_short
#print axioms table_pairs
#print axioms maximal_index_factor

end LeanProofs.IPRA.Analysis.CyclotomicFrame
