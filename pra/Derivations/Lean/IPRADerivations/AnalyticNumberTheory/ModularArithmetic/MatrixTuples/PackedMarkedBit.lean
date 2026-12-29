import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMarkedCode
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalArrowBits
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBoundedArrowTest

/-! # Deciding membership in the marked local arrow set

The bounded formula uses local readings S and T as separate inputs.
This allows any arithmetic reader for the original pair of matrices
to be substituted after the bounded test has been compiled. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 36500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)
open RationalBoundedArrowCode (valid subst_valid valid_formula)
open RationalSlicedFrame (arrowPair subst_arrowPair formula_arrowPairB formula_integralRectB formula_modAtB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_bounded indexedArrow (p a m b r K B C D U S T i) as indexedArrowB formula_indexedArrowB
  using [formula_integralRectB]
ipra_bounded indexedMarks (p a m b r K B C D U S T i G F) as indexedMarksB formula_indexedMarksB
  using [formula_modAtB]
ipra_bounded markedArrow (p a m b r K B C D U S T i G F) as markedArrowB formula_markedArrowB
  using [formula_indexedArrowB,formula_indexedMarksB]

def readCode (p a e m b A P K B C D U L G F N cap S T i k : PTm n) :=
  valid k N cap ⋏ arrowPair p a e (a+one) m A P K L S T ⋏
    markedArrow p a m b (monus m b) K B C D U S T i G F

ipra_subst readCode [subst_valid,subst_arrowPair,subst_markedArrow,subst_ap2]

ipra_bounded readCode (p a e m b A P K B C D U L G F N cap S T i k) as readCodeB formula_readCodeB
  using [valid_formula,formula_arrowPairB,formula_markedArrowB]

private def codeTest : BFm 21 :=
  readCodeB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) (var 13)
    (var 14) (var 15) (var 16) (var 17) (var 18) (var 19) (var 20)

def codeBit (p a e m b A P K B C D U L G F N cap S T i k : PTm n) :=
  bit codeTest ![p,a,e,m,b,A,P,K,B,C,D,U,L,G,F,N,cap,S,T,i,k]

def markedBit (ρ : PTm 2) (p a e m b A P K B C D U L G F N cap x y i k : PTm n) :=
  codeBit p a e m b A P K B C D U L G F N cap (inst2 ρ (fstT k) x) (inst2 ρ (sndT k) y) i k

ipra_subst codeBit [bit_subst]
ipra_subst markedBit [subst_codeBit,subst_inst2,subst_fstT,subst_sndT]

theorem codeBit_iff (p a e m b A P K B C D U L G F N cap S T i k : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (codeBit p a e m b A P K B C D U L G F N cap S T i k ≐ one)
      (readCode p a e m b A P K B C D U L G F N cap S T i k) := by
  have spec := bounded_reflection (Γ := Γ) codeTest ![p,a,e,m,b,A,P,K,B,C,D,U,L,G,F,N,cap,S,T,i,k]
  rw [codeTest,formula_readCodeB,subst_readCode] at spec
  exact spec

theorem markedBit_cases (ρ : PTm 2) (p a e m b A P K B C D U L G F N cap x y i k : PTm n) :
    Γ ⊢[PRAAx] Bit (markedBit ρ p a e m b A P K B C D U L G F N cap x y i k) :=
  bit_cases codeTest ![p,a,e,m,b,A,P,K,B,C,D,U,L,G,F,N,cap,
    inst2 ρ (fstT k) x,inst2 ρ (sndT k) y,i,k]

theorem markedBit_iff (ρ : PTm 2) (p a e m b A P K B C D U L G F N cap x y i k : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (markedBit ρ p a e m b A P K B C D U L G F N cap x y i k ≐ one)
      (markedCode ρ p a e m b A P K B C D U L G F N cap x y i k) :=
  codeBit_iff p a e m b A P K B C D U L G F N cap (inst2 ρ (fstT k) x) (inst2 ρ (sndT k) y) i k

#print axioms formula_indexedArrowB
#print axioms formula_indexedMarksB
#print axioms formula_markedArrowB
#print axioms formula_readCodeB

#print axioms codeBit_iff
#print axioms markedBit_cases
#print axioms markedBit_iff

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
