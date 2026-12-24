import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCandidateFamily
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectionTest
import IPRADerivations.Foundations.SignedLexBit

/-! # The comparison bit for a single trial

An unbalanced trial passes automatically. For a balanced trial the
input must precede or tie its output in signed lexicographic order. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open BooleanBits
open SignedLex (lex lexBit subst_lexBit lexBit_cases lexBit_iff)
open RationalColumnComparison (reader)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def passesBit (E e d D C X k : PTm n) :=
  let Y := trial E e d D C X k
  bimp (balancedBit E d C Y) (lexBit reader X Y d)

ipra_subst passesBit [bimp,bor,bnot,subst_balancedBit,subst_lexBit,subst_trial]

theorem passesBit_cases (E e d D C X k : PTm n) :
    Γ ⊢[PRAAx] Bit (passesBit E e d D C X k) :=
  bimp_bit (balancedBit_cases E d C (trial E e d D C X k))
    (lexBit_cases reader X (trial E e d D C X k) d)

theorem passesBit_iff (E e d D C X k : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (passesBit E e d D C X k ≐ one) (passes E e d D C X k) := by
  let Y := trial E e d D C X k
  have a := balancedBit_cases (Γ := Γ) E d C Y
  have test := bimp_iff a (lexBit_cases reader X Y d)
  have bal := balancedBit_iff (Γ := Γ) E d C Y
  have ord := lexBit_iff (Γ := Γ) reader X Y d
  change Γ ⊢[PRAAx] Fm.iff (passesBit E e d D C X k ≐ one)
    (balanced E d C Y ⟶ lex reader X Y d)
  refine Prf.iffI ?_ ?_
  · ipra_enter [p,h] with [test,bal,ord]
    ipra_rcases test.iffMp p as off | on with [bal,ord,h]
    · exact BoundedFormulas.clash _ off (bal.iffMpr h)
    · exact ord.iffMp on
  · ipra_enter [h] with [test,a,bal,ord]
    refine test.iffMpr ?_
    ipra_rcases a as off | on with [h,bal,ord]
    · exact .orI₁ off
    · exact .orI₂ (ord.iffMpr (h.impE (bal.iffMp on)))

def passesBody : PTm 2 :=
  let alg := fstT (var 1 : PTm 2)
  let dims := fstT (sndT (var 1 : PTm 2))
  let seed := sndT (sndT (var 1 : PTm 2))
  passesBit (fstT alg) (sndT alg) (fstT dims) (sndT dims) (fstT seed) (sndT seed) (var 0)

theorem passesBody_at (E e d D C X k : PTm n) :
    Γ ⊢[PRAAx] inst2 passesBody k (selectionData E e d D C X) ≐ passesBit E e d D C X k := by
  ipra_eval! [passesBody,selectionData,subst_passesBit]

theorem passesBody_le (E e d D C X k : PTm n) :
    Γ ⊢[PRAAx] le (inst2 passesBody k (selectionData E e d D C X)) one :=
  le_congr (passesBody_at E e d D C X k).eqSymm (.eqRefl _) (Common.monus_le_self _ _)

#print axioms subst_passesBit
#print axioms passesBit_cases
#print axioms passesBit_iff
#print axioms passesBody_at
#print axioms passesBody_le

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
