import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignedLexVariation

/-! # Variation of a conditional comparison

When an indicator enables the comparison, a change of the implication
costs either a change of that indicator or a change of the comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (of_derivation)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {X Y p q : PTm 2} {K J N C d : PTm 1} {f : ZT 2}

theorem boundedIndicator.bimp (hp : boundedIndicator M x p N K) (hq : boundedIndicator M x q N J) :
    boundedIndicator M x (BooleanBits.bimp p q) N (K+J) :=
  (hp.complement.complement.mul hq.complement).complement

def lexOn (f : ZT 2) (X Y : PTm 2) (C : PTm 1) :=
  SignedLex.lexBit f X Y (inst1 C (var 1))

theorem lexOn_at (f : ZT 2) (X Y : PTm 2) (C i : PTm 1) :
    inst2 (lexOn f X Y C) i (var 0) =
      SignedLex.lexBit f (inst2 X i (var 0)) (inst2 Y i (var 0)) C := by
  simp only [lexOn,inst2,SignedLex.subst_lexBit,subst_inst1,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,inst1_var]

theorem boundedIndicator.guarded_lex (hp : boundedIndicator M x p N K)
    (left : coordinateDifferences M x f X C d N) (right : coordinateDifferences M x f Y C d N) :
    boundedIndicator M x (BooleanBits.bimp p (lexOn f X Y C)) N (K+(d+d)*C) := by
  refine hp.bimp (boundedIndicator.lexBit left right ?_)
  intro i _
  rw [lexOn_at]
  exact of_derivation .nil (.eqRefl _)

#print axioms boundedIndicator.bimp
#print axioms lexOn_at
#print axioms boundedIndicator.guarded_lex

end LeanProofs.IPRA.Analysis.RowVariation
