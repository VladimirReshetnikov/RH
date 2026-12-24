import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralLineAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalanceVariation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPassesBit
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.ImplicationVariation

/-! # Variation of one trial in the selection test

The balance test on a fixed trial multiple costs at most 4d² changes.
Two weak orders on each affine coordinate cost at most 2d more. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerBasis integerRect)
open LeanProofs.IPRA.SumTactics (inst2_monus inst2_mul inst2_one)
open BooleanBits (bimp bor bnot)
open RowVariation (boundedIndicator lexOn_at pull inst2_pull)

variable {M : PRAModel} {x : M.V} {X : PTm 2} {P Q d N i j : PTm 1} {E C : PTm 1} {e D : PTm 1}

def trialCost {n : ℕ} (d : PTm n) := balanceCost d + (one+one)*d

def trialTests (E e d D C : PTm 1) (X : PTm 2) : PTm 3 :=
  let y := (var 2 : PTm 3)
  passesBit (inst1 E y) (inst1 e y) (inst1 d y) (inst1 D y) (inst1 C y) (inst2 X (var 0) y) (var 1)

theorem trialTests_at (E e d D C : PTm 1) (X : PTm 2) (i k : PTm 1) :
    inst3 (trialTests E e d D C X) i k (var 0) = passesBit E e d D C (inst2 X i (var 0)) k := by
  rw [inst3,trialTests,subst_passesBit]
  simp only [subst_inst1,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  change passesBit (inst1 E (var 0)) (inst1 e (var 0)) (inst1 d (var 0)) (inst1 D (var 0))
    (inst1 C (var 0)) (inst2 X i (var 0)) k = _
  simp only [inst1_var]

open GuardedTotalization (sel_cases)
open RationalColumnSearch (read read_integer)
open RationalIntegralBlocks (subst_integerRect)

/-- Integrality of a trial multiplier needs no algebra laws. -/
theorem trial_integer {n : ℕ} {Γ : List (Fm PTm n)} {d e : PTm n} (E D C k : PTm n)
    (ie : Γ ⊢[PRAAx] integerRect e d one) :
    Γ ⊢[PRAAx] integerRect (trialUnit E e d D C k) d one := by
  let V := read d (transitionBound d D C) k
  have h : Γ ⊢[PRAAx] (trialUnit E e d D C k ≐ V) ⋎ (trialUnit E e d D C k ≐ e) :=
    sel_cases (Common.eqb_zero_or_one (norm E d V) one)
  ipra_rcases h as a | b with [ie]
  · ipra_rw [a] using [subst_integerRect]
    exact read_integer _ _ _
  · ipra_rw [b] using [subst_integerRect]
    exact ie

theorem IntegralLine.trial_test (line : IntegralLine M x X P Q d N)
    (base : integerBasis E d ∈ theory M x)
    (ie : integerRect e d one ∈ theory M x) (hd : le one d ∈ theory M x) (D C k : PTm 1) :
    boundedIndicator M x (pull (colB (trialTests E e d D C X)) (pairT k (var 0))) N (trialCost d) := by
  have iv := ipra_fact [ie] => trial_integer E D C k ie
  have other := line.product base iv
  refine ((other.balance base hd C).guarded_lex line.coordinates other.coordinates).congr ?_
  intro i _
  rw [inst2_pull,inst1_var]
  ipra_derive []
  refine Prf.eqSymm ((Fubini.col_pt _ _ _ _).eqTrans ?_)
  rw [trialTests_at]
  simp only [bimp,bor,bnot,inst2_monus,inst2_one,inst2_mul,balanceOn_at,lexOn_at,productOn_at]
  exact .eqRefl _

#print axioms trial_integer
#print axioms trialTests_at
#print axioms IntegralLine.trial_test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
