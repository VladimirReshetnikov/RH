import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyWitness
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # A primitive recursive decision and witness for homothety

Search the bounded list of column words for a multiplier. Test the
decoded result even on failure. Every positive answer therefore comes
with a certificate, and any homothety supplies a word within the bound. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula leastAt leastAt_le leastAt_hit subst_pack)
open RationalCosetCode (factorMatrix)
open RationalIntegralAdjugate (adj)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalColumnSearch (count read read_integer subst_count subst_read)
open RationalCosetCode (sameLattice)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B X b U V : PTm n}

private def trialCode : BFm 6 :=
  multiplierSyntax (var 1) (var 2) (var 3) (var 4) (read (var 4) (var 5) (var 0))

def multiplierIndex (E A B d H : PTm n) := leastAt trialCode (count d H) ![E,A,B,d,H]

theorem subst_multiplierIndex {m : ℕ} (σ : Fin n → PTm m) (E A B d H : PTm n) :
    Syn.subst σ (multiplierIndex E A B d H) =
      multiplierIndex (Syn.subst σ E) (Syn.subst σ A) (Syn.subst σ B) (Syn.subst σ d) (Syn.subst σ H) := by
  simp only [multiplierIndex,leastAt,wit,Search.mu,subst_ap2,subst_pack,subst_count]
  congr 2
  funext i
  fin_cases i <;> rfl

def multiplier (E e d D A B : PTm n) :=
  let H := multiplierRadius e d D A B
  read d H (multiplierIndex E A B d H)

ipra_subst multiplier [subst_read,subst_multiplierIndex,subst_multiplierRadius]

def homothetyBit (E e d D A B : PTm n) := multiplierBit E A B d (multiplier E e d D A B)

ipra_subst homothetyBit [subst_multiplierBit,subst_multiplier]

theorem homothetyBit_cases (E e d D A B : PTm n) :
    Γ ⊢[PRAAx] Bit (homothetyBit E e d D A B) :=
  multiplierBit_cases _ _ _ _ _

private theorem trial_at (E A B d H j : PTm n) :
    (formula trialCode).subst (Fin.cons j ![E,A,B,d,H]) =
      multiplierTest E A B d (read d H j) := by
  rw [trialCode,multiplier_formula,subst_multiplierTest,subst_read]
  rfl

theorem homothetyBit_of_span (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (pa : Γ ⊢[PRAAx] le one (weight A d))
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (stable : Γ ⊢[PRAAx] stableLattice E B d)
    (hb : Γ ⊢[PRAAx] le one b) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V) :
    Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one := by
  let H := multiplierRadius e d D A B
  ipra_rcases homothety_witness field base ie cap hd ia pa ib pb stable hb live span as ⟨lt,hit⟩
  rw [← trial_at] at hit
  have bound := lt_of_le_of_lt (leastAt_le trialCode (count d H) ![E,A,B,d,H] hit) lt
  have found := leastAt_hit trialCode _ ![E,A,B,d,H] bound
  rw [trial_at] at found
  exact (multiplierBit_iff E A B d (multiplier E e d D A B)).iffMpr found

theorem homothetyBit_spec (base : Γ ⊢[PRAAx] integerBasis E d) (hd : Γ ⊢[PRAAx] le one d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (pa : Γ ⊢[PRAAx] le one (weight A d))
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one) :
    let Y := multiplier E e d D A B
    let M := multiplied E B d Y
    let S := scaledTarget A B d
    let T := factorMatrix S M d d
    Γ ⊢[PRAAx] integerRect Y d one ⋏ neg (vecZero Y d) ⋏
      (norm E d Y ≐ targetNorm A B d) ⋏ sameLattice M S d (adj T d) T := by
  intro Y M S T
  have iy : Γ ⊢[PRAAx] integerRect Y d one := read_integer _ _ _
  have test := (multiplierBit_iff E A B d Y).iffMp hit
  have pos := le_congr (.eqRefl _) test.andE₁.eqSymm (target_positive pa pb)
  refine ipra_and [iy,?_,test.andE₁,span_of_multiplier base ia pa ib pb hd iy test]
  exact .impI ((OrderTactics.ne_zero_of_one_le pos).wk.impE (norm_of_zero base.wk iy.wk hd.wk Prf.hyp0))

#print axioms subst_multiplierIndex
#print axioms subst_multiplier
#print axioms subst_homothetyBit
#print axioms homothetyBit_cases
#print axioms homothetyBit_of_span
#print axioms homothetyBit_spec

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
