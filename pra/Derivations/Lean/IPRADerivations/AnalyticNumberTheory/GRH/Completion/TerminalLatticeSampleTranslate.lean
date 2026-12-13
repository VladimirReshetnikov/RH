import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleProgram

/-! Read all unselected translate columns by the program that
works directly with addresses. This is independent of the tuple
of translate labels and hence applies to the greedy tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode_congr subst_recode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SpreadColumnBasis (ambient ambient_at)
open SpreadTranslateTuple (labels)
open SpreadTranslateStack (stack width subst_stack subst_width)
open TerminalGeneratorCoordinate (projected subst_projected)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (P : PTm 3) (θ σ : PTm 1) (W d i k G X x y c b s : PTm n)

theorem translated_at (t j : PTm n)
    (a : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W d i k G X) (e : Γ ⊢[PRAAx] inst1 σ x ≐ y)
    (ht : Γ ⊢[PRAAx] lt t (k*c)) (hj : Γ ⊢[PRAAx] lt j (width b s)) :
    let F := stack (ambient σ P) b c s x
    let m := width b s
    Γ ⊢[PRAAx] cell (addressTable W F d i c k m G X m) t j ≐
      cell (stack (ambient σ (packetProgram P θ)) b (k*c) s x) t j := by
  intro F m
  let g := entry (labels b) (quo j s)
  have addr := (SpreadTranslateStack.read (ambient σ P) b c s x _ j (class_lt ht) hj).eqTrans
    (ambient_at σ P x y g _ _ e)
  have val := (SpreadTranslateStack.read (ambient σ (packetProgram P θ)) b (k*c) s x t j ht hj).eqTrans
    ((ambient_at σ (packetProgram P θ) x y g _ _ e).eqTrans (program_at P θ W d i k G X y t _ g a))
  exact (primary_address W F d i c k m G X m t j _ ht hj hj addr).eqTrans val.eqSymm

theorem translated_table
    (a : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W d i k G X) (e : Γ ⊢[PRAAx] inst1 σ x ≐ y) :
    let F := stack (ambient σ P) b c s x
    let m := width b s
    Γ ⊢[PRAAx] coefficientAgreement (addressTable W F d i c k m G X m)
      (stack (ambient σ (packetProgram P θ)) b (k*c) s x) (k*c) m := by
  dsimp only
  unfold coefficientAgreement equalRow
  ipra_enter [ht,hj] with [a,e] using [subst_sampleKey,subst_inst1,subst_addressTable,
    subst_stack,subst_width,subst_recode,subst_cell]
  exact recode_congr (translated_at P θ σ _ _ _ _ _ _ _ _ _ _ _ _ _ a e ht hj)

#print axioms translated_at
#print axioms translated_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
