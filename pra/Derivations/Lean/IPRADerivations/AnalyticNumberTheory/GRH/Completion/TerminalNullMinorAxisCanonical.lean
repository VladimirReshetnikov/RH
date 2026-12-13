import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisRanges

/-! The valid family itself supplies every parameter except the common
dimension and the left radix. No external slot, selector or height bounds are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (initialRows)
open TerminalWeylCoefficientSplit (coefficientAgreement fillingCoordinates)
open GaussianRationalRightMapRank (rightMap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def canonical (a : Family n) (b m : PTm n) :=
  let E := labels a.diagram a.count
  let S := initialRows a.count
  let V := targets a.diagram a.count
  let L := succ (bound a b (succ m) m S V)
  let M := matrix a E b a.count (succ m) m S V
  let B := projected a b (succ m) m S V
  coefficientAgreement M (rightMap B a.coefficients L a.size a.extent) L a.extent ⋏
    coefficientAgreement B (fillingCoordinates M a.coefficients L a.size a.extent) L a.size

theorem uniform_coefficients (a : Family n) (b m : PTm n)
    (h : Γ ⊢[PRAAx] uniform a.diagram m a.count) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] canonical a b m := by
  have ha := uniform_alignment _ _ _ h
  have hd := ok.andE₂.andE₁
  have fit := fits _ _ _ _ _ _ (source_match a _ _ _ _ ha ok) hd
  have lay := uniform_layout _ _ _ h hd fit
  exact .andI (marked_matrix a _ b _ _ _ _ _ lay ha ok)
    (projected_matrix a _ b _ _ _ _ _ lay ha ok)

theorem coefficients_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (let a : Family 8 := ⟨var 0,var 1,var 2,var 3,var 4,var 5⟩
     a.valid ⟶ uniform a.diagram (var 6) a.count ⟶ canonical a (var 7) (var 6)) :=
  closeUniv 8 (.impI (.impI
    (uniform_coefficients ⟨var 0,var 1,var 2,var 3,var 4,var 5⟩ _ _ Prf.hyp0 Prf.hyp1)))

#print axioms uniform_coefficients
#print axioms coefficients_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
