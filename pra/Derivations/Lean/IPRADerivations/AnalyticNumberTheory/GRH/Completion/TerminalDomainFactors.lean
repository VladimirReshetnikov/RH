import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDomainProducer

/-! Nonvanishing of the completed element from its three inputs.
Only genuine auxiliary columns require a nonzero gamma multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalHorner (qzero)
open RationalArithmetic (select_one)
open RationalGaussianEmbedding (embed scalarOne embed_one embed_congr)
open RationalIntegerNormalization (positive_form)
open RationalMonicSplitProduct (productRemainder product_remainder_shape)
open TerminalLocalRemainder (iterate shape start advance)
open TerminalQuotientKernel (zeroAt at_cell)
open TerminalQuotientDomain (domain factors)

namespace TerminalDomainFactors

variable {n : ℕ} {Γ : List (Fm PTm n)}

def live (G m : PTm n) := neg (zeroAt G m)
def state (F G m j : PTm n) := live (iterate F G m scalarOne j) m
private def schema (F G m j : PTm n) : BFm n := .not (.all m
  (.eq (embed (cell (Syn.shift (iterate F G m scalarOne j)) (var 0) zero)) qzero))

ipra_subst live [neg]
ipra_subst state

private theorem schema_eq (F G m j : PTm n) : formula (schema F G m j) = state F G m j := rfl

theorem start_live (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] state F G m zero := by
  unfold state
  ipra_rw [start F G m scalarOne]
  have hi : Γ ⊢[PRAAx] lt (pred m) m := le_congr (positive_form hm) (.eqRefl _) (le_refl m)
  have hit := (succ_eq_add_one (pred m) (Γ := Γ)).eqSymm.eqTrans (positive_form hm).eqSymm
  have d := (TerminalLocalConstant.lookup scalarOne m (pred m) hi).eqTrans
    (select_one _ _ _ (eqb_of_eq hit))
  have e := (embed_congr d).eqTrans embed_one
  exact .impI (gaussian_one_nonzero.impE (e.eqSymm.wk.eqTrans (at_cell _ _ _ Prf.hyp0 hi.wk)))

theorem product (F G H m : PTm n)
    (field : Γ ⊢[PRAAx] domain F m) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hh : Γ ⊢[PRAAx] rowShape H m zero) (a : Γ ⊢[PRAAx] live G m) (b : Γ ⊢[PRAAx] live H m) :
    Γ ⊢[PRAAx] live (productRemainder F G H m) m :=
  .impI (.orE (factors _ _ _ _ field.wk hg.wk hh.wk Prf.hyp0)
    (a.wk.wk.impE Prf.hyp0) (b.wk.wk.impE Prf.hyp0))

theorem power (F G m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (field : Γ ⊢[PRAAx] domain F m) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (a : Γ ⊢[PRAAx] live G m) :
    Γ ⊢[PRAAx] state F G m u := by
  let S := schema (Syn.shift F) (Syn.shift G) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,schema_eq,subst_state,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact start_live _ _ _ hm
    · simp only [S,schema_eq,subst_state,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [field,hg,a] using [subst_rowShape]
      ipra_scope j sh Δ shifting [F,G,m]
      unfold state
      ipra_rw [advance F' G' m' scalarOne j]
      exact product _ _ _ _ field (shape _ _ _ _ _) hg ih a
  ipra_elim all at u using [S,schema_eq,subst_state]

theorem combined (F D G Z m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (field : Γ ⊢[PRAAx] domain F m) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (d : Γ ⊢[PRAAx] live D m) (g : Γ ⊢[PRAAx] u ≐ zero ⋎ live G m) (z : Γ ⊢[PRAAx] live Z m) :
    Γ ⊢[PRAAx] live (TerminalCorrectedElement.element F D G Z m u) m := by
  have t : Γ ⊢[PRAAx] state F G m u := by
    ipra_cases g as [eq,active] with [hm,field,hg]
    · ipra_rw [eq]
      exact start_live F G m hm
    · exact power F G m u hm field hg active
  exact product _ _ _ _ field (product_remainder_shape _ _ _ _) hz
    (product _ _ _ _ field hd (shape _ _ _ _ _) d t) z

#print axioms combined

end TerminalDomainFactors

namespace TerminalCorrectedGram.Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n) (r : PTm n)

def factorsLive :=
  TerminalDomainFactors.live a.D a.degree ⋏
  (a.auxiliary r ≐ zero ⋎ TerminalDomainFactors.live a.G a.degree) ⋏
  TerminalDomainFactors.live a.Z a.degree

theorem live_of_factors (hm : Γ ⊢[PRAAx] le one a.degree)
    (field : Γ ⊢[PRAAx] a.fieldTest) (h : Γ ⊢[PRAAx] a.factorsLive r) :
    Γ ⊢[PRAAx] a.live r :=
  TerminalDomainFactors.combined a.F a.D a.G a.Z a.degree (a.auxiliary r) hm field
    (TerminalCrossScalar.ready _ _ _ _ _ hm).andE₂.andE₂ (TerminalCrossScalar.shaped _ _)
    (TerminalCrossScalar.shaped _ _) h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂

#print axioms live_of_factors

end TerminalCorrectedGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
