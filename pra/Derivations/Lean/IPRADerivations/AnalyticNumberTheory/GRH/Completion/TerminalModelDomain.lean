import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances

/-! Read the integral-domain test on pairs of coefficient lists at a generator. A nonzero remainder can be certified by one nonzero rational coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalQuotientDomain (domain row subst_row)
open TerminalQuotientKernel (zeroAt subst_zeroAt)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalMonicSplitProduct (productRemainder subst_productRemainder)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalGaussianEmbedding (embed subst_embed)
open GaussianRationalHorner (qzero subst_qzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem domain_iff (g : Generated M x) (F m : PTm 1) :
    domain F m ∈ theory M x ↔
      ∀ G H : PTm 1, rowShape G m zero ∈ theory M x → rowShape H m zero ∈ theory M x →
        zeroAt (productRemainder F G H m) m ∈ theory M x →
        zeroAt G m ∈ theory M x ∨ zeroAt H m ∈ theory M x := by
  have inner (G : PTm 1) : row F G m ∈ theory M x ↔
      ∀ H : PTm 1, rowShape H m zero ∈ theory M x →
        zeroAt (productRemainder F G H m) m ∈ theory M x →
        zeroAt G m ∈ theory M x ∨ zeroAt H m ∈ theory M x := by
    rw [row,all_iff g]
    simp only [Fm.subst_imp,Fm.subst_or,subst_rowShape,subst_zeroAt,subst_productRemainder,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,PTm.subst_zero]
    rfl
  rw [domain,all_iff g]
  simp only [Fm.subst_imp,subst_rowShape,subst_row,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,PTm.subst_zero]
  constructor
  · exact fun h G H a => (inner G).mp (h G a) H
  · exact fun h G a => (inner G).mpr (fun H => h G H a)

def occurs (G m : PTm 1) (Ω : Set (Fm PTm 1)) :=
  ∃ i : PTm 1, lt i m ∈ Ω ∧ (embed (cell G i zero) ≐ qzero) ∉ Ω

theorem occurs_iff (g : Generated M x) (G m : PTm 1) :
    occurs G m (theory M x) ↔ zeroAt G m ∉ theory M x := by
  have e : zeroAt G m ∈ theory M x ↔
      ∀ i : PTm 1, lt i m ∈ theory M x → (embed (cell G i zero) ≐ qzero) ∈ theory M x := by
    rw [zeroAt,all_iff g]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_embed,subst_cell,subst_qzero,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,PTm.subst_zero]
    rfl
  change occurs G m _ ↔ ¬ _
  rw [e]
  rw [not_forall]
  exact exists_congr fun _ => Classical.not_imp.symm

theorem domain_of_coefficients (g : Generated M x) (F m : PTm 1)
    (test : ∀ G H : PTm 1, rowShape G m zero ∈ theory M x → rowShape H m zero ∈ theory M x →
      occurs G m (theory M x) → occurs H m (theory M x) →
      occurs (productRemainder F G H m) m (theory M x)) : domain F m ∈ theory M x := by
  refine (domain_iff g F m).mpr ?_
  intro G H a b eq
  by_contra miss
  have h := not_or.mp miss
  exact (occurs_iff g _ _).mp (test G H a b ((occurs_iff g _ _).mpr h.1)
    ((occurs_iff g _ _).mpr h.2)) eq

#print axioms domain_iff
#print axioms occurs_iff
#print axioms domain_of_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances
