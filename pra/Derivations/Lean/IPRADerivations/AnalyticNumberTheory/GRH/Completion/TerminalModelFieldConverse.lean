import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldCofactors

/-! The solver produces explicit Bézout cofactors from the quotient domain property. Hence the criterion with existential cofactors is exact in a singly generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalEulerQuotient (original)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (subst_qmul subst_qadd subst_evaluate)
open GaussianRationalSyntheticDivision (subst_qone)
open RationalGaussianEmbedding (embed_congr)
open RationalPolynomialGaussianEmbedding (coefficients)
open TerminalCrossCoprime (identity)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSource (singleton)
open TerminalQuotientDomain (domain)
open TerminalQuotientKernel (zeroAt)

variable {M : PRAModel} {x : M.V}

theorem nonzero_rows (g : Generated M x) {A m : PTm 1}
    (ha : nontrivial A m (theory M x)) :
    neg (zeroAt (rows A m) m) ∈ theory M x := by
  obtain ⟨i,hi,ne⟩ := ha
  refine (occurs_iff g (rows A m) m).mp ⟨i,hi,?_⟩
  intro e
  apply ne
  exact close (maximal M x) (Γ := [lt i m, embed (cell (rows A m) i zero) ≐ qzero])
    (by simp [Uses,hi,e]) ((embed_congr (singleton A m i Prf.hyp0)).eqSymm.eqTrans Prf.hyp1)

theorem explicit_identity (g : Generated M x) {P A m : PTm 1}
    (hm : le one m ∈ theory M x)
    (hd : domain (rows (normalized P m) m) m ∈ theory M x)
    (ha : nontrivial A m (theory M x)) :
    identity (original P m) (coefficients A m) (offset P A m) (factor P A m) ∈ theory M x := by
  have nz := nonzero_rows g ha
  rw [identity,all_iff g]
  intro z
  simp only [Fm.subst_eq,subst_qadd,subst_qmul,subst_evaluate,subst_qone,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  let Δ := [le one m, domain (rows (normalized P m) m) m, neg (zeroAt (rows A m) m)]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,hm,hd,nz]
  exact close (maximal M x) use (solve_at P A m z Prf.hyp0 Prf.hyp1 Prf.hyp2)

theorem domain_iff_coprime (g : Generated M x) (P m : PTm 1)
    (hm : le one m ∈ theory M x) :
    domain (rows (normalized P m) m) m ∈ theory M x ↔ Coprime (theory M x) P m :=
  ⟨fun hd _ ha => ⟨_,_,explicit_identity g hm hd ha⟩,domain_of_coprime g hm⟩

#print axioms nonzero_rows
#print axioms explicit_identity
#print axioms domain_iff_coprime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
