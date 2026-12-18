import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBasisEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortRowsVariation

/-! # Auxiliary lengths are independent of the selected basis

Compare the auxiliary columns before and after inserting the common
support table, then apply the filling to each class. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 11800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianColumnTransfer (agrees subst_agrees mapped)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TableAddress (addresses)
open TerminalGeneratorReference (referenceClasses subst_referenceClasses at_reference)
open TerminalGeneratorSide (reference subst_reference)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalSourceShortRowsVariation (stacked_address_at)
open TerminalThetaPolynomial (assemble_auxiliary)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {c b k r j M : PTm n}

theorem basis_tail_packets (A P N G X o : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] lt p c)
    (hj : Γ ⊢[PRAAx] lt j k) (late : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] cell (packetsAt A P c N k G X r o) p j ≐ cell (family A P c N k G X r) p j := by
  refine (column_at _ _ _ _ _ _ _ _ _ _ hp hj).eqTrans
    (Prf.eqTrans ?_ (column_at _ _ _ _ _ _ _ _ _ _ hp hj).eqSymm)
  unfold basisPackets
  ipra_rw [assemble_auxiliary P (addresses o X r) X hp hj late] using [subst_column]

private theorem auxiliary_class (A P m i N G X o : PTm n) {p : PTm n}
    (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) (late : Γ ⊢[PRAAx] le r j) :
    let T := fun B => entry (referenceClasses B m i c N k G X r) p
    Γ ⊢[PRAAx] agrees (T (packetsAt A P c N k G X r o)) (T (family A P c N k G X r)) N j j := by
  intro T
  unfold agrees
  ipra_enter [hy] with [hp,hj,late] using [T,subst_referenceClasses,subst_entry,
    subst_cell,subst_packetsAt,subst_family]
  ipra_scope y sh Δ shifting [A,P,m,i,c,N,k,G,X,r,o,p,j]
  have read (B : PTm _) := at_reference B m' i' c' N' k' G' X' r' p' y j' hp hy hj
  refine (read _).eqTrans (Prf.eqTrans ?_ (read _).eqSymm)
  ipra_rw [basis_tail_packets A' P' N' G' X' o' hp hj late] using [TerminalGeneratorReference.subst_reference]

theorem auxiliary_reference (E A P m i N G X o : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (late : Γ ⊢[PRAAx] le r j) :
    let T := fun B => reference E B m i c b N k G X r
    Γ ⊢[PRAAx] agrees (T (packetsAt A P c N k G X r o)) (T (family A P c N k G X r)) (b*c) j j := by
  intro T
  unfold agrees
  ipra_enter [ht] with [hj,late] using [T,subst_reference,subst_cell,subst_packetsAt,subst_family]
  ipra_scope t sh Δ shifting [E,A,P,m,i,c,b,N,k,G,X,r,o,j]
  have hb := OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) ht)
  have hp := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hb) ht
  have h := (div_mod_at (x := t) (Common.pos_of_one_le hb)).andE₂
  let F := RationalRowSpanGaussianEmbedding.matrix E' b' N'
  have read (B : PTm _) := stacked_address_at F (referenceClasses B m' i' c' N' k' G' X' r')
    c' b' N' k' t j' hb ht hj
  have e := mapped (b := b') F (auxiliary_class A' P' m' i' N' G' X' o' hp hj late) hj hj
  ipra_specialize e at (rem t b') as same with [h] using [agrees]
  have x := read (packetsAt A' P' c' N' k' G' X' r' o')
  have y := read (family A' P' c' N' k' G' X' r')
  unfold TerminalSourceShortNorm.classRows TerminalFillingValueRows.valueRows at x y
  exact x.eqTrans (same.eqTrans y.eqSymm)

theorem auxiliary_before_basis (E A P m i N G X o : PTm n)
    (h : Γ ⊢[PRAAx] auxiliaryColumns one (reference E (family A P c N k G X r) m i c b N k G X r)
      (b*c) k r zero M) :
    Γ ⊢[PRAAx] auxiliaryColumns one (reference E (packetsAt A P c N k G X r o) m i c b N k G X r)
      (b*c) k r zero M := by
  refine GaussianColumnTransfer.auxiliary ?_ h
  ipra_enter [hj,late] using [subst_agrees,subst_reference,subst_packetsAt,subst_family]
  exact auxiliary_reference _ _ _ _ _ _ _ _ _ hj late

#print axioms basis_tail_packets
#print axioms auxiliary_reference
#print axioms auxiliary_before_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
