import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorQuotient

/-! Split the difference of two arbitrary packed vectors by division by p.
Agreement at precision p through the first I coordinates forces the
remainder vector to vanish on that prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open ModularArithmetic (difference_balance split_balance balance_zero)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelDifference (Q D A B : PTm n) :=
  sumVector Q D A (scalarVector Q D (monus Q one) B)
ipra_subst kernelDifference [subst_sumVector,subst_scalarVector]

def kernelQuotient (Q p D A B : PTm n) := quotientVector p D (kernelDifference Q D A B)
ipra_subst kernelQuotient [subst_quotientVector,subst_kernelDifference]

def kernelTail (Q p D A B : PTm n) := scalarVector p D one (kernelDifference Q D A B)
ipra_subst kernelTail [subst_scalarVector,subst_kernelDifference]

private theorem balance_at (Q D A B l : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (entry B l + entry (kernelDifference Q D A B) l) Q ≐ rem (entry A l) Q :=
  difference_balance Q _ _ _ hQ ((sum_vector_at _ _ _ _ _ hl).eqTrans
    (congrAp2 remF (congrAdd (.eqRefl _) (scalar_vector_at _ _ _ _ _ hl)) (.eqRefl _)))

/-- The two corrections recover every coordinate at precision Q, whether
or not the original vectors are normalized. -/
theorem kernel_decomposition (Q p D A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] scalarVector Q D one A ≐
      sumVector Q D (sumVector Q D B (scalarVector Q D p (kernelQuotient Q p D A B)))
        (kernelTail Q p D A B) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hQ,hp] using [subst_scalarVector,subst_sumVector,
    subst_kernelQuotient,subst_kernelTail]
  ipra_scope l sh Δ shifting [Q,p,D,A,B]
  let t := kernelDifference Q' D' A' B'
  have h := (scalar_vector_at Q' D' p' (quotientVector p' D' t) l hl).eqTrans
    (congrAp2 remF (congrMul (.eqRefl p') (quotient_vector_at _ _ _ _ hl)) (.eqRefl _))
  have first := (sum_vector_at Q' D' B' _ l hl).eqTrans
    (congrAp2 remF (congrAdd (.eqRefl _) h) (.eqRefl _))
  have total := (sum_vector_at Q' D' _ _ l hl).eqTrans
    (congrAp2 remF (congrAdd first (project_at p' D' t l hl)) (.eqRefl _))
  exact (project_at _ _ _ _ hl).eqTrans ((split_balance Q' p' _ _ _ hQ hp
    (balance_at Q' D' A' B' l hQ hl)).eqTrans total.eqSymm)

theorem kernel_tail_zero (Q p D I A B l : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p) (hdvd : Γ ⊢[PRAAx] dvd p Q)
    (hI : Γ ⊢[PRAAx] le I D)
    (eq : Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B)
    (hl : Γ ⊢[PRAAx] lt l I) :
    Γ ⊢[PRAAx] entry (kernelTail Q p D A B) l ≐ zero := by
  have live := lt_of_lt_of_le hl hI
  have same := (project_at p I A l hl).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl l)).eqTrans (project_at p I B l hl))
  exact (project_at _ _ _ _ live).eqTrans
    (balance_zero Q p _ _ _ hQ hp hdvd (balance_at Q D A B l hQ live) same)

theorem kernel_tail_lt (Q p D A B l : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p) (hdvd : Γ ⊢[PRAAx] dvd p Q)
    (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] lt (entry (kernelTail Q p D A B) l) Q :=
  lt_of_lt_of_le (lt_congr (project_at _ _ _ _ hl).eqSymm (.eqRefl p) (rem_lt _ _ hp))
    (dvd_le' (Common.pos_of_one_le hp) hdvd (Common.pos_of_one_le hQ))

theorem kernel_tail_reduced (Q p D A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p) (hdvd : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] scalarVector Q D one (kernelTail Q p D A B) ≐ kernelTail Q p D A B := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hQ,hp,hdvd] using [subst_scalarVector,subst_kernelTail,FactorVector.subst_dvd]
  ipra_scope l sh Δ shifting [Q,p,D,A,B]
  exact (project_at _ _ _ _ hl).eqTrans (Division.div_mod_of_lt (Common.pos_of_one_le hQ)
    (kernel_tail_lt Q' p' D' A' B' l hQ hp hdvd hl)).andE₂

#print axioms kernel_tail_reduced
#print axioms subst_kernelDifference
#print axioms subst_kernelQuotient
#print axioms subst_kernelTail
#print axioms kernel_decomposition
#print axioms kernel_tail_zero
#print axioms kernel_tail_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
