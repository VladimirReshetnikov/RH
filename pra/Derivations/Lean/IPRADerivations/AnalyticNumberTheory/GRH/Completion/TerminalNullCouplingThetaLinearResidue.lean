import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernel

/-! # Linear observations into characteristic p factor through residues

Divide every input coordinate by p, then apply the map at the
original modulus. The quotient contributes zero. Normalization of
the output is explicit because input codes may be arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem vector_division (q F p A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] scalarVector q F one A ≐
      sumVector q F (scalarVector q F p (quotientVector p F A)) (scalarVector p F one A) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,hp] using [subst_scalarVector,subst_sumVector,subst_quotientVector]
  ipra_scope l sh Δ shifting [q,p,F,A]
  have pos := Common.pos_of_one_le hq
  have eq := (div_mod_at (x := entry A' l) (Common.pos_of_one_le hp)).andE₁
  have first := (scalar_vector_at q' F' p' (quotientVector p' F' A') l hl).eqTrans
    (congrAp2 remF (congrMul (.eqRefl _) (quotient_vector_at _ _ _ _ hl)) (.eqRefl _))
  refine (project_at _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact (congrAp2 remF eq (.eqRefl _)).eqTrans (rem_add_congr pos
    ((Division.rem_idempotent pos).eqSymm.eqTrans (congrAp2 remF first.eqSymm (.eqRefl _)))
    (congrAp2 remF (project_at _ _ _ _ hl).eqSymm (.eqRefl _)))

def reducedOutput (f : PTm 2) (p I x : PTm n) :=
  Fm.all (scalarVector (Syn.shift p) (Syn.shift I) one (inst2 f (var 0) (Syn.shift x)) ≐
    inst2 f (var 0) (Syn.shift x))
ipra_subst reducedOutput [subst_inst2,subst_scalarVector,Syn.subst_shift,Syn.shift_subst]

theorem reduced_output_at (f : PTm 2) (p I x A : PTm n)
    (h : Γ ⊢[PRAAx] reducedOutput f p I x) :
    Γ ⊢[PRAAx] scalarVector p I one (inst2 f A x) ≐ inst2 f A x := by
  ipra_elim h at A using [reducedOutput,subst_inst2,subst_scalarVector]

theorem linear_residue (f : PTm 2) (q F p I x A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (lin : Γ ⊢[PRAAx] linearReduction f q F p I x) (red : Γ ⊢[PRAAx] reducedOutput f p I x) :
    Γ ⊢[PRAAx] inst2 f (scalarVector p F one A) x ≐ inst2 f A x := by
  have vanish := (linear_reduction_scale f q F p I x p (quotientVector p F A) lin).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ hp (dvd_self' (Common.pos_of_one_le hp)))
  refine Prf.eqSymm ?_
  refine (reduced_output_at _ _ _ _ A red).eqSymm.eqTrans ?_
  refine (linear_reduction_scale f q F p I x one A lin).eqSymm.eqTrans ?_
  refine (congrInst2 f (vector_division q F p A hq hp) (.eqRefl _)).eqTrans ?_
  refine (linear_reduction_add f _ _ _ _ _ _ _ lin).eqTrans ?_
  exact (sum_congr _ _ vanish (.eqRefl _)).eqTrans
    ((one_vec _ _ _).eqSymm.eqTrans (reduced_output_at _ _ _ _ _ red))

#print axioms vector_division
#print axioms reduced_output_at
#print axioms linear_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
