import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! A scalar common to every term can be pulled out of the sum of residue vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at scalarVector subst_scalarVector scalar_vector_at)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def scaledTerms (f g : PTm 2) (q F N a x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐
    scalarVector (Syn.shift q) (Syn.shift F) (Syn.shift a) (inst2 g (var 0) (Syn.shift x)))
ipra_subst scaledTerms [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_scalarVector]

private theorem read_coordinate (f : PTm 2) (x i l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody one f) i (pairT x l) ≐ entry (inst2 f i x) l := by
  refine (coordinate_body_at one f x i l).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 one i x * entry (inst2 f i x) l ≐ _
  rw [SumTactics.inst2_one]
  exact one_mul _

private theorem sum_scale_at (f g : PTm 2) (q F N a x l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] scaledTerms f g q F N a x)
    (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] weightedCoordinate one f q N x l ≐ rem (a * weightedCoordinate one g q N x l) q := by
  have pos := Common.pos_of_one_le hq
  refine (rem_sum_factor (coordinateBody one f) (coordinateBody one g) N q a
    (pairT x l) (pairT x l) hq ?_).eqTrans
    (rem_mul_congr pos (.eqRefl (rem a q)) (rem_rem' _ pos).eqSymm)
  ipra_enter [hi] with [hl,hq]
  ipra_scope i sh Δ shifting [x,l]
  have e := (entry_congr (h.allOpen.wk.impE hi) (.eqRefl l')).eqTrans
    (scalar_vector_at _ _ _ _ _ hl)
  ipra_rw [read_coordinate f x' i l',read_coordinate g x' i l']
  exact rem_eq_of_eq_rem (Common.pos_of_one_le hq) e

theorem sum_scale (f g : PTm 2) (q F N a x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐
      scalarVector (Syn.shift q) (Syn.shift F) (Syn.shift a) (inst2 g (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] weightedVector one f q F N x ≐ scalarVector q F a (weightedVector one g q F N x) := by
  change Γ ⊢[PRAAx] scaledTerms f g q F N a x at h
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [h,hq] using [subst_scaledTerms,subst_weightedVector,subst_scalarVector]
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_
    (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  exact (sum_scale_at _ _ _ _ _ _ _ _ hq h hl).eqTrans
    (congrAp2 remF (congrMul (.eqRefl _) (weighted_vector_at _ _ _ _ _ _ _ hl).eqSymm) (.eqRefl _))

#print axioms sum_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
