import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrobenius

/-! Restrict monic coefficient vectors to a shorter initial segment and a smaller modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_at (p I V j : PTm n) (hj : Γ ⊢[PRAAx] lt j I) :
    Γ ⊢[PRAAx] entry (scalarVector p I one V) j ≐ rem (entry V j) p :=
  (scalar_vector_at _ _ _ _ _ hj).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _))

theorem project_zero (p Q D I : PTm n) (hD : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] scalarVector p I one (digitRows Q D zero) ≐ digitRows p I zero := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hD] using [subst_scalarVector,subst_digitRows,subst_entry]
  ipra_scope l sh Δ shifting [p,Q,D,I]
  have a := zero_coordinates_at _ _ _ (packed_zero_coordinates Q' D') (lt_of_lt_of_le hl hD)
  have b := zero_coordinates_at _ _ _ (packed_zero_coordinates p' I') hl
  exact (project_at _ _ _ _ hl).eqTrans
    ((congrAp2 remF a (.eqRefl _)).eqTrans ((rem_zero _).eqTrans b.eqSymm))

theorem project_sum (p Q D I A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] scalarVector p I one (sumVector Q D A B) ≐
      sumVector p I (scalarVector p I one A) (scalarVector p I one B) := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hQ,hdiv,hD] using [subst_scalarVector,subst_sumVector,dvd,subst_entry]
  ipra_scope l sh Δ shifting [p,I,A,B]
  have pos := Common.pos_of_one_le hp
  refine (project_at _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  refine (congrAp2 remF (sum_vector_at _ _ _ _ _ (lt_of_lt_of_le hl hD)) (.eqRefl _)).eqTrans ?_
  refine (Division.rem_rem_of_mul pos (Common.pos_of_one_le hQ) (eq_of_dvd' pos hdiv)).eqTrans ?_
  refine (rem_add_rems _ _ pos).eqTrans ?_
  exact congrAp2 remF (congrAdd (project_at p' I' A' l hl).eqSymm
    (project_at p' I' B' l hl).eqSymm) (.eqRefl _)

theorem project_scale (p Q D I a A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (hD : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] scalarVector p I one (scalarVector Q D a A) ≐
      scalarVector p I a (scalarVector p I one A) := by
  refine packed_vectors_eq_of_entries I _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,hQ,hdiv,hD] using [subst_scalarVector,dvd,subst_entry]
  have pos := Common.pos_of_one_le hp
  refine (project_at _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  refine (congrAp2 remF (scalar_vector_at _ _ _ _ _ (lt_of_lt_of_le hl hD)) (.eqRefl _)).eqTrans ?_
  refine (Division.rem_rem_of_mul pos (Common.pos_of_one_le hQ) (eq_of_dvd' pos hdiv)).eqTrans ?_
  exact rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos (project_at _ _ _ _ hl)).eqSymm

#print axioms project_at
#print axioms project_zero
#print axioms project_sum
#print axioms project_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
