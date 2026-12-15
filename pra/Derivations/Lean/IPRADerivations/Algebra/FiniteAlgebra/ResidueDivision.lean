import IPRADerivations.Core.EvalTactics
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection

/-! # Coordinatewise division of a packed residue vector

The quotient and remainder reconstruct the input at any positive
modulus. The divisor need not divide the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotientBody : PTm 2 := quo (entry (sndT (var 1)) (var 0)) (fstT (var 1))

def quotientVector (p F T : PTm n) := sequence quotientBody F (pairT p T)
ipra_subst quotientVector [subst_sequence]

theorem quotient_vector_at (p F T l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (quotientVector p F T) l ≐ quo (entry T l) p := by
  refine (sequence_decode quotientBody hl).eqTrans ?_
  ipra_eval [quotientBody,subst_entry]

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
  exact (congrAp2 remF eq (.eqRefl _)).eqTrans (DiophantineNumberTheory.ModularCertificate.rem_add_congr pos
    ((Division.rem_idempotent pos).eqSymm.eqTrans (congrAp2 remF first.eqSymm (.eqRefl _)))
    (congrAp2 remF (project_at _ _ _ _ hl).eqSymm (.eqRefl _)))

#print axioms subst_quotientVector
#print axioms quotient_vector_at
#print axioms vector_division

end LeanProofs.IPRA.Algebra.FiniteAlgebra
