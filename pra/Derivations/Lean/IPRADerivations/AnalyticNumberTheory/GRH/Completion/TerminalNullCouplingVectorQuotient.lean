import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPrimitive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

/-! An imprimitive power is a scalar multiple of its pointwise quotient.
The unit law ensures the original power already has reduced coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive)
open HeckeColengthMonicTensor (monicProductWord)
open Primes (prime)
open private scalar_unit_one from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTwistPower

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quotientBody : PTm 2 := quo (entry (sndT (var 1)) (var 0)) (fstT (var 1))

def quotientVector (p F T : PTm n) := sequence quotientBody F (pairT p T)
ipra_subst quotientVector [subst_sequence]

theorem quotient_vector_at (p F T l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (quotientVector p F T) l ≐ quo (entry T l) p := by
  refine (sequence_decode quotientBody hl).eqTrans ?_
  ipra_eval [quotientBody,subst_entry]

theorem imprimitive_at (p F T l : PTm n) (h : Γ ⊢[PRAAx] neg (primitiveVector p F T))
    (hl : Γ ⊢[PRAAx] lt l F) : Γ ⊢[PRAAx] dvd p (entry T l) := by
  have get {Δ : List (Fm PTm n)} (hall : Δ ⊢[PRAAx] Fm.all
      (lt (var 0) (Syn.shift F) ⟶ dvd (Syn.shift p) (entry (Syn.shift T) (var 0)))) :
      Δ ⊢[PRAAx] lt l F ⟶ dvd p (entry T l) := by
    simpa only [Fm.subst_imp,subst_lt,FactorVector.subst_dvd,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using hall.allE l
  ipra_by_contra miss with *
  exact h.impE (.impI (miss.wk.impE ((get Prf.hyp0).impE hl.wk)))

theorem monic_power_reduced (q F R S X i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] scalarVector q F one (monicPower q F R S X i) ≐ monicPower q F R S X i := by
  have pos := le_trans Common.one_le_two hq
  let C := monicProductWord q F R
  have e := scalar_unit_one (monicPacket q F R S) (raw_packet_modulus_positive q F C S pos)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q F C S
  unfold monicPacket at e
  ipra_rw [fields.andE₁,fields.andE₂.andE₁] at e using [subst_scalarVector,subst_unit]
  have red := monic_power_unit q F R S X i hq hF hR
  ipra_rw [red.eqSymm] using [subst_scalarVector]
  refine (monic_scalar_left _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  ipra_rw [e] using [subst_monicMul]

theorem power_of_imprimitive (q F R S p X i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (h : Γ ⊢[PRAAx] neg (primitiveVector p F (monicPower q F R S X i))) :
    Γ ⊢[PRAAx] monicPower q F R S X i ≐
      scalarVector q F p (quotientVector p F (monicPower q F R S X i)) := by
  refine (monic_power_reduced q F R S X i hq hF hR).eqSymm.eqTrans ?_
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,h] using [Fermat.subst_prime,neg,subst_primitiveVector,subst_monicPower,
    subst_scalarVector,subst_quotientVector]
  have factor := eq_of_dvd' (Common.pos_of_two_le hp.andE₁) (imprimitive_at _ _ _ _ h hl)
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  exact congrAp2 remF ((one_mul _).eqTrans (factor.eqTrans
    (congrMul (.eqRefl _) (quotient_vector_at _ _ _ _ hl).eqSymm))) (.eqRefl _)

#print axioms subst_quotientVector
#print axioms quotient_vector_at
#print axioms imprimitive_at
#print axioms monic_power_reduced
#print axioms power_of_imprimitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
