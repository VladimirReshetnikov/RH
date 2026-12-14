import IPRADerivations.Algebra.DividedPowers.TableRescaleProduct
import IPRADerivations.Algebra.DividedPowers.TableScalars
import IPRADerivations.Algebra.DividedPowers.TablePrefix
import IPRADerivations.Algebra.FiniteSeries.JetRescaleAction

/-! # Linear substitution on the ring of divided-power tables

Rescaling commutes with reduction, so it acts on the quotient.
The map fixes every constant series. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable (c : TableContext Γ) (z : PTm n)

private theorem rescale_reduced (A B : PTm n) (h : Γ ⊢[PRAAx] reduceTable c A ≐ reduceTable c B) :
    Γ ⊢[PRAAx] reduceTable c (jetRescale c.q c.F c.R c.S c.N z A) ≐
      reduceTable c (jetRescale c.q c.F c.R c.S c.N z B) :=
  (jet_rescale_act _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm.eqTrans
    ((jet_rescale_congr _ _ _ _ _ (.eqRefl _) h).eqTrans (jet_rescale_act _ _ _ _ _ _ _ _ c.hq c.hF c.hR))

variable [ModularCoefficients]

def rescaleHom : Carrier c →+* Carrier c where
  toFun := Quotient.map (jetRescale c.q c.F c.R c.S c.N z) (rescale_reduced c z)
  map_zero' := of_table_congr c (jet_rescale_zero _ _ _ _ _ _)
  map_one' := (of_table_congr c (jet_rescale_const _ _ _ _ _ _ _)).trans (of_table_reduced c _)
  map_add' a b := by
    induction a using table_ind c
    induction b using table_ind c
    exact of_table_congr c (jet_rescale_add _ _ _ _ _ _ _ _ (table_modulus_pos c))
  map_mul' a b := by
    induction a using table_ind c
    induction b using table_ind c
    exact of_table_congr c (table_rescale_mul _ _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem rescale_table (A : PTm n) :
    rescaleHom c z (ofTable c A) = ofTable c (jetRescale c.q c.F c.R c.S c.N z A) := rfl

theorem rescale_table_succ (A : PTm n) :
    rescaleHom c z (ofTable c A) = ofTable c (jetRescale c.q c.F c.R c.S (succ c.N) z A) :=
  (of_table_sequence_long c _ _ _ (le_of_lt (le_refl _))).symm

theorem rescale_const (M a : PTm n) (h : Γ ⊢[PRAAx] le c.N M) :
    rescaleHom c z (ofTable c (jetConst c.q c.F M a)) = ofTable c (jetConst c.q c.F M a) := by
  rw [of_table_const_long c M a h, rescale_table]
  exact (of_table_congr c (jet_rescale_const _ _ _ _ _ _ _)).trans (of_table_reduced c _)

#print axioms rescale_table
#print axioms rescale_table_succ
#print axioms rescale_const

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
