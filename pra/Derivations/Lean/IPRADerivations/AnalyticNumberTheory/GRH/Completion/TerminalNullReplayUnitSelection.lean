import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitSupport

/-! Pointwise multiplication of an equality indicator with the common
source power. The final sum collects every matching label in the row. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector coordinate_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (address subst_address address_lt volume subst_volume)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitData (x l A i : PTm n) := pairT (pairT x l) (pairT A i)
ipra_subst unitData

def unitBody (E : PTm 2) : PTm 2 :=
  let r := fstT (var 1)
  let t := sndT (var 1)
  qmul (visibleNat (eqb (sndT r) (inst2 E (var 0) (fstT r))))
    (cell (fstT t) (sndT t) (var 0))

def unitSum (E : PTm 2) (m x l A i : PTm n) :=
  GaussianRationalFiniteSum.sum (unitBody E) m (unitData x l A i)
ipra_subst unitSum [GaussianRationalFiniteSum.subst_sum]

theorem unit_body_at (E : PTm 2) (x l A i a : PTm n) :
    Γ ⊢[PRAAx] inst2 (unitBody E) a (unitData x l A i) ≐
      qmul (visibleNat (eqb l (inst2 E a x))) (cell A i a) := by
  rw [inst2]
  simp only [unitBody,unitData,subst_qmul,subst_visibleNat,subst_eqb,subst_inst2,subst_cell,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have r := fst_pair (Γ := Γ) (pairT x l) (pairT A i)
  have t := snd_pair (Γ := Γ) (pairT x l) (pairT A i)
  exact qmul_congr (visible_congr (Common.congrEqb r.sndE (congrInst2 E (.eqRefl _) r.fstE)))
    (entry_congr (entry_congr t.fstE t.sndE) (.eqRefl _))

#print axioms unit_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
