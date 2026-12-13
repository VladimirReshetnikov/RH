import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitDegree

/-! The row at coordinate l is the selected sum multiplied by t^l. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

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
open ReplayLinear (unitDirections unitValues labelsBounded unitData subst_unitData unitBody unitSum unit_body_at)
open MinorSubst (powerSites subst_powerSites)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry rowSumBody columnSumBody
  row_sum_at column_sum_at rowFirst columnFirst)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerGrid (E : PTm 2) : PTm 3 :=
  let r := fstT (var 2)
  let s := sndT (var 2)
  qmul (visibleNat (pw (sndT r) (var 0)))
    (qmul (visibleNat (eqb (var 0) (inst2 E (var 1) (fstT r))))
      (cell (fstT s) (sndT s) (var 1)))

theorem power_grid_at (E : PTm 2) (x t A i l a : PTm n) :
    Γ ⊢[PRAAx] inst3 (powerGrid E) l a (unitData x t A i) ≐
      qmul (visibleNat (pw t l)) (qmul (visibleNat (eqb l (inst2 E a x))) (cell A i a)) := by
  rw [inst3]
  simp only [powerGrid,unitData,subst_qmul,subst_visibleNat,pw,subst_ap2,subst_eqb,subst_inst2,
    subst_cell,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have r := fst_pair (Γ := Γ) (pairT x t) (pairT A i)
  have u := snd_pair (Γ := Γ) (pairT x t) (pairT A i)
  refine qmul_congr (visible_congr (congrAp2 powF (.eqRefl _) r.sndE)) ?_
  exact qmul_congr (visible_congr (Common.congrEqb (.eqRefl l) (congrInst2 E (.eqRefl _) r.fstE)))
    (entry_congr (entry_congr u.fstE u.sndE) (.eqRefl _))

theorem power_row (E : PTm 2) (m x t A i l : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowSumBody (powerGrid E)) l (pairT m (unitData x t A i)) ≐
      qmul (visibleNat (pw t l)) (unitSum E m x l A i) := by
  refine (row_sum_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (sum_multiply (unitBody E) (visibleNat (pw t l)) m (unitData x l A i))
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody (powerGrid E)) _ _ _ _ ?_
  ipra_enter [_ha] using [subst_pairT,subst_unitData,subst_visibleNat]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((power_grid_at E _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (unit_body_at E _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

#print axioms power_grid_at
#print axioms power_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
