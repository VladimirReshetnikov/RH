import IPRADerivations.Algebra.FiniteSeries.GapSeries
import IPRADerivations.Algebra.FiniteSeries.WeightedColumns

/-! # Evaluate the same gap sum on each row of a matrix -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def familyData (p F R S N t M Z E Λ r d : PTm n) :=
  pairT (pairT (pairT p F) (pairT R S))
    (pairT (pairT (pairT N t) (pairT M Z)) (pairT (pairT E Λ) (pairT r d)))
omit [Coefficients] in
ipra_subst familyData

def familyArgs : PTm 2 :=
  let x := var 1
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (fstT (sndT x))
  let l := sndT (fstT (sndT x))
  let g := fstT (sndT (sndT x))
  let z := sndT (sndT (sndT x))
  gapData (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (linearForm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (entry (fstT l) (var 0)) (sndT l))
    (fstT g) (sndT g) (fstT z)

theorem family_args_at (p F R S N t M Z E Λ r d h : PTm n) :
    Γ ⊢[PRAAx] inst2 familyArgs h (familyData p F R S N t M Z E Λ r d) ≐
      gapData p F R S N (linearForm p F R S N t (entry M h) Z) E Λ r := by
  ipra_eval [familyArgs,familyData,subst_gapData,subst_linearForm,subst_entry]

def formSeriesBody : PTm 2 :=
  let x := var 1
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (fstT (sndT x))
  let l := sndT (fstT (sndT x))
  let g := fstT (sndT (sndT x))
  let z := sndT (sndT (sndT x))
  gapSeries (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (linearForm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (entry (fstT l) (var 0)) (sndT l))
    (fstT g) (sndT g) (fstT z) (sndT z)

theorem form_series_at (p F R S N t M Z E Λ r d h : PTm n) :
    Γ ⊢[PRAAx] inst2 formSeriesBody h (familyData p F R S N t M Z E Λ r d) ≐
      gapSeries p F R S N (linearForm p F R S N t (entry M h) Z) E Λ r d := by
  ipra_eval [formSeriesBody,familyData,subst_gapSeries,subst_linearForm,subst_entry]

def formRowBody : PTm 2 :=
  let x := sndT (var 1)
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (fstT (sndT x))
  let l := sndT (fstT (sndT x))
  let g := fstT (sndT (sndT x))
  let z := sndT (sndT (sndT x))
  gapSeriesRow (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (linearForm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (entry (fstT l) (var 0)) (sndT l))
    (fstT g) (sndT g) (fstT z) (fstT (var 1))

theorem form_row_at (p F R S N t M Z E Λ r d h j : PTm n) :
    Γ ⊢[PRAAx] inst2 formRowBody h (pairT j (familyData p F R S N t M Z E Λ r d)) ≐
      gapSeriesRow p F R S N (linearForm p F R S N t (entry M h) Z) E Λ r j := by
  ipra_eval [formRowBody,familyData,subst_gapSeriesRow,subst_linearForm,subst_entry]

def formEdgeBody : PTm 2 :=
  let x := sndT (sndT (var 1))
  let a := fstT (fstT x)
  let b := sndT (fstT x)
  let c := fstT (fstT (sndT x))
  let l := sndT (fstT (sndT x))
  let g := fstT (sndT (sndT x))
  gapTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (linearForm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (entry (fstT l) (var 0)) (sndT l))
    (entry (fstT g) (fstT (var 1))) (fstT (sndT (var 1)))
    (coeffScale (fstT a) (sndT a) one (entry (entry (sndT g) (fstT (var 1))) (fstT (sndT (var 1)))))

theorem form_edge_at (p F R S N t M Z E Λ r d h j i : PTm n) :
    Γ ⊢[PRAAx] inst2 formEdgeBody h (pairT i (pairT j (familyData p F R S N t M Z E Λ r d))) ≐
      gapTerm p F R S N (linearForm p F R S N t (entry M h) Z) (entry E i) j
        (coeffScale p F one (entry (entry Λ i) j)) := by
  ipra_eval [formEdgeBody,familyData,subst_gapTerm,subst_coeffScale,subst_linearForm,subst_entry]

def rowArgs : PTm 2 :=
  pairT (fstT (var 1)) (inst2 familyArgs (var 0) (sndT (var 1)))

theorem row_args_at (p F R S N t M Z E Λ r d h j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowArgs h (pairT j (familyData p F R S N t M Z E Λ r d)) ≐
      pairT j (gapData p F R S N (linearForm p F R S N t (entry M h) Z) E Λ r) := by
  ipra_eval [rowArgs,familyArgs,familyData,subst_inst2,subst_gapData,subst_linearForm,subst_entry]

#print axioms family_args_at
#print axioms form_series_at
#print axioms form_row_at
#print axioms form_edge_at
#print axioms row_args_at

end LeanProofs.IPRA.Algebra.FiniteSeries
