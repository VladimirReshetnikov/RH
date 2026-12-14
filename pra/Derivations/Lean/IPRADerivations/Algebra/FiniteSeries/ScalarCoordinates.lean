import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # Lift the initial coordinates of a table into a coefficient algebra

Read a natural number from position zero of each row, multiply
by m and act on the unit. A map preserving units and natural
scalar actions transports this entire table. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def initialData (q F R S m A : PTm n) := pairT (pairT q F) (pairT (pairT R S) (pairT m A))
omit [Coefficients] in
ipra_subst initialData

def initialBody : PTm 2 :=
  let q := fstT (fstT (var 1))
  let F := sndT (fstT (var 1))
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  coeffScale q F (entry (entry (sndT b) (var 0)) zero * fstT b) (coeffUnit q F (fstT a) (sndT a))

def initialCoordinates (q F R S N m A : PTm n) :=
  sequence initialBody N (initialData q F R S m A)
omit [Coefficients] in
ipra_subst initialCoordinates [subst_sequence,subst_initialData]

theorem initial_coordinate (q F R S N m A i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (initialCoordinates q F R S N m A) i ≐
      coeffScale q F (entry (entry A i) zero * m) (coeffUnit q F R S) := by
  refine (sequence_decode initialBody hi).eqTrans ?_
  ipra_eval [initialBody,initialData,subst_entry,subst_coeffScale,subst_coeffUnit]

theorem map_initial_coordinates (f : PTm 2) (q D B T p F R S x N m A : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q D B T p F R S x)
    (sca : Γ ⊢[PRAAx] homNatScale f q D p F x) :
    Γ ⊢[PRAAx] jetMap f N x (initialCoordinates q D B T N m A) ≐
      initialCoordinates p F R S N m A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hom,sca] using
    [subst_coeffHom,subst_homNatScale,subst_jetMap,subst_initialCoordinates]
  refine (jet_map_at f _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (initial_coordinate _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (congrInst2 f (initial_coordinate _ _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_scale f _ _ _ _ _ _ _ _ (hom_nat_scale_at f _ _ _ _ _ _ sca)).eqTrans
    (scalar_right_congr _ _ _ hom.andE₂.andE₁)

#print axioms initial_coordinate
#print axioms map_initial_coordinates

end LeanProofs.IPRA.Algebra.FiniteSeries
