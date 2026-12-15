import IPRADerivations.Algebra.FiniteSeries.FullKernelJet
import IPRADerivations.Algebra.FiniteSeries.MonicFactorization
import IPRADerivations.Algebra.FiniteSeries.CutBelow
import IPRADerivations.Algebra.FiniteAlgebra.ResidueAdditionLaws

/-! # Lift full residue agreement through an arbitrary parameter

If X^D = pU and UV = 1, agreement of all F coordinates modulo p
allows division of a difference by any X^I with I ≤ D. This works
even if X is not the generator of the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open CoordinateCoefficients MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (one_vec)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def periodJet (q F R S D I X V N H : PTm n) :=
  jetAct q F R S N (coeffPower q F R S X (monus D I)) (jetAct q F R S N V H)
omit [Coefficients] in
ipra_subst periodJet [subst_jetAct,subst_coeffPower]

def fullResidualJet (q p F R S D I X V N A B a : PTm n) :=
  cutBelow q F N (periodJet q F R S D I X V N (fullKernelJet q p F N A B)) a
omit [Coefficients] in
ipra_subst fullResidualJet [subst_cutBelow,subst_periodJet,subst_fullKernelJet]

variable [CoordinateCoefficients]

theorem jet_scale_one_as_zero_add (q F N A : PTm n) :
    Γ ⊢[PRAAx] jetScale q F N one A ≐ jetAdd q F N (jetZero q F N) A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetScale,subst_jetAdd,subst_jetZero]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine Prf.eqTrans ?_ (sum_congr _ _ (jet_zero_at _ _ _ _ hi).eqSymm (.eqRefl _))
  simp only [coordinate_scale,coordinate_zero,coordinate_add]
  exact one_vec _ _ _

variable [MonicCoefficients]

theorem period_jet (q p F R S D I X U V N H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hi : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] jetScale q F N p H ≐
      jetAct q F R S N (coeffPower q F R S X I) (periodJet q F R S D I X V N H) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hj] with [hq,hF,hR,hi,root,inv] using
    [subst_jetScale,subst_jetAct,subst_coeffPower,subst_periodJet,subst_coeffScale,subst_coeffMul,
      subst_coeffUnit,pw]
  ipra_scope j sh Δ shifting [H]
  refine (jet_scale_at _ _ _ _ _ _ hj).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hj).eqSymm)
  refine (period_scale _ _ _ _ _ _ _ _ _ _ (entry H' j) hq hF hR hi root inv).eqTrans ?_
  refine mul_pair_congr _ _ _ _ (.eqRefl _) (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hj).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (jet_act_at _ _ _ _ _ _ _ _ hj).eqSymm

theorem full_residual_jet (q p F R S D I X U V N A B a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hi : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (same : Γ ⊢[PRAAx] projectJet p F N A ≐ projectJet p F N B)
    (norm : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) A ≐ A)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B a) :
    let E := fullResidualJet q p F R S D I X V N A B a
    Γ ⊢[PRAAx] jetVanish q F N E a ⋏
      (A ≐ jetAdd q F N B (jetAct q F R S N (coeffPower q F R S X I) E)) := by
  have eq := full_kernel_jet q p F N A B (le_trans Common.one_le_two hq) hp hd same
  have fixed := (jet_scale_one_as_zero_add q F N A).eqTrans norm
  have split := period_jet q p F R S D I X U V N (fullKernelJet q p F N A B) hq hF hR hi root inv
  refine .andI (cut_below_vanish _ _ _ _ _) (cut_below_equation _ _ _ _ _ _ _ _ _ _ hA hB ?_)
  exact fixed.eqSymm.eqTrans (eq.eqTrans (jet_add_congr _ _ _ (.eqRefl _) split))

#print axioms jet_scale_one_as_zero_add
#print axioms period_jet
#print axioms full_residual_jet

end LeanProofs.IPRA.Algebra.FiniteSeries
