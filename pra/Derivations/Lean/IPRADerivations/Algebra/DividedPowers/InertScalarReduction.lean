import IPRADerivations.Algebra.DividedPowers.InertSampleAction

/-! # The inert scalar only depends on the constant residue

Specialize the nilpotent indeterminate to zero before computing
the multiplication series. Its constant coordinates are unchanged.
This lets one choose the scalar from a single residue before lifting
the parameter in the weighted packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection (low_zero_word)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalArithmetic (subst_select)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients PackedMonicCoefficients OrdinaryRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_constant_congr (p a b : PTm n)
    (eq : Γ ⊢[PRAAx] rem (entry a zero) p ≐ rem (entry b zero) p) :
    Γ ⊢[PRAAx] inst2 projectBody a (pairT p one) ≐ inst2 projectBody b (pairT p one) := by
  refine (project_body p one a).eqTrans (Prf.eqTrans ?_ (project_body p one b).eqSymm)
  refine packed_vectors_eq_of_entries one _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [eq] using [subst_scalarVector,subst_entry]
  refine (project_at _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hi).eqSymm)
  ipra_rw [le_antisymm (Common.le_of_lt_succ hi) (zero_le _)] using [subst_entry]
  exact eq

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients]

/-- Multiplication series over the truncated polynomial algebra specialize at X = 0. -/
theorem scalar_action_constant_row (p D N a m i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] entry (entry (scalarAction p D zero zero N a m) i) zero ≐
      entry (entry (scalarAction p one zero zero N (inst2 projectBody a (pairT p one)) m) i) zero := by
  have pos := le_trans Common.one_le_two hp
  let c : TableContext Γ := ⟨p,D,zero,zero,N,hp,hD,pw_one_le pos D⟩
  let t : TableContext Γ := ⟨p,one,zero,zero,N,hp,le_refl one,pw_one_le pos one⟩
  let U := scalarAction p D zero zero N a m
  let v := entry U i
  have hom := projection_hom p p D one zero zero zero hp hp (LeanProofs.IPRA.dvd_refl p)
    (le_refl one) hD c.hR (low_zero_word p p one pos)
  have map := scalar_action_map c t projectBody (pairT p one) a m hom
  have fixed : Γ ⊢[PRAAx] coeffScale p D one v ≐ v := scalar_action_entry_reduced c a m i hi
  rw [CoordinateCoefficients.coordinate_scale] at fixed
  have row : Γ ⊢[PRAAx] entry (scalarVector p one one v) zero ≐ entry v zero :=
    (project_at p one v zero (le_refl one)).eqTrans
      ((project_at p D v zero hD).eqSymm.eqTrans (entry_congr fixed (.eqRefl _)))
  exact row.eqSymm.eqTrans (entry_congr
    ((project_jet_at p one (succ N) U i hi).eqSymm.eqTrans (entry_congr map (.eqRefl _))) (.eqRefl _))

theorem inert_leading_scalar_at_origin (p D a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] inertLeadingScalar p D a ≐ inertLeadingScalar p one a := by
  let A := inst2 projectBody a (pairT p D)
  have shrink : Γ ⊢[PRAAx] inst2 projectBody A (pairT p one) ≐ inst2 projectBody a (pairT p one) :=
    (project_body p one A).eqTrans ((scalar_coordinate_congr _ _ _ (project_body p D a)).eqTrans
      ((shrink_scalar p D one a (le_trans Common.one_le_two hp) hD).eqTrans (project_body p one a).eqSymm))
  refine (scalar_action_constant_row p D (p*p) A p (p*p) hp hD (Common.lt_succ_of_le (le_refl _))).eqTrans ?_
  unfold inertLeadingScalar
  ipra_rw [shrink] using [subst_entry,subst_scalarAction]

theorem inert_sample_scalar_at_origin (p D a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] inertSampleScalar p D a ≐ inertSampleScalar p one a := by
  dsimp only [inertSampleScalar]
  ipra_rw [inert_leading_scalar_at_origin p D a hp hD] using [subst_select,subst_eqb]

theorem inert_sample_scalar_congr (p D a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hD : Γ ⊢[PRAAx] le one D)
    (eq : Γ ⊢[PRAAx] rem (entry a zero) p ≐ rem (entry b zero) p) :
    Γ ⊢[PRAAx] inertSampleScalar p D a ≐ inertSampleScalar p D b := by
  refine (inert_sample_scalar_at_origin p D a hp hD).eqTrans
    (Prf.eqTrans ?_ (inert_sample_scalar_at_origin p D b hp hD).eqSymm)
  dsimp only [inertSampleScalar,inertLeadingScalar]
  ipra_rw [project_constant_congr p a b eq] using [subst_entry,subst_scalarAction,subst_select,subst_eqb]

#print axioms project_constant_congr
#print axioms scalar_action_constant_row
#print axioms inert_leading_scalar_at_origin
#print axioms inert_sample_scalar_at_origin
#print axioms inert_sample_scalar_congr

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
