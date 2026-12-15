import IPRADerivations.Algebra.FiniteAlgebra.FullResidueKernel
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates

/-! # Full-width reduction of finite series

Equality of the projections gives an explicit series quotient of
the difference by p. The multiplication table plays no role. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (kernelQuotient subst_kernelQuotient full_kernel_decomposition)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fullKernelBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  kernelQuotient (fstT (fstT a)) (sndT (fstT a)) (sndT a)
    (entry (fstT b) (var 0)) (entry (sndT b) (var 0))

def fullKernelJet (q p D N A B : PTm n) :=
  sequence fullKernelBody N (pairT (pairT (pairT q p) D) (pairT A B))
ipra_subst fullKernelJet [subst_sequence]

theorem full_kernel_at (q p D N A B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (fullKernelJet q p D N A B) i ≐
      kernelQuotient q p D (entry A i) (entry B i) := by
  refine (sequence_decode fullKernelBody hi).eqTrans ?_
  ipra_eval [fullKernelBody,subst_kernelQuotient,subst_entry]

variable [Coefficients] [CoordinateCoefficients]

theorem full_kernel_jet (q p D N A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (same : Γ ⊢[PRAAx] projectJet p D N A ≐ projectJet p D N B) :
    Γ ⊢[PRAAx] jetScale q D N one A ≐
      jetAdd q D N B (jetScale q D N p (fullKernelJet q p D N A B)) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hp,hd,same] using
    [subst_jetScale,subst_jetAdd,subst_fullKernelJet,subst_projectJet,dvd]
  ipra_scope i sh Δ shifting [q,p,D,N,A,B]
  have h := (project_jet_at p' D' N' A' i hi).eqSymm.eqTrans
    ((entry_congr same (.eqRefl i)).eqTrans (project_jet_at p' D' N' B' i hi))
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  have row := (jet_scale_at q' D' N' p' (fullKernelJet q' p' D' N' A' B') i hi).eqTrans
    (scalar_right_congr _ _ _ (full_kernel_at _ _ _ _ _ _ _ hi))
  refine Prf.eqTrans ?_ (sum_congr _ _ (.eqRefl _) row.eqSymm)
  simp only [coordinate_scale,coordinate_add]
  exact full_kernel_decomposition _ _ _ _ _ hq hp hd h

#print axioms subst_fullKernelJet
#print axioms full_kernel_at
#print axioms full_kernel_jet

end LeanProofs.IPRA.Algebra.FiniteSeries
