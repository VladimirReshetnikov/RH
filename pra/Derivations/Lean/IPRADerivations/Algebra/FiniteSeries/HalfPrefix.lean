import IPRADerivations.Algebra.FiniteSeries.DoubleBelow
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving
import IPRADerivations.Foundations.SequenceEntries

/-! # Halving the initial coefficients of a finite jet

Use the inverse of two below the cutoff and the scalar one thereafter.
The second scalar keeps the output normalized even for raw input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit twice_half_mod)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def halfPrefixBody : PTm 2 :=
  let p := fstT (fstT (var 1))
  let F := sndT (fstT (var 1))
  let W := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  coeffScale p F (select (eqb (monus b (var 0)) zero) (halfUnit p) one) (entry W (var 0))

def halfPrefix (p F N W b : PTm n) :=
  sequence halfPrefixBody N (pairT (pairT p F) (pairT W b))
omit [Coefficients] in
ipra_subst halfPrefix [subst_sequence]

theorem half_prefix_at (p F N W b i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (halfPrefix p F N W b) i ≐
      coeffScale p F (select (eqb (monus b i) zero) (halfUnit p) one) (entry W i) := by
  refine (sequence_decode halfPrefixBody hi).eqTrans ?_
  ipra_eval [halfPrefixBody,subst_coeffScale,subst_select,subst_eqb,subst_halfUnit,subst_entry]

theorem half_prefix_normalized (p F N W b : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let E := halfPrefix p F N W b
    Γ ⊢[PRAAx] jetAdd p F N (jetZero p F N) E ≐ E := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp] using [subst_jetAdd,subst_jetZero,subst_halfPrefix]
  ipra_scope i sh Δ shifting [p,F,N,W,b]
  have row := half_prefix_at p' F' N' W' b' i hi
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (sum_congr _ _ (jet_zero_at _ _ _ _ hi) row).eqTrans ((zero_scalar _ _ _ _ hp).eqTrans row.eqSymm)

variable [ModularCoefficients]

theorem coeff_double_half (p F A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    let H := coeffScale p F (halfUnit p) A
    Γ ⊢[PRAAx] coeffAdd p F H H ≐ coeffScale p F one A := by
  dsimp only
  refine (scalar_add_vec _ _ _ _ _ hp).eqSymm.eqTrans ?_
  refine (coeff_scale_rem _ _ _ _ hp).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ hp).eqSymm)
  have eq : Γ ⊢[PRAAx] halfUnit p + halfUnit p ≐ two * halfUnit p := by ipra_ring
  ipra_rw [eq,twice_half_mod p hp odd] using [subst_coeffScale,rem]

theorem half_prefix_double (p F N W b : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (norm : Γ ⊢[PRAAx] jetScale p F N one W ≐ W) :
    Γ ⊢[PRAAx] doubleBelow p F N (halfPrefix p F N W b) W b := by
  unfold doubleBelow
  ipra_enter [hi] with [hp,odd,norm] using [subst_entry,subst_jetAdd,subst_halfPrefix,subst_jetScale,rem]
  ipra_scope i sh Δ shifting [p,F,N,W,b]
  have row := half_prefix_at p' F' N' W' b' i hi
  have keep := (jet_scale_at _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr norm (.eqRefl i))
  refine .andI ?_ ?_
  · ipra_enter [early] with [hp,odd,hi,row,keep]
    ipra_rw [select_zero _ _ _ (eqb_zero_of_gt (Common.one_le_monus_of_lt _ _ early))]
      at row using [subst_coeffScale]
    refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
    exact (sum_congr _ _ row row).eqTrans ((coeff_double_half _ _ _ hp odd).eqTrans keep)
  · ipra_enter [late] with [row,keep]
    ipra_rw [select_one _ _ _ (eqb_of_eq late)] at row using [subst_coeffScale]
    exact row.eqTrans keep

#print axioms half_prefix_at
#print axioms half_prefix_normalized
#print axioms coeff_double_half
#print axioms half_prefix_double

end LeanProofs.IPRA.Algebra.FiniteSeries
