import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceRaw

/-! An arbitrarily late verification of the mixed row suffices.
The grid in the actual certificate can be fixed in advance. It
pays the Cauchy bound at twice the requested denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_congr distance_radius_mono_den)
open GaussianRationalVariableHornerBudget (variation variation_prefix denominator denominator_positive)
open RationalGaussianEmbedding (embed)
open TerminalLatticeMixed (scalar bound multiply_error polynomial cap coordinates coordinate_at
  conjugateValue value_bound)
open TerminalGeneratorHankel (images)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalReciprocal (power)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (power_distance_bound bounded_power_integer)
open TerminalLatticeMixed (joint joint_at conjugateBody)

open RationalGaussianEmbedding (scalarOne embed_one)
open TerminalLatticeMixed (shared_factor numerical)
open GaussianRationalRoundedPower (qone_power)
open GaussianRationalReciprocal (powerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianPolynomialDeterminantTerms (cell)

def later (F G m T j d : PTm n) :=
  Fm.ex (le (rowCost (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift j) (two*Syn.shift d)) (var 0) ⋏
    numerical (Syn.shift G) (Syn.shift m) (observed (Syn.shift F) (Syn.shift m) (var 0))
      (Syn.shift T) (Syn.shift j) (two*Syn.shift d))

ipra_subst later [Syn.subst_shift,Syn.shift_subst,TerminalLatticeMixed.subst_numerical]

theorem numerical_transfer (F G m T j d r s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le (rowCost F G m j (two*d)) r)
    (hs : Γ ⊢[PRAAx] le (rowCost F G m j (two*d)) s)
    (h : Γ ⊢[PRAAx] numerical G m (observed F m s) T j (two*d)) :
    Γ ⊢[PRAAx] numerical G m (observed F m r) T j d := by
  unfold numerical
  ipra_enter [hi] with [hm,rank,hd,hr,hs,h]
  ipra_scope i sh Δ shifting [d]
  ipra_specialize h at i as u with [hi] using [numerical]
  have h₂ := Common.one_le_mul _ _ Common.one_le_two hd
  have v := raw_close _ _ _ _ _ _ _ _ hm rank h₂ hi hr hs
  exact distance_radius_mono _ _ _ _ _ _ h₂ hd (by ipra_le 0)
    (distance_triangle_same _ _ _ _ _ _ h₂ v u)

theorem fixed_row (F G m T j d r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one d)
    (hr : Γ ⊢[PRAAx] le (rowCost F G m j (two*d)) r)
    (h : Γ ⊢[PRAAx] later F G m T j d) :
    Γ ⊢[PRAAx] numerical G m (observed F m r) T j d := by
  unfold later at h
  ipra_obtain a := h with [hm,rank,hd,hr]
  exact numerical_transfer _ _ _ _ _ _ _ _ hm rank hd hr a.andE₁ a.andE₂

#print axioms numerical_transfer
#print axioms fixed_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
