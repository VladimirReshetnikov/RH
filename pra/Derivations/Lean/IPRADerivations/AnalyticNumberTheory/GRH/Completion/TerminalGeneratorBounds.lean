import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorRadix

/-! Uniform size and sampling bounds for the radix generator.
The same factor (radix + 1)^k controls the size of the resulting
images and the precision loss from observing k coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd qmul horner_succ horner_zero)
open GaussianRationalMetric (bounded qsub distanceBounded)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerDifference (bounded_sum_same distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open TerminalGeneratorRadix (cap code radix point subst_code)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def factor (k R Q : PTm n) := pw (radix R Q+one) k
def height (k R Q : PTm n) := factor k R Q*R

def errors (X Y k B : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  distanceBounded (entry (Syn.shift X) (var 0)) (entry (Syn.shift Y) (var 0)) one (Syn.shift B))

ipra_subst factor
ipra_subst height
ipra_subst errors [Syn.subst_shift,Syn.shift_subst]

theorem positive (k R Q : PTm n) : Γ ⊢[PRAAx] le one (factor k R Q) :=
  pw_one_le (le_add_left one (radix R Q)) k

theorem size_step (x a k R Q A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded x (factor k R Q*A) B) (ha : Γ ⊢[PRAAx] bounded a A B) :
    Γ ⊢[PRAAx] bounded (qadd (qmul x (naturalPoint (radix R Q))) a) (factor (succ k) R Q*A) B := by
  have p := positive (Γ := Γ) k R Q
  have e : Γ ⊢[PRAAx] factor (succ k) R Q ≐ factor k R Q*(radix R Q+one) := pw_succ _ _
  refine bounded_radius_mono_same hB ?_
    (bounded_sum_same _ _ _ _ _ hB (bounded_product_one_right hB h (point _).andE₂) ha)
  ipra_rw [e]
  ipra_le 𝔞(A)*sl p

theorem size (X k R Q : PTm n) (h : Γ ⊢[PRAAx] cap X k R) :
    Γ ⊢[PRAAx] bounded (code X k R Q) (height k R Q) one := by
  ipra_induct_upto k (by trivial) using [subst_code,subst_height]
  · refine bounded_radius_mono_same (le_refl one) (zero_le _) ?_
    exact bound_congr (horner_zero _ _).eqSymm (.eqRefl _) (.eqRefl _) MetricTactics.bounded_qzero
  · ipra_step [ih,hj] using [subst_code,subst_height]
    exact bound_congr (horner_succ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (size_step _ _ _ _ _ _ _ (le_refl one) ih (h.allOpen.wk.wk.impE hj))

private theorem error_step (x y a b k R Q B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] distanceBounded x y (factor k R Q) B)
    (e : Γ ⊢[PRAAx] distanceBounded a b one B) :
    Γ ⊢[PRAAx] distanceBounded (qadd (qmul x (naturalPoint (radix R Q))) a)
      (qadd (qmul y (naturalPoint (radix R Q))) b) (factor (succ k) R Q) B := by
  have h' := bound_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (.eqRefl _) h
  refine bound_congr ?_ (Common.mul_one_right _) (.eqRefl _)
    (size_step (qsub x y) (qsub a b) k R Q one B hB h' e)
  ipra_gauss_eq

theorem error (X Y k R Q B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] errors X Y k B) :
    Γ ⊢[PRAAx] distanceBounded (code X k R Q) (code Y k R Q) (factor k R Q) B := by
  ipra_induct_upto k (by trivial) using [subst_code,subst_factor]
  · refine bounded_radius_mono_same hB (zero_le _) ?_
    exact distance_congr (horner_zero _ _).eqSymm (horner_zero _ _).eqSymm
      (.eqRefl _) (.eqRefl _) (distance_refl_zero _ _ hB)
  · ipra_step [ih,hj] with [hB] using [subst_code,subst_factor]
    exact distance_congr (horner_succ _ _ _).eqSymm (horner_succ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
      (error_step _ _ _ _ _ _ _ _ hB ih (h.allOpen.wk.wk.impE hj))

#print axioms size
#print axioms error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorBounds
