import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinGrid

/-! Explicit dyadic budgets for the finite contour window. The same
logarithmic clock covers all the nodes. The number of panels is
only used after division by the grid denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale)
open RHContourMellinGrid (bits ready)
open RHContourMellinTaylor (radius order logCost)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (M L m : PTm n) := two*radius M L+M*num 10+m
ipra_subst cost

theorem paid (M L m t : PTm n) (h : Γ ⊢[PRAAx] le (cost M L m) t) :
    Γ ⊢[PRAAx] le (logCost M L m) (unit t) := by
  let R := radius M L
  have h3 : Γ ⊢[PRAAx] le (num 3) (pw two two) :=
    le_congr (.eqRefl _) (pw_numeral 2 2).eqSymm (show Γ ⊢[PRAAx] le (num 3) (num 4) by ipra_le!)
  have hR := le_congr (.eqRefl _) (pw_pow two two R) (pw_le_pw R h3)
  have hM := le_trans (le_succ_self (M*num 10)) (RationalClosure.succ_le_two_pow (Γ := Γ) _)
  have hs := le_congr (.eqRefl _) (pw_add two _ _).eqSymm (Common.mul_le_mul hR hM)
  exact le_trans (le_congr (.eqRefl _) (pw_add two _ _).eqSymm (mul_le_mul_right (unit m) hs))
    (unit_monotone h)

/-- The grid and logarithm clocks share the same dyadic factor in
the harmonic mesh and the node denominator. -/
theorem horizon (a v p T : PTm n) (ha : Γ ⊢[PRAAx] le a (T*unit v))
    (hv : Γ ⊢[PRAAx] le v p) :
    Γ ⊢[PRAAx] le (num 4*unit (monus p v)*(a+unit v)) (num 4*unit p*unit (two*(two*T))) := by
  have hT := le_trans (RationalClosure.succ_le_two_pow (Γ := Γ) T)
    (unit_monotone (show Γ ⊢[PRAAx] le T (two*(two*T)) by ipra_le!))
  have e : Γ ⊢[PRAAx] unit (monus p v)*unit v ≐ unit p :=
    (mul_comm _ _).eqTrans ((pw_add two v _).eqSymm.eqTrans
      (congrAp2 powF (eq_add_of_le hv).eqSymm (.eqRefl _)))
  have h : Γ ⊢[PRAAx] le (a+unit v) (unit (two*(two*T))*unit v) :=
    le_trans (add_le_add_right _ ha) (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right _ hT))
  exact le_congr (.eqRefl _) ((show Γ ⊢[PRAAx] num 4*unit (monus p v)*(unit (two*(two*T))*unit v) ≐
      num 4*(unit (monus p v)*unit v)*unit (two*(two*T)) by ipra_ring).eqTrans
        (congrMul (congrMul (.eqRefl _) e) (.eqRefl _))) (mul_le_mul_left _ h)

theorem ready_of_clocks (g : Grid) (N x d M L m : PTm n)
    (nodes : Γ ⊢[PRAAx] le (nodeNum g N x) (unit L*nodeDen g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+cost M L m) (scalarAt g.logClock x))
    (mesh : Γ ⊢[PRAAx] le (num 4*unit (scalarAt g.logClock x)*unit (two*(two*unit L)))
      (scalarAt g.source.horizon x))
    (degree : Γ ⊢[PRAAx] le (order M L m) d) :
    Γ ⊢[PRAAx] ready g N x d M L m := by
  have later := le_trans (le_add_right _ _) clock
  have bit : Γ ⊢[PRAAx] le (cost M L m) (bits g x) := by
    ipra_le! with [clock,eq_add_of_le later] using [bits]
  exact .andI nodes (.andI (le_trans (horizon _ _ _ _ nodes later) mesh)
    (.andI (paid M L m _ bit) degree))

theorem total (N b W L m c : PTm n) (h : Γ ⊢[PRAAx] le N (unit L*b))
    (weight : Γ ⊢[PRAAx] le (W*c) (unit (monus m L))) (hm : Γ ⊢[PRAAx] le L m) :
    Γ ⊢[PRAAx] le (N*(W*c)) (b*unit m) := by
  have e : Γ ⊢[PRAAx] unit L*unit (monus m L) ≐ unit m :=
    (pw_add two L _).eqSymm.eqTrans (congrAp2 powF (eq_add_of_le hm).eqSymm (.eqRefl _))
  exact le_congr (.eqRefl _) ((show Γ ⊢[PRAAx] unit L*b*unit (monus m L) ≐
    b*(unit L*unit (monus m L)) by ipra_ring).eqTrans (congrMul (.eqRefl _) e))
    (Common.mul_le_mul h weight)

#print axioms paid
#print axioms horizon
#print axioms ready_of_clocks
#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPayment
